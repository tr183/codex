import Lex.ExchangeMoves
import Lex.TransportMeans

namespace Lex.BareExchange

open Finset Contract FiniteLots

section Tables

variable {ι K : Type*} {P : Finset ι} {w x y z : ι → ℝ}

theorem weak_trans (h : Weak P w x y) (h' : Weak P w y z) : Weak P w x z := fun φ hφ => (h' φ hφ).trans (h φ hφ)

theorem sup_of_weak_sup (h : Weak P w x y) (h' : Sup P w y z) : Sup P w x z :=
  ⟨weak_trans h h'.1, h'.2.imp fun φ hφ => ⟨hφ.1, hφ.2.trans_le (h φ hφ.1)⟩⟩

theorem sup_of_sup_weak (h : Sup P w x y) (h' : Weak P w y z) : Sup P w x z :=
  ⟨weak_trans h.1 h', h.2.imp fun φ hφ => ⟨hφ.1, (h' φ hφ.1).trans_lt hφ.2⟩⟩

theorem sum_classes [DecidableEq K] (κ : ι → K) (F : ι → ℝ) :
    ∑ k ∈ P.image κ, ∑ i ∈ P with κ i = k, F i = ∑ i ∈ P, F i :=
  Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem κ hi) F

theorem weak_of_classes [DecidableEq K] (κ : ι → K) (h : ∀ k, Weak (P.filter (κ · = k)) w x y) : Weak P w x y :=
  fun φ hφ => by
    rw [← sum_classes κ fun i => w i * φ (y i), ← sum_classes κ fun i => w i * φ (x i)]
    exact Finset.sum_le_sum fun k _ => h k φ hφ

theorem sup_of_classes [DecidableEq K] (κ : ι → K) (h : ∀ k, Weak (P.filter (κ · = k)) w x y)
    (hs : ∃ k, Sup (P.filter (κ · = k)) w x y) : Sup P w x y := by
  obtain ⟨k, -, φ, hφ, hlt⟩ := hs
  refine ⟨weak_of_classes κ h, φ, hφ, ?_⟩
  rw [← sum_classes κ fun i => w i * φ (y i), ← sum_classes κ fun i => w i * φ (x i)]
  refine Finset.sum_lt_sum (fun k _ => h k φ hφ) ⟨k, ?_, hlt⟩
  by_contra hk
  have : P.filter (κ · = k) = ∅ := Finset.filter_eq_empty_iff.2 fun i hi e => hk (e ▸ Finset.mem_image_of_mem κ hi)
  simp [this] at hlt

end Tables

section Laws

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

abbrev posG (C : Contract W) (G : Finset W.Being) : Finset (C.State × W.Being) := C.states ×ˢ G

noncomputable abbrev wtP (C : Contract W) (q : C.State × W.Being) : ℝ := C.prob q.1 * C.chance q.2

abbrev lev (C : Contract W) (l : C.Law) (q : C.State × W.Being) : ℝ := C.welfare l q.1 q.2

variable {u v : C.State → W.Being → ℝ}

open Classical in
theorem value_split {T : ℕ} (hT : ∀ b ∈ G, W.gen b ≤ T) (φ : ℝ → ℝ) (u : C.State → W.Being → ℝ) :
    valueP C T φ u = ∑ q ∈ posG C G, wtP C q * φ (u q.1 q.2) +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ G, C.prob s * C.chance b * φ (u s b) := by
  unfold Contract.valueP
  rw [Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not (W.upto T) (· ∈ G)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext b
  simp only [Finset.mem_filter, W.mem_upto]
  exact ⟨fun h => h.2, fun h => ⟨hT b h, h⟩⟩

open Classical in
theorem rest_le (hout : ∀ s b, b ∉ G → v s b ≤ u s b) (T : ℕ) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ G, C.prob s * C.chance b * φ (v s b) ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ G, C.prob s * C.chance b * φ (u s b) :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (hφ.1 (hout s b (Finset.mem_filter.1 hb).2)) (C.weight_pos s b).le

theorem prefersP_of_table (hout : ∀ s b, b ∉ G → v s b ≤ u s b)
    (h : Weak (posG C G) (wtP C) (fun q => u q.1 q.2) (fun q => v q.1 q.2)) : PrefersP C u v :=
  Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT φ hφ => by
    rw [value_split (fun b hb => (Finset.le_sup hb).trans hT) φ v,
      value_split (fun b hb => (Finset.le_sup hb).trans hT) φ u]
    exact add_le_add (h φ hφ) (rest_le hout T hφ)⟩

theorem superiorP_of_table (hout : ∀ s b, b ∉ G → v s b ≤ u s b)
    (h : Sup (posG C G) (wtP C) (fun q => u q.1 q.2) (fun q => v q.1 q.2)) : SuperiorP C u v := by
  obtain ⟨hW, φ, hφ, hlt⟩ := h
  refine ⟨prefersP_of_table hout hW, φ, hφ, Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ?_⟩⟩
  rw [value_split (fun b hb => (Finset.le_sup hb).trans hT) φ v,
    value_split (fun b hb => (Finset.le_sup hb).trans hT) φ u]
  exact add_lt_add_of_lt_of_le hlt (rest_le hout T hφ)

theorem prefers_of_table (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (h : Weak (posG C G) (wtP C) (lev C l') (lev C l)) : C.Prefers l' l := prefersP_of_table hout h

theorem superior_of_table (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (h : Sup (posG C G) (wtP C) (lev C l') (lev C l)) : C.Superior l' l := superiorP_of_table hout h

theorem wtP_nonneg (q : C.State × W.Being) : 0 ≤ wtP C q := (C.weight_pos q.1 q.2).le

theorem prefers_of_exchange {K : Type*} [DecidableEq K] (κ : C.State × W.Being → K) (Y : C.State × W.Being → ℝ)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hY : Weak (posG C G) (wtP C) Y (lev C l))
    (hx : ∀ i ∈ posG C G, ∀ j ∈ posG C G, κ i = κ j → Y i < lev C l' i → lev C l' j < Y j →
      Y i ≤ lev C l' j ∧ lev C l' i ≤ Y j)
    (hm : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * Y i ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l' i) :
    C.Prefers l' l :=
  prefers_of_table hout (weak_trans (weak_of_classes κ fun k => ExchangeMoves.exchange_weak (fun i _ => wtP_nonneg i)
    (fun i hi j hj => hx i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)) (hm k)) hY)

theorem superior_of_exchange {K : Type*} [DecidableEq K] (κ : C.State × W.Being → K) (Y : C.State × W.Being → ℝ)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hY : Weak (posG C G) (wtP C) Y (lev C l))
    (hx : ∀ i ∈ posG C G, ∀ j ∈ posG C G, κ i = κ j → Y i < lev C l' i → lev C l' j < Y j →
      Y i ≤ lev C l' j ∧ lev C l' i ≤ Y j)
    (hm : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * Y i ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l' i)
    (hs : (∃ k, ∑ i ∈ posG C G with κ i = k, wtP C i * Y i < ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l' i) ∨
      ∃ i ∈ posG C G, Y i < lev C l' i ∧ ∀ j ∈ posG C G, κ j = κ i → lev C l' j < Y j → Y i < lev C l' j) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hxk : ∀ k, ∀ i ∈ (posG C G).filter (κ · = k), ∀ j ∈ (posG C G).filter (κ · = k), Y i < lev C l' i →
      lev C l' j < Y j → Y i ≤ lev C l' j ∧ lev C l' i ≤ Y j := fun k i hi j hj =>
    hx i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have hS : Sup (posG C G) (wtP C) (lev C l') Y := by
    refine sup_of_classes κ (fun k => ExchangeMoves.exchange_weak (fun i _ => wtP_nonneg i) (hxk k) (hm k)) ?_
    rcases hs with ⟨k, hk⟩ | ⟨i, hi, hlt, hlo⟩
    · exact ⟨k, ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i) (hxk k) (hm k) (Or.inl hk)⟩
    · exact ⟨κ i, ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i) (hxk _) (hm _)
        (Or.inr ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩, C.weight_pos i.1 i.2, hlt, fun j hj =>
          hlo j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2⟩)⟩
  have hsup := superior_of_table hout (sup_of_sup_weak hS hY)
  exact ⟨hsup, fun hf => not_justified_of_superior hf hsup⟩

noncomputable def mean (C : Contract W) (l : C.Law) (b : W.Being) : ℝ := C.expWelfare l b / Contract.mass C

theorem mean_mul (hne : C.states.Nonempty) (l : C.Law) (b : W.Being) :
    mean C l b * Contract.mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b :=
  div_mul_cancel₀ _ (Finset.sum_pos (fun s _ => C.prob_pos s) hne).ne'

theorem sum_wtP (f : W.Being → ℝ) : ∑ q ∈ posG C G, wtP C q * f q.2 = Contract.mass C * ∑ b ∈ G, C.chance b * f b := by
  rw [Finset.sum_product, Contract.mass, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by ring

theorem sum_being [DecidableEq W.Being] {b : W.Being} (hb : b ∈ G) (F : C.State × W.Being → ℝ) :
    ∑ q ∈ posG C G with q.2 = b, F q = ∑ s ∈ C.states, F (s, b) := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq' G b fun c => F (s, c), ite_eq_left hb]

theorem mean_table (l : C.Law) : Weak (posG C G) (wtP C) (fun q => mean C l q.2) (lev C l) ∧
    (Sup (posG C G) (wtP C) (fun q => mean C l q.2) (lev C l) ↔ ∃ i ∈ posG C G, lev C l i ≠ mean C l i.2) := by
  classical
  refine TransportMeans.sure_mean_sup_iff (P := posG C G) (w := wtP C) (x := lev C l) (fun q => q.2) (mean C l)
    (fun q _ => C.weight_pos q.1 q.2) fun b => ?_
  by_cases hb : b ∈ G
  · rcases C.states.eq_empty_or_nonempty with he | hne
    · simp [posG, he]
    rw [sum_being hb, sum_being hb]
    refine le_of_eq ?_
    calc ∑ s ∈ C.states, C.prob s * C.chance b * C.welfare l s b
        = C.chance b * ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = mean C l b * ∑ s ∈ C.states, C.prob s * C.chance b := by
          rw [← mean_mul hne l b, ← Finset.sum_mul, Contract.mass]; ring
  · have : (posG C G).filter (fun q => q.2 = b) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun q hq h => hb (h ▸ (Finset.mem_product.1 hq).2)
    simp [this]

theorem mean_weak (l : C.Law) : Weak (posG C G) (wtP C) (fun q => mean C l q.2) (lev C l) := (mean_table l).1

theorem sum_sure {M : W.Being → ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = M b) (φ : ℝ → ℝ) :
    ∑ q ∈ posG C G, wtP C q * φ (lev C l' q) = ∑ q ∈ posG C G, wtP C q * φ (M q.2) :=
  Finset.sum_congr rfl fun q hq => by simp only [lev, hI q.1 q.2 (Finset.mem_product.1 hq).2]

theorem means_suffice {M : W.Being → ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = M b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hk : ∀ k, ∑ b ∈ G, C.chance b * min (mean C l b) k ≤ ∑ b ∈ G, C.chance b * min (M b) k) : C.Prefers l' l := by
  have h : Weak (posG C G) (wtP C) (lev C l') (fun q => mean C l q.2) := weak_iff_caps.2 fun k => by
    have h1 := sum_sure (C := C) (G := G) hI fun t => min t k
    have h2 := sum_wtP (C := C) (G := G) fun b => min (mean C l b) k
    have h3 := sum_wtP (C := C) (G := G) fun b => min (M b) k
    rw [h1, h2, h3]
    exact mul_le_mul_of_nonneg_left (hk k) (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)
  exact prefers_of_table hout (weak_trans h (mean_weak l))

theorem means_exact {M : W.Being → ℝ} (hne : C.states.Nonempty) (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = M b)
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = mean C l b) (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l' l ↔ ∀ k, ∑ b ∈ G, C.chance b * min (mean C l b) k ≤ ∑ b ∈ G, C.chance b * min (M b) k := by
  refine ⟨fun h k => ?_, means_suffice hI fun s b hb => (hout s b hb).le⟩
  have hO := TransportMeans.onLots_of_group (C := C) (l := l') (l' := l) (G := G) fun s b hb => (hout s b hb).symm
  have := weak_iff_caps.1 ((prefersP_iff hO).1 h) k
  change ∑ q ∈ posG C G, wtP C q * min (lev C l q) k ≤ ∑ q ∈ posG C G, wtP C q * min (lev C l' q) k at this
  rw [sum_sure hI fun t => min t k, sum_sure hl fun t => min t k, sum_wtP fun b => min (mean C l b) k,
    sum_wtP fun b => min (M b) k] at this
  exact le_of_mul_le_mul_left this (Finset.sum_pos (fun s _ => C.prob_pos s) hne)

theorem table_of_means {M : W.Being → ℝ}
    (hx : ∀ a ∈ G, ∀ b ∈ G, mean C l a < M a → M b < mean C l b → mean C l a ≤ M b ∧ M a ≤ mean C l b)
    (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b) :
    Weak (posG C G) (wtP C) (fun q => M q.2) (fun q => mean C l q.2) :=
  ExchangeMoves.exchange_weak (fun i _ => wtP_nonneg i)
    (fun i hi j hj => hx i.2 (Finset.mem_product.1 hi).2 j.2 (Finset.mem_product.1 hj).2) (by
      have h2 := sum_wtP (C := C) (G := G) fun b => mean C l b
      have h3 := sum_wtP (C := C) (G := G) M
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg fun s _ => (C.prob_pos s).le))

theorem insured_prefers {M : W.Being → ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = M b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ a ∈ G, ∀ b ∈ G, mean C l a < M a → M b < mean C l b → mean C l a ≤ M b ∧ M a ≤ mean C l b)
    (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b) : C.Prefers l' l :=
  have h : Weak (posG C G) (wtP C) (lev C l') (fun q => mean C l q.2) := fun φ hφ =>
    (table_of_means hx hm φ hφ).trans (sum_sure hI φ).ge
  prefers_of_table hout (weak_trans h (mean_weak l))

theorem insured_superior {M : W.Being → ℝ} (hst : C.states.Nonempty) (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = M b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ a ∈ G, ∀ b ∈ G, mean C l a < M a → M b < mean C l b → mean C l a ≤ M b ∧ M a ≤ mean C l b)
    (hm : ∑ b ∈ G, C.chance b * mean C l b ≤ ∑ b ∈ G, C.chance b * M b)
    (hs : ∑ b ∈ G, C.chance b * mean C l b < ∑ b ∈ G, C.chance b * M b ∨ (∃ s, ∃ b ∈ G, C.welfare l s b ≠ mean C l b) ∨
      ∃ a ∈ G, mean C l a < M a ∧ ∀ b ∈ G, M b < mean C l b → mean C l a < M b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hmass : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hst
  have hW := table_of_means hx hm
  have hS : Sup (posG C G) (wtP C) (fun q => M q.2) (lev C l) := by
    rcases hs with h | ⟨s, b, hb, h⟩ | ⟨a, ha, h1, h2⟩
    · refine sup_of_sup_weak ⟨hW, id, chooser_id, ?_⟩ (mean_weak l)
      have h2 := sum_wtP (C := C) (G := G) fun b => mean C l b
      have h3 := sum_wtP (C := C) (G := G) M
      dsimp only [id] at h2 h3 ⊢
      rw [h2, h3]
      exact mul_lt_mul_of_pos_left h hmass
    · exact sup_of_weak_sup hW ((mean_table (G := G) l).2.2 ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, h⟩)
    · obtain ⟨s, hs⟩ := hst
      refine sup_of_sup_weak (ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i)
        (fun i hi j hj => hx i.2 (Finset.mem_product.1 hi).2 j.2 (Finset.mem_product.1 hj).2) ?_
        (Or.inr ⟨(s, a), Finset.mem_product.2 ⟨hs, ha⟩, C.weight_pos s a, h1, fun j hj =>
          h2 j.2 (Finset.mem_product.1 hj).2⟩)) (mean_weak l)
      have h2 := sum_wtP (C := C) (G := G) fun b => mean C l b
      have h3 := sum_wtP (C := C) (G := G) M
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left hm hmass.le
  have hsup : C.Superior l' l := by
    refine superior_of_table hout ⟨fun φ hφ => (hS.1 φ hφ).trans (sum_sure hI φ).ge, ?_⟩
    obtain ⟨φ, hφ, h⟩ := hS.2
    exact ⟨φ, hφ, h.trans_le (sum_sure hI φ).ge⟩
  exact ⟨hsup, fun hf => not_justified_of_superior hf hsup⟩

theorem leveled_classes {K : Type*} [DecidableEq K] (c : C.State × W.Being → K) (Y : K → ℝ)
    (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = Y (c (s, b)))
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hm : ∀ k, ∑ i ∈ posG C G with c i = k, wtP C i * lev C l i ≤ Y k * ∑ i ∈ posG C G with c i = k, wtP C i) :
    C.Prefers l' l ∧ (C.Superior l' l ↔ ∃ s, ∃ b ∈ G, C.welfare l s b ≠ C.welfare l' s b) := by
  have key := TransportMeans.sure_mean_sup_iff (P := posG C G) (w := wtP C) (x := lev C l) c Y
    (fun q _ => C.weight_pos q.1 q.2) hm
  have e : ∀ φ : ℝ → ℝ, ∑ q ∈ posG C G, wtP C q * φ (lev C l' q) = ∑ q ∈ posG C G, wtP C q * φ (Y (c q)) := fun φ =>
    Finset.sum_congr rfl fun q hq => by simp only [lev, hI q.1 q.2 (Finset.mem_product.1 hq).2]
  have hO := TransportMeans.onLots_of_group (C := C) (l := l') (l' := l) (G := G) fun s b hb => (hout s b hb).symm
  refine ⟨prefers_of_table (fun s b hb => (hout s b hb).le) fun φ hφ => (key.1 φ hφ).trans (e φ).ge, ?_⟩
  refine (FiniteLots.superior_iff hO).trans (Iff.trans ?_ (key.2.trans ⟨?_, ?_⟩))
  · change Sup (posG C G) (wtP C) (lev C l') (lev C l) ↔ _
    unfold Sup Weak
    simp only [e]
  · rintro ⟨q, hq, h⟩
    exact ⟨q.1, q.2, (Finset.mem_product.1 hq).2, by rw [hI q.1 q.2 (Finset.mem_product.1 hq).2]; exact h⟩
  · rintro ⟨s, b, hb, h⟩
    exact ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, by rw [hI s b hb] at h; exact h⟩

theorem sum_lev (l : C.Law) : ∑ i ∈ posG C G, wtP C i * lev C l i = ∑ b ∈ G, C.chance b * C.expWelfare l b := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Contract.expWelfare, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem sum_weights : ∑ i ∈ posG C G, wtP C i = Contract.mass C * ∑ b ∈ G, C.chance b := by
  simpa using sum_wtP (C := C) (G := G) fun _ => 1

theorem insured_alike_prefers_iff {m : ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = m)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l' l ↔ ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ m * (Contract.mass C * ∑ b ∈ G, C.chance b) := by
  constructor
  · intro h
    have hO := TransportMeans.onLots_of_group (C := C) (l := l') (l' := l) (G := G) fun s b hb => (hout s b hb).symm
    have := ((prefersP_iff hO).1 h).mean
    change ∑ i ∈ posG C G, wtP C i * lev C l i ≤ ∑ i ∈ posG C G, wtP C i * lev C l' i at this
    rw [sum_lev] at this
    refine this.trans (le_of_eq ?_)
    rw [← sum_weights, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => by simp only [lev, hI q.1 q.2 (Finset.mem_product.1 hq).2]; ring
  · intro h
    refine (leveled_classes (fun _ => ()) (fun _ => m) hI hout fun k => ?_).1
    simp only [Finset.filter_true]
    rw [sum_lev, sum_weights]
    exact h

theorem insured_alike_superior_iff {m : ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = m)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    C.Superior l' l ↔ ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ m * (Contract.mass C * ∑ b ∈ G, C.chance b) ∧
      ∃ s, ∃ b ∈ G, C.welfare l s b ≠ m := by
  have key : ∑ b ∈ G, C.chance b * C.expWelfare l b ≤ m * (Contract.mass C * ∑ b ∈ G, C.chance b) →
      (C.Superior l' l ↔ ∃ s, ∃ b ∈ G, C.welfare l s b ≠ m) := fun h => by
    refine (leveled_classes (fun _ => ()) (fun _ => m) hI hout fun k => ?_).2.trans ?_
    · simp only [Finset.filter_true]
      rw [sum_lev, sum_weights]
      exact h
    · exact exists_congr fun s => exists_congr fun b => and_congr_right fun hb => by rw [hI s b hb]
  constructor
  · intro h
    have ht := (insured_alike_prefers_iff hI hout).1 h.1
    exact ⟨ht, (key ht).1 h⟩
  · exact fun h => (key h.1).2 h.2

theorem sum_state [DecidableEq C.State] (s : C.State) (F : C.State × W.Being → ℝ) :
    ∑ q ∈ posG C G with q.1 = s, F q = ∑ b ∈ G, F (s, b) := by
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'; simp [hs']
  · intro hs; exact absurd (C.mem_states s) hs

theorem leveled_superior_iff {m : C.State → ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hm : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l s b ≤ m s * ∑ b ∈ G, C.chance b) :
    C.Prefers l' l ∧ (C.Superior l' l ↔ ∃ s, ∃ b ∈ G, C.welfare l s b ≠ m s) := by
  classical
  have h := leveled_classes (G := G) (l := l) (l' := l') (fun q => q.1) m hI hout fun s => by
    rw [sum_state (C := C) (G := G) s fun q => wtP C q * lev C l q, sum_state (C := C) (G := G) s fun q => wtP C q]
    have := mul_le_mul_of_nonneg_left (hm s) (C.prob_pos s).le
    simp only [wtP, lev, mul_assoc, ← Finset.mul_sum]
    linarith
  refine ⟨h.1, h.2.trans ?_⟩
  exact exists_congr fun s => exists_congr fun b => and_congr_right fun hb => by rw [hI s b hb]

theorem pair_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (hmin : min a b ≤ min a' b') (hsum : a + b ≤ a' + b') :
    φ a + φ b ≤ φ a' + φ b' := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at hmin
    exact spread_le hφ (hmin.trans (min_le_left _ _)) (hmin.trans (min_le_right _ _)) hsum
  · rw [min_eq_right h] at hmin
    have := spread_le (a := a') (b := b') (a' := b) (b' := a) hφ (hmin.trans (min_le_left _ _))
      (hmin.trans (min_le_right _ _)) (by linarith)
    linarith

theorem pairP_prefers {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hmin : ∀ s, min (v s x) (v s y) ≤ min (u s x) (u s y)) (hsum : ∀ s, v s x + v s y ≤ u s x + u s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → v s b ≤ u s b) : PrefersP C u v := by
  classical
  refine (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ φ hφ => ?_
  unfold Contract.valueP
  refine Finset.sum_le_sum fun s _ => ?_
  exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => φ (v s b)) (fun b => φ (u s b))
    (fun b => (Contract.weight_pos s b).le) (by simp only [hch]) (pair_le hφ (hmin s) (hsum s))
    (fun b _ hbx hby => hφ.1 (hrest s b hbx hby))

theorem pairP_superior {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hmin : ∀ s, min (v s x) (v s y) ≤ min (u s x) (u s y)) (hsum : ∀ s, v s x + v s y ≤ u s x + u s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → v s b ≤ u s b)
    (hs : ∃ s, min (v s x) (v s y) < min (u s x) (u s y) ∨ v s x + v s y < u s x + u s y) : SuperiorP C u v := by
  classical
  suffices h : ∃ φ, Chooser φ ∧ ∃ s, φ (v s x) + φ (v s y) < φ (u s x) + φ (u s y) by
    obtain ⟨φ, hφ, s₀, hlt⟩ := h
    refine ⟨pairP_prefers hxy hch hmin hsum hrest, φ, hφ, (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ => ?_⟩
    unfold Contract.valueP
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => φ (v s b)) (fun b => φ (u s b))
        (fun b => (Contract.weight_pos s b).le) (by simp only [hch]) (pair_le hφ (hmin s) (hsum s))
        (fun b _ hbx hby => hφ.1 (hrest s b hbx hby))
    · exact sum_pair_lt hx hy hxy (fun b => C.prob s₀ * C.chance b) (fun b => φ (v s₀ b)) (fun b => φ (u s₀ b))
        (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch]) (Contract.weight_pos s₀ y) hlt
        (fun b _ hbx hby => hφ.1 (hrest s₀ b hbx hby))
  obtain ⟨s, h | h⟩ := hs
  · refine ⟨fun t => min t (min (u s x) (u s y)), chooser_min _, s, ?_⟩
    have e1 : min (u s x) (min (u s x) (u s y)) = min (u s x) (u s y) := min_eq_right (min_le_left _ _)
    have e2 : min (u s y) (min (u s x) (u s y)) = min (u s x) (u s y) := min_eq_right (min_le_right _ _)
    simp only [e1, e2]
    rcases min_lt_iff.1 h with h | h
    · exact add_lt_add_of_lt_of_le ((min_le_left _ _).trans_lt h) (min_le_right _ _)
    · exact add_lt_add_of_le_of_lt (min_le_right _ _) ((min_le_left _ _).trans_lt h)
  · exact ⟨id, chooser_id, s, h⟩

theorem pair_superior {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hmin : ∀ s, min (C.welfare l s x) (C.welfare l s y) ≤ min (C.welfare l' s x) (C.welfare l' s y))
    (hsum : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s, min (C.welfare l s x) (C.welfare l s y) < min (C.welfare l' s x) (C.welfare l' s y) ∨
      C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h : C.Superior l' l := pairP_superior hxy hch hmin hsum hrest hs
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem pair_superiorAPG {cap : W.Being → Prop} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hmin : ∀ s, min (C.apgProfile cap (C.welfare l) s x) (C.apgProfile cap (C.welfare l) s y) ≤
      min (C.apgProfile cap (C.welfare l') s x) (C.apgProfile cap (C.welfare l') s y))
    (hsum : ∀ s, C.apgProfile cap (C.welfare l) s x + C.apgProfile cap (C.welfare l) s y ≤
      C.apgProfile cap (C.welfare l') s x + C.apgProfile cap (C.welfare l') s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b)
    (hs : ∃ s, min (C.apgProfile cap (C.welfare l) s x) (C.apgProfile cap (C.welfare l) s y) <
        min (C.apgProfile cap (C.welfare l') s x) (C.apgProfile cap (C.welfare l') s y) ∨
      C.apgProfile cap (C.welfare l) s x + C.apgProfile cap (C.welfare l) s y <
        C.apgProfile cap (C.welfare l') s x + C.apgProfile cap (C.welfare l') s y) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  have h : C.SuperiorAPG cap l' l := pairP_superior hxy hch hmin hsum hrest hs
  exact ⟨h, fun hf hj => hj.2 l' hf h⟩

theorem pair_exact {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hne : C.states.Nonempty)
    {a b a' b' : ℝ} (h1 : ∀ s, C.welfare l s x = a) (h2 : ∀ s, C.welfare l s y = b) (h3 : ∀ s, C.welfare l' s x = a')
    (h4 : ∀ s, C.welfare l' s y = b') (hrest : ∀ s c, c ≠ x → c ≠ y → C.welfare l s c = C.welfare l' s c) :
    C.Prefers l' l ↔ min a b ≤ min a' b' ∧ a + b ≤ a' + b' := by
  classical
  constructor
  · intro h
    have hO := TransportMeans.onLots_of_group (C := C) (l := l') (l' := l) (G := {x, y}) fun s c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact (hrest s c hc.1 hc.2).symm
    have hW := (prefersP_iff hO).1 h
    have hpos : 0 < (∑ s ∈ C.states, C.prob s) * C.chance y :=
      mul_pos (Finset.sum_pos (fun s _ => C.prob_pos s) hne) (C.chance_pos y)
    have key : ∀ φ, Chooser φ → φ a + φ b ≤ φ a' + φ b' := fun φ hφ => by
      have := hW φ hφ
      dsimp only at this
      rw [Finset.sum_product, Finset.sum_product] at this
      simp only [Finset.sum_pair hxy, h1, h2, h3, h4, hch, ← mul_add, mul_assoc, ← Finset.sum_mul] at this
      rw [← mul_assoc, ← mul_assoc] at this
      exact le_of_mul_le_mul_left this hpos
    refine ⟨?_, key id chooser_id⟩
    have := key _ (chooser_min (min a b))
    rw [min_eq_right (min_le_left a b), min_eq_right (min_le_right a b)] at this
    refine le_min ?_ ?_
    · linarith [min_le_left a' (min a b), min_le_right b' (min a b)]
    · linarith [min_le_right a' (min a b), min_le_left b' (min a b)]
  · rintro ⟨hm, hs⟩
    exact pairP_prefers (u := C.welfare l') (v := C.welfare l) hxy hch (fun s => by rw [h1, h2, h3, h4]; exact hm)
      (fun s => by rw [h1, h2, h3, h4]; exact hs) fun s c hx hy => (hrest s c hx hy).le

theorem wrong_undone {x y : W.Being} (hx : W.actor x) (hrest : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (hbad : ∀ s, C.bad s x → C.welfare l s y < C.welfare l' s y) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s, hs⟩ := (C.bad_possible x hx).1
  have h : C.Superior l' l := superior_of_paretoBetter ⟨hrest, s, y, hbad s hs⟩
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

end Laws

end Lex.BareExchange
