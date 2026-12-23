import Lex.RangeInteriors
import Lex.PatternLots

open Set

namespace Lex.OneSuffering

open DrawRanges DrawBandOrder RangeInteriors MinCascade

def Rises (Vs : (ℝ → ℝ) → ℝ → ℝ) : Prop := ∀ u t, u < t → DrawRanges.Beats Vs t u

def Falls (Vs : (ℝ → ℝ) → ℝ → ℝ) : Prop := ∀ u t, u < t → DrawRanges.Beats Vs u t

noncomputable def patS {κ : Type*} (S : Finset κ) (K : (ℝ → ℝ) → ℝ) (B a e : κ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  K φ + ∑ k ∈ S, B k * φ (a k + t * e k)

theorem patS_lt {κ : Type*} {S : Finset κ} {K : (ℝ → ℝ) → ℝ} {B a e : κ → ℝ} (hB : ∀ k ∈ S, 0 < B k)
    (he : ∀ k ∈ S, 0 ≤ e k) (hs : ∃ k ∈ S, 0 < e k) {u t : ℝ} (h : u < t) : DrawRanges.Beats (patS S K B a e) t u := by
  have hk : ∀ k ∈ S, a k + u * e k ≤ a k + t * e k := fun k hk => by nlinarith [he k hk]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · unfold patS
    linarith [Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left (hφ.1 (hk k hk')) (hB k hk').le]
  · obtain ⟨k₀, h0, h1⟩ := hs
    unfold patS
    have := Finset.sum_lt_sum (fun k hk' => mul_le_mul_of_nonneg_left (hk k hk') (hB k hk').le)
      ⟨k₀, h0, mul_lt_mul_of_pos_left (show a k₀ + u * e k₀ < a k₀ + t * e k₀ by nlinarith) (hB k₀ h0)⟩
    simp only [id]
    linarith

theorem rises_patS {κ : Type*} {S : Finset κ} {K : (ℝ → ℝ) → ℝ} {B a e : κ → ℝ} (hB : ∀ k ∈ S, 0 < B k)
    (he : ∀ k ∈ S, 0 ≤ e k) (hs : ∃ k ∈ S, 0 < e k) : Rises (patS S K B a e) := fun _ _ h => patS_lt hB he hs h

theorem falls_patS {κ : Type*} {S : Finset κ} {K : (ℝ → ℝ) → ℝ} {B a e : κ → ℝ} (hB : ∀ k ∈ S, 0 < B k)
    (he : ∀ k ∈ S, e k ≤ 0) (hs : ∃ k ∈ S, e k < 0) : Falls (patS S K B a e) := by
  intro u t h
  have key := patS_lt (S := S) (K := K) (B := B) (a := a) (e := fun k => -e k) hB (fun k hk => by linarith [he k hk])
    (by obtain ⟨k, h1, h2⟩ := hs; exact ⟨k, h1, by linarith⟩) (show -t < -u by linarith)
  have e1 : ∀ φ s, patS S K B a (fun k => -e k) φ (-s) = patS S K B a e φ s := fun φ s => by
    unfold patS; simp only [neg_mul_neg]
  unfold DrawRanges.Beats at key ⊢
  simpa only [e1] using key

theorem rises_one {K : (ℝ → ℝ) → ℝ} {m a H : ℝ} (hm : 0 < m) (hH : 0 < H) :
    Rises fun φ t => K φ + m * φ (a + t * H) := by
  have := rises_patS (S := {()}) (K := K) (B := fun _ => m) (a := fun _ => a) (e := fun _ => H) (fun _ _ => hm)
    (fun _ _ => hH.le) ⟨(), by simp, hH⟩
  have e : patS {()} K (fun _ => m) (fun _ => a) (fun _ => H) = fun φ t => K φ + m * φ (a + t * H) := by
    funext φ t; simp [patS]
  rwa [e] at this

theorem falls_one {K : (ℝ → ℝ) → ℝ} {m a D : ℝ} (hm : 0 < m) (hD : 0 < D) :
    Falls fun φ t => K φ + m * φ (a - t * D) := by
  have := falls_patS (S := {()}) (K := K) (B := fun _ => m) (a := fun _ => a) (e := fun _ => -D) (fun _ _ => hm)
    (fun _ _ => by linarith) ⟨(), by simp, by linarith⟩
  have e : patS {()} K (fun _ => m) (fun _ => a) (fun _ => -D) = fun φ t => K φ + m * φ (a - t * D) := by
    funext φ t; simp [patS, sub_eq_add_neg]
  rwa [e] at this

theorem not_beats_symm {V : (ℝ → ℝ) → ℝ → ℝ} {u t : ℝ} (h : DrawRanges.Beats V u t) : ¬ DrawRanges.Beats V t u :=
  fun ⟨h1, _⟩ => by obtain ⟨-, φ, hφ, hlt⟩ := h; exact absurd (h1 φ hφ) (not_le.2 hlt)

theorem undom_suff_true {Suff : ℝ → Prop} {S : Set ℝ} (hS : ∀ t ∈ S, Suff t) (Ps : List (ℝ → Prop)) :
    undom (Suff :: Ps) S = undom ((fun _ => True) :: Ps) S := by
  rw [undom_cons_const _ _ fun a ha b hb => iff_of_true (hS a ha) (hS b hb),
    undom_cons_const _ _ fun _ _ _ _ => Iff.rfl]

structure Range (V : (ℝ → ℝ) → ℝ → ℝ) (S : Set ℝ) : Prop where
  perm : ∀ t ∈ S, Permitted V t
  inj : ∀ u t, u ≠ t → V id u ≠ V id t

variable {V Vs : (ℝ → ℝ) → ℝ → ℝ} {S : Set ℝ} {a : ℝ}

theorem Range.split (h : Range V S) {u t : ℝ} (hu : u ∈ S) (ht : t ∈ S) (hne : u ≠ t) :
    ¬ ∀ φ, Chooser φ → V φ u ≤ V φ t := fun hw =>
  (h.perm u hu).2 t (h.perm t ht).1 ⟨hw, id, chooser_id, lt_of_le_of_ne (hw id chooser_id) (h.inj u t hne)⟩

theorem suff_iff_top (h : Range V S) (hr : Rises Vs) (ha : a ∈ S) (hmax : ∀ t ∈ S, t ≤ a) {t : ℝ} (ht : t ∈ S) :
    SuffD Vs V S t ↔ t = a := by
  constructor
  · intro hs
    by_contra hne
    exact h.split ha ht (Ne.symm hne) (hs a ha (hr t a (lt_of_le_of_ne (hmax t ht) hne)))
  · rintro rfl u hu hb
    rcases (hmax u hu).eq_or_lt with e | hlt
    · exact absurd hb (e ▸ fun k => not_beats_symm k k)
    · exact absurd hb (not_beats_symm (hr u t hlt))

theorem suff_iff_bottom (h : Range V S) (hf : Falls Vs) (ha : a ∈ S) (hmin : ∀ t ∈ S, a ≤ t) {t : ℝ} (ht : t ∈ S) :
    SuffD Vs V S t ↔ t = a := by
  constructor
  · intro hs
    by_contra hne
    exact h.split ha ht (Ne.symm hne) (hs a ha (hf a t (lt_of_le_of_ne (hmin t ht) (Ne.symm hne))))
  · rintro rfl u hu hb
    rcases (hmin u hu).eq_or_lt with e | hlt
    · exact absurd hb (e ▸ fun k => not_beats_symm k k)
    · exact absurd hb (not_beats_symm (hf t u hlt))

theorem kept_single {Suff Free Rights F : ℝ → Prop} (ha : a ∈ S) (hs : ∀ t ∈ S, (Suff t ↔ t = a))
    (hfr : ∀ t ∈ S, Free t → Free a) (hR : ∀ x ∈ S, ∀ y ∈ S, Rights x → Rights y) (hF : ∀ t ∈ S, F t → F a) :
    undom [Suff, Free, Rights, F] S = {a} := by
  refine undom_eq_single _ _ ha (fun P hP b hb hPb => ?_) fun b hb hne =>
    ⟨Suff, by simp, (hs a ha).2 rfl, fun k => hne ((hs b hb).1 k)⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact (hs a ha).2 rfl
  · exact hfr b hb hPb
  · exact hR b hb a ha hPb
  · exact hF b hb hPb

theorem kept_pair {Suff Free Rights F : ℝ → Prop} {b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hs : ∀ t ∈ S, (Suff t ↔ t = a))
    (hfr : ∀ t ∈ S, t ≠ b → Free t → Free a) (hR : ∀ x ∈ S, ∀ y ∈ S, Rights x → Rights y)
    (hF : ∀ t ∈ S, t ≠ b → F t → F a) (hsep : (Free b ∧ ¬ Free a) ∨ (F b ∧ ¬ F a)) :
    undom [Suff, Free, Rights, F] S = {a, b} := by
  have hall : ∀ P ∈ [Suff, Free, Rights, F], ∀ t ∈ S, t ≠ b → P t → P a := by
    intro P hP t ht hne hPt
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact (hs a ha).2 rfl
    · exact hfr t ht hne hPt
    · exact hR t ht a ha hPt
    · exact hF t ht hne hPt
  have hQ : ∃ Q ∈ [Suff, Free, Rights, F], Q b ∧ ¬ Q a := by
    rcases hsep with h | h
    · exact ⟨Free, by simp, h⟩
    · exact ⟨F, by simp, h⟩
  ext t
  simp only [undom, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hnd⟩
    by_contra hne
    push Not at hne
    exact hnd a ha ⟨fun P hP hPt => hall P hP t ht hne.2 hPt, Suff, by simp, (hs a ha).2 rfl,
      fun k => hne.1 ((hs t ht).1 k)⟩
  · rintro (rfl | rfl)
    · refine ⟨ha, fun c hc ⟨h1, P, hP, hPc, hPt⟩ => ?_⟩
      have : c = t := (hs c hc).1 (h1 Suff (by simp) ((hs t ha).2 rfl))
      exact hPt (this ▸ hPc)
    · refine ⟨hb, fun c hc ⟨h1, P, hP, hPc, hPt⟩ => ?_⟩
      by_cases hct : c = t
      · exact hPt (hct ▸ hPc)
      · obtain ⟨Q, hQ, h2, h3⟩ := hQ
        exact h3 (hall Q hQ c hc hct (h1 Q hQ h2))

section Alike

variable {x D H : ℝ} {Free Rights : ℝ → Prop}

theorem range_susp (hne : x * H ≠ (1 - x) * D) : Range (SuspV x D H) (SuspLeft x D H) := by
  refine ⟨fun t ht => ht.2, fun u t hut he => ?_⟩
  have := twoVal_id_sub (K := fun _ => 0) (s₁ := x) (b₁ := -H) (d₁ := H) (s₂ := 1 - x) (b₂ := 0) (d₂ := D) u t
  unfold SuspV at he
  rw [he, sub_self] at this
  exact (mul_ne_zero (sub_ne_zero.2 hut) (sub_ne_zero.2 hne)) this.symm

section Above

variable (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H) (htot : (1 - x) * D < x * H)
  (hFree : ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, Free a → Free b)
  (hR : ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, Rights a → Rights b)

include hx0 hx1 hD hH htot in
theorem ends_above : (1 : ℝ) ∈ SuspLeft x D H ∧ H / (D + H) ∈ SuspLeft x D H ∧ 0 < H / (D + H) ∧ H / (D + H) < 1 := by
  have h1 : H / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact ⟨(mem_suspLeft_above_iff hx0 hx1 hD hH htot).2 ⟨h1.le, le_rfl⟩,
    (mem_suspLeft_above_iff hx0 hx1 hD hH htot).2 ⟨le_rfl, h1.le⟩, by positivity, h1⟩

include hx0 hx1 hD hH htot hFree hR in

theorem above_harm (hr : Rises Vs) (L : ℝ) :
    undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), Free, Rights, FloorR (-D) (-H) L] (SuspLeft x D H) = {1} := by
  obtain ⟨h1, -, -, -⟩ := ends_above hx0 hx1 hD hH htot
  refine kept_single h1 (fun t ht => suff_iff_top (range_susp htot.ne') hr h1 (fun s hs => hs.1.2) ht)
    (fun t ht => hFree t ht 1 h1) hR fun t ht hf => ⟨fun k => absurd k (lt_irrefl 1), fun _ => ?_⟩
  exact hf.2 (pos_of_mem_above hx0 hx1 hD hH htot ht)

include hx0 hx1 hD hH htot hFree hR in

theorem above_target (hf : Falls Vs) (hHD : H ≤ D) (L : ℝ) :
    undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), Free, Rights, FloorR (-D) (-H) L] (SuspLeft x D H) =
      {H / (D + H)} := by
  obtain ⟨-, h2, -, -⟩ := ends_above hx0 hx1 hD hH htot
  refine kept_single h2 (fun t ht => suff_iff_bottom (range_susp htot.ne') hf h2
    (fun s hs => ((mem_suspLeft_above_iff hx0 hx1 hD hH htot).1 hs).1) ht) (fun t ht => hFree t ht _ h2) hR
    fun t ht k => ?_
  have := k.2 (pos_of_mem_above hx0 hx1 hD hH htot ht)
  exact ⟨fun _ => by linarith, fun _ => this⟩

include hx0 hx1 hD hH htot hFree hR in

theorem above_target_high (hf : Falls Vs) (hDH : D < H) :
    undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), Free, Rights, FloorR (-D) (-H) (-D)] (SuspLeft x D H) =
      {H / (D + H), 1} := by
  obtain ⟨h1, h2, h3, h4⟩ := ends_above hx0 hx1 hD hH htot
  refine kept_pair h2 h1 (fun t ht => suff_iff_bottom (range_susp htot.ne') hf h2
    (fun s hs => ((mem_suspLeft_above_iff hx0 hx1 hD hH htot).1 hs).1) ht) (fun t ht _ => hFree t ht _ h2) hR
    (fun t ht hne k => ?_) (Or.inr ⟨⟨fun k => absurd k (lt_irrefl 1), fun _ => le_rfl⟩, fun k => ?_⟩)
  · have := k.1 (lt_of_le_of_ne ht.1.2 hne); linarith
  · have := k.1 h4; linarith

end Above

structure Low (V : (ℝ → ℝ) → ℝ → ℝ) (S : Set ℝ) (b : ℝ) : Prop where
  range : Range V S
  mem : ∀ t, t ∈ S ↔ 0 ≤ t ∧ t ≤ b
  pos : 0 < b
  le_one : b ≤ 1
  falls : ∀ t, 0 < t → V id t < V id 0

def FloorP (D H L t : ℝ) : Prop := L ≤ -H ∧ (0 < t → L ≤ -D)

theorem low_susp (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H) (htot : x * H < (1 - x) * D) :
    Low (SuspV x D H) (SuspLeft x D H) (H / (D + H)) := by
  refine ⟨range_susp htot.ne, fun t => mem_suspLeft_iff hx0 hx1 hD hH htot, by positivity,
    (by rw [div_le_one (by linarith)]; linarith), fun t ht => ?_⟩
  simp only [SuspV, twoVal, id]
  nlinarith [mul_pos ht (sub_pos.2 htot)]

theorem low_search {κ : Type*} {T : Finset κ} {K : (ℝ → ℝ) → ℝ} {w p : ℝ} {q d : κ → ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : 0 < D) (hH : 0 < H) (hq : ∀ k ∈ T, 0 < q k) (hd : ∀ k ∈ T, 0 ≤ d k)
    (htot : p * PatternLots.meanStop T q d * H < (1 - p) * D) {k₀ : κ} (hk₀ : k₀ ∈ T) (hd₀ : 0 < d k₀)
    (hmin : ∀ k ∈ T, 0 < d k → d k₀ ≤ d k) :
    Low (PatternLots.searchV T K w p D H q d)
      {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (PatternLots.searchV T K w p D H q d) t} (min 1 (H / (D + d k₀ * H))) := by
  have key : ∀ u t, PatternLots.searchV T K w p D H q d id u - PatternLots.searchV T K w p D H q d id t =
      (u - t) * (p * PatternLots.meanStop T q d * H - (1 - p) * D) := fun u t => by
    rw [PatternLots.patternV_total, PatternLots.search_total]
  refine ⟨⟨fun t ht => ht.2, fun u t hut he => ?_⟩, fun t => ?_, ?_, min_le_left _ _, fun t ht => ?_⟩
  · have := key u t
    rw [he, sub_self] at this
    exact (mul_ne_zero (sub_ne_zero.2 hut) (sub_ne_zero.2 htot.ne)) this.symm
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.1, le_min h1.2 ((PatternLots.searchLots_iff hp0 hp1 hD hH hq hd htot hk₀ hd₀ hmin h1).1 h2)⟩
    · rintro ⟨h1, h2⟩
      have hm : t ∈ Icc (0 : ℝ) 1 := ⟨h1, h2.trans (min_le_left _ _)⟩
      exact ⟨hm, (PatternLots.searchLots_iff hp0 hp1 hD hH hq hd htot hk₀ hd₀ hmin hm).2 (h2.trans (min_le_right _ _))⟩
  · exact lt_min one_pos (div_pos hH (by linarith [mul_pos hd₀ hH]))
  · nlinarith [key t 0, mul_pos ht (sub_pos.2 htot)]

theorem Low.zero_mem {b : ℝ} (h : Low V S b) : (0 : ℝ) ∈ S := (h.mem 0).2 ⟨le_rfl, h.pos.le⟩
theorem Low.top_mem {b : ℝ} (h : Low V S b) : b ∈ S := (h.mem b).2 ⟨h.pos.le, le_rfl⟩
theorem Low.pos_of_ne {b t : ℝ} (h : Low V S b) (ht : t ∈ S) (hne : t ≠ 0) : 0 < t :=
  lt_of_le_of_ne ((h.mem t).1 ht).1 (Ne.symm hne)

theorem Low.free_iff {b t : ℝ} (h : Low V S b) (ht : t ∈ S) : (t = 0 ∨ V id 0 < V id t) ↔ t = 0 := by
  refine or_iff_left_of_imp fun hlt => ?_
  by_contra hne
  exact absurd hlt (not_lt.2 (h.falls t (h.pos_of_ne ht hne)).le)

section LowThms

variable {b : ℝ} {F : ℝ → Prop} (h : Low V S b) (hR : ∀ x ∈ S, ∀ y ∈ S, Rights x → Rights y)

include h hR in

theorem Low.harm (hr : Rises Vs) (hF : ∀ t ∈ S, F t → F b) :
    undom [SuffD Vs V S, fun _ => True, Rights, F] S = {b} :=
  kept_single h.top_mem (fun _ ht => suff_iff_top h.range hr h.top_mem (fun _ hs => ((h.mem _).1 hs).2) ht)
    (fun _ _ _ => trivial) hR hF

include h hR in

theorem Low.harm_curtails (hr : Rises Vs) (hF : ∀ t ∈ S, 0 < t → F t → F b) :
    undom [SuffD Vs V S, fun t => t = 0 ∨ V id 0 < V id t, Rights, F] S = {b, 0} := by
  refine kept_pair h.top_mem h.zero_mem (fun _ ht => suff_iff_top h.range hr h.top_mem
    (fun _ hs => ((h.mem _).1 hs).2) ht) (fun t ht hne k => absurd ((h.free_iff ht).1 k) hne) hR
    (fun t ht hne => hF t ht (h.pos_of_ne ht hne)) (Or.inl ⟨Or.inl rfl, fun k => h.pos.ne' ((h.free_iff h.top_mem).1 k)⟩)

include h hR in

theorem Low.harm_floor {Free : ℝ → Prop} (hFr : ∀ t ∈ S, t ≠ 0 → Free t → Free b) (hr : Rises Vs)
    (hF : ∀ t ∈ S, 0 < t → F t → F b) (h0 : F 0) (hb : ¬ F b) :
    undom [SuffD Vs V S, Free, Rights, F] S = {b, 0} :=
  kept_pair h.top_mem h.zero_mem (fun _ ht => suff_iff_top h.range hr h.top_mem
    (fun _ hs => ((h.mem _).1 hs).2) ht) hFr hR (fun t ht hne => hF t ht (h.pos_of_ne ht hne)) (Or.inr ⟨h0, hb⟩)

include h hR in

theorem Low.target {Free : ℝ → Prop} (hFr : ∀ t ∈ S, Free t → Free 0) (hf : Falls Vs) (hF : ∀ t ∈ S, F t → F 0) :
    undom [SuffD Vs V S, Free, Rights, F] S = {0} :=
  kept_single h.zero_mem (fun _ ht => suff_iff_bottom h.range hf h.zero_mem (fun _ hs => ((h.mem _).1 hs).1) ht)
    hFr hR hF

end LowThms

section Below

variable (hx0 : 0 < x) (hx1 : x < 1) (hD : 0 < D) (hH : 0 < H) (htot : x * H < (1 - x) * D)
  (hR : ∀ a ∈ SuspLeft x D H, ∀ b ∈ SuspLeft x D H, Rights a → Rights b)

include hx0 hx1 hD hH htot hR in

theorem below_harm (hr : Rises Vs) (hDH : D ≤ H) (L : ℝ) :
    undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), fun _ => True, Rights, FloorR (-D) (-H) L] (SuspLeft x D H) =
      {H / (D + H)} := by
  have h := low_susp hx0 hx1 hD hH htot
  have h1 : H / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine h.harm hR hr fun t ht k => ?_
  have := k.1 ((((h.mem t).1 ht).2).trans_lt h1)
  exact ⟨fun _ => this, fun _ => by linarith⟩

include hx0 hx1 hD hH htot hR in

theorem below_harm_two (hr : Rises Vs) :
    (∀ L, undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), fun t => t = 0 ∨ SuspV x D H id 0 < SuspV x D H id t, Rights,
      FloorR (-D) (-H) L] (SuspLeft x D H) = {H / (D + H), 0}) ∧
    (H < D → undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), fun _ => True, Rights, FloorR (-D) (-H) (-H)]
      (SuspLeft x D H) = {H / (D + H), 0}) := by
  have h := low_susp hx0 hx1 hD hH htot
  have h1 : H / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hF : ∀ L, ∀ t ∈ SuspLeft x D H, 0 < t → FloorR (-D) (-H) L t → FloorR (-D) (-H) L (H / (D + H)) :=
    fun L t ht h0 k => ⟨fun _ => k.1 ((((h.mem t).1 ht).2).trans_lt h1), fun _ => k.2 h0⟩
  refine ⟨fun L => h.harm_curtails hR hr (hF L), fun hlt => h.harm_floor hR (fun _ _ _ _ => trivial) hr (hF _)
    ⟨fun _ => le_rfl, fun k => absurd k (lt_irrefl 0)⟩ fun k => ?_⟩
  have := k.2 h.pos
  linarith

include hx0 hx1 hD hH htot hR in

theorem below_target (hf : Falls Vs) (hFr : ∀ t ∈ SuspLeft x D H, Free t → Free 0) (L : ℝ) :
    undom [SuffD Vs (SuspV x D H) (SuspLeft x D H), Free, Rights, FloorR (-D) (-H) L] (SuspLeft x D H) = {0} := by
  have h := low_susp hx0 hx1 hD hH htot
  have h1 : H / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact h.target hR hFr hf fun t ht k =>
    ⟨fun _ => k.1 ((((h.mem t).1 ht).2).trans_lt h1), fun k => absurd k (lt_irrefl 0)⟩

end Below

section Partial

variable {b : ℝ} (h : Low V S b) (hR : ∀ x ∈ S, ∀ y ∈ S, Rights x → Rights y)

include h hR in

theorem partial_harm (hr : Rises Vs) (hDH : D ≤ H) (L : ℝ) :
    undom [SuffD Vs V S, fun _ => True, Rights, FloorP D H L] S = {b} :=
  h.harm hR hr fun _ _ k => ⟨k.1, fun _ => by linarith [k.1]⟩

include h hR in

theorem partial_harm_two (hr : Rises Vs) :
    (∀ L, undom [SuffD Vs V S, fun t => t = 0 ∨ V id 0 < V id t, Rights, FloorP D H L] S = {b, 0}) ∧
      (H < D → undom [SuffD Vs V S, fun _ => True, Rights, FloorP D H (-H)] S = {b, 0}) :=
  ⟨fun _ => h.harm_curtails hR hr fun _ _ h0 k => ⟨k.1, fun _ => k.2 h0⟩,
    fun hlt => h.harm_floor hR (fun _ _ _ _ => trivial) hr (fun _ _ h0 k => ⟨k.1, fun _ => k.2 h0⟩)
      ⟨le_rfl, fun k => absurd k (lt_irrefl 0)⟩ fun k => by have := k.2 h.pos; linarith⟩

include h hR in

theorem partial_target (hf : Falls Vs) (hFr : ∀ t ∈ S, Free t → Free 0) (L : ℝ) :
    undom [SuffD Vs V S, Free, Rights, FloorP D H L] S = {0} :=
  h.target hR hFr hf fun _ _ k => ⟨k.1, fun k => absurd k (lt_irrefl 0)⟩

include h hR in

theorem partial_curtails {Suff : ℝ → Prop} (h0 : Suff 0) (L : ℝ) :
    undom [Suff, fun t => t = 0 ∨ V id 0 < V id t, Rights, FloorP D H L] S = {0} := by
  refine undom_eq_single _ _ h.zero_mem (fun P hP t ht hPt => ?_) fun t ht hne =>
    ⟨_, by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl), Or.inl rfl, fun k => hne ((h.free_iff ht).1 k)⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h0
  · exact Or.inl rfl
  · exact hR t ht 0 h.zero_mem hPt
  · exact ⟨hPt.1, fun k => absurd k (lt_irrefl 0)⟩

include h hR in

theorem partial_free {Suff : ℝ → Prop} (hS : ∀ t ∈ S, Suff t) :
    (D ≤ H → ∀ L, undom [Suff, fun _ => True, Rights, FloorP D H L] S = S) ∧
      (H < D → undom [Suff, fun _ => True, Rights, FloorP D H (-H)] S = {0}) := by
  constructor
  · intro hDH L
    refine undom_eq_self_of_const _ _ fun P hP u hu t ht hPu => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hS t ht
    · trivial
    · exact hR u hu t ht hPu
    · exact ⟨hPu.1, fun _ => by linarith [hPu.1]⟩
  · intro hlt
    have hF0 : FloorP D H (-H) 0 := ⟨le_rfl, fun k => absurd k (lt_irrefl 0)⟩
    refine undom_eq_single _ _ h.zero_mem (fun P hP t ht hPt => ?_) fun t ht hne =>
      ⟨FloorP D H (-H), by simp, hF0, fun k => ?_⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact hS 0 h.zero_mem
      · trivial
      · exact hR t ht 0 h.zero_mem hPt
      · exact hF0
    · have := k.2 (h.pos_of_ne ht hne); linarith

end Partial

end Alike

section Gap

variable {p g D H : ℝ} {Free Rights : ℝ → Prop}

noncomputable abbrev top (g D H : ℝ) : ℝ := clamp01 ((g + H) / (D + H))

abbrev FloorG (g D H L : ℝ) : ℝ → Prop := FloorR (min (-g) (-D)) (min (-g - H) 0) L

theorem low_gap (hp : 0 < p) (hD : 0 < D) (hH : 0 < H) (htot : p * H < D) (hgH : 0 < g + H) :
    Low (Precaution.V p g D H) (LeftG p g D H) (top g D H) := by
  refine ⟨⟨fun t ht => ht.2, fun u t hut he => ?_⟩, fun t => mem_leftG_iff hp hD hH htot, ?_, (clamp01_mem _).2,
    fun t ht => ?_⟩
  · have := precG_total (p := p) (g := g) (c := D) (d := H) u t
    rw [he, sub_self] at this
    exact (mul_ne_zero (sub_ne_zero.2 hut) (sub_ne_zero.2 htot.ne)) this.symm
  · exact lt_max_of_lt_right (lt_min one_pos (div_pos hgH (by linarith)))
  · nlinarith [precG_total (p := p) (g := g) (c := D) (d := H) t 0, mul_pos ht (sub_pos.2 htot)]

theorem top_eq_one (hD : 0 < D) (hH : 0 < H) (h : D ≤ g) : top g D H = 1 := by
  have : 1 ≤ (g + H) / (D + H) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold top clamp01
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem top_lt_one (hD : 0 < D) (hH : 0 < H) (h : g < D) : top g D H < 1 := by
  have : (g + H) / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact max_lt one_pos (lt_of_le_of_lt (min_le_right _ _) this)

theorem floor_between {mA mB L t : ℝ} (h0 : 0 < t) (h1 : t < 1) (k : FloorR mA mB L t) (s : ℝ) : FloorR mA mB L s :=
  ⟨fun _ => k.1 h1, fun _ => k.2 h0⟩

section Thms

variable (hp : 0 < p) (hD : 0 < D) (hH : 0 < H) (htot : p * H < D)
  (hR : ∀ a ∈ LeftG p g D H, ∀ b ∈ LeftG p g D H, Rights a → Rights b)

include hp hD hH htot hR in

theorem gap_harm_curtails (hgH : 0 < g + H) (hr : Rises Vs) (L : ℝ) :
    undom [SuffD Vs (Precaution.V p g D H) (LeftG p g D H),
      fun t => t = 0 ∨ Precaution.V p g D H id 0 < Precaution.V p g D H id t, Rights, FloorG g D H L] (LeftG p g D H) =
      {top g D H, 0} := by
  have h := low_gap hp hD hH htot hgH
  refine h.harm_curtails hR hr fun t ht h0 k => ?_
  rcases ((h.mem t).1 ht).2.eq_or_lt with e | hlt
  · exact e ▸ k
  · exact floor_between h0 (hlt.trans_le h.le_one) k _

include hp hD hH htot hR in

theorem gap_target (hgH : 0 < g + H) (hgD : g < D) (hf : Falls Vs) (hFr : ∀ t ∈ LeftG p g D H, Free t → Free 0)
    (L : ℝ) :
    undom [SuffD Vs (Precaution.V p g D H) (LeftG p g D H), Free, Rights, FloorG g D H L] (LeftG p g D H) = {0} := by
  have h := low_gap hp hD hH htot hgH
  refine h.target hR hFr hf fun t ht k => ?_
  by_cases h0 : t = 0
  · exact h0 ▸ k
  · exact floor_between (h.pos_of_ne ht h0) (((h.mem t).1 ht).2.trans_lt (top_lt_one hD hH hgD)) k 0

include hp hD hH htot hR in

theorem gap_target_high (hgD : D ≤ g) (hf : Falls Vs) (hFr : ∀ t ∈ LeftG p g D H, Free t → Free 0) (L : ℝ) :
    (-g - H < L → L ≤ -g → undom [SuffD Vs (Precaution.V p g D H) (LeftG p g D H), Free, Rights, FloorG g D H L]
      (LeftG p g D H) = {0, 1}) ∧
      (L ≤ -g - H ∨ -g < L → undom [SuffD Vs (Precaution.V p g D H) (LeftG p g D H), Free, Rights, FloorG g D H L]
        (LeftG p g D H) = {0}) := by
  have h := low_gap (g := g) hp hD hH htot (by linarith)
  have h1 : (1 : ℝ) ∈ LeftG p g D H := top_eq_one hD hH hgD ▸ h.top_mem
  have mA : min (-g) (-D) = -g := min_eq_left (by linarith)
  have mB : min (-g - H) 0 = -g - H := min_eq_left (by linarith)
  unfold FloorG
  rw [mA, mB]
  constructor
  · intro a1 a2
    refine kept_pair h.zero_mem h1 (fun _ ht => suff_iff_bottom h.range hf h.zero_mem
      (fun _ hs => ((h.mem _).1 hs).1) ht) (fun t ht _ => hFr t ht) hR (fun t ht hne k => ?_)
      (Or.inr ⟨⟨fun k => absurd k (lt_irrefl 1), fun _ => a2⟩, fun k => ?_⟩)
    · have := k.1 (lt_of_le_of_ne ht.1.2 hne); linarith
    · have := k.1 one_pos; linarith
  · intro a
    refine h.target hR hFr hf fun t ht k => ⟨fun _ => ?_, fun k => absurd k (lt_irrefl 0)⟩
    rcases a with a | a
    · exact a
    · by_cases h0 : t = 0
      · exact k.1 (h0 ▸ one_pos)
      · have := k.2 (h.pos_of_ne ht h0); linarith

include hp hD hH htot hR in

theorem gap_curtails_high (hgD : D ≤ g) {Suff : ℝ → Prop} (h0 : Suff 0) {L : ℝ} (hL : -g - H < L) (hL' : L ≤ -g) :
    undom [Suff, fun t => t = 0 ∨ Precaution.V p g D H id 0 < Precaution.V p g D H id t, Rights, FloorG g D H L]
      (LeftG p g D H) = {0, 1} := by
  have h := low_gap (g := g) hp hD hH htot (by linarith)
  have h1 : (1 : ℝ) ∈ LeftG p g D H := top_eq_one hD hH hgD ▸ h.top_mem
  have mA : min (-g) (-D) = -g := min_eq_left (by linarith)
  have mB : min (-g - H) 0 = -g - H := min_eq_left (by linarith)
  unfold FloorG
  rw [mA, mB]
  have F1 : FloorR (-g) (-g - H) L 1 := ⟨fun k => absurd k (lt_irrefl 1), fun _ => hL'⟩
  have F' : ∀ t ∈ LeftG p g D H, t ≠ 1 → ¬ FloorR (-g) (-g - H) L t := fun t ht hne k => by
    have := k.1 (lt_of_le_of_ne ht.1.2 hne); linarith
  ext t
  simp only [undom, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hnd⟩
    by_contra hne
    push Not at hne
    refine hnd 0 h.zero_mem ⟨fun P hP hPt => ?_, _, List.mem_cons_of_mem _ (List.mem_cons_self ..), Or.inl rfl,
      fun k => hne.1 ((h.free_iff ht).1 k)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact h0
    · exact Or.inl rfl
    · exact hR t ht 0 h.zero_mem hPt
    · exact absurd hPt (F' t ht hne.2)
  · rintro (rfl | rfl)
    · refine ⟨h.zero_mem, fun c hc ⟨k1, P, hP, hPc, hPt⟩ => hPt ?_⟩
      have : c = 0 := (h.free_iff hc).1 (k1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Or.inl rfl))
      exact this ▸ hPc
    · refine ⟨h1, fun c hc ⟨k1, P, hP, hPc, hPt⟩ => hPt ?_⟩
      by_cases hc1 : c = 1
      · exact hc1 ▸ hPc
      · exact absurd (k1 _ (by simp) F1) (F' c hc hc1)

include hp hD hH htot in

theorem gap_suff_all (hVs : (∃ r, Vs = fun φ => Precaution.V p g D H fun y => φ (y + r)) ∨
    (g ≤ 0 ∧ Vs = Precaution.V p 0 D H)) {t : ℝ} (ht : t ∈ LeftG p g D H) :
    SuffD Vs (Precaution.V p g D H) (LeftG p g D H) t := by
  rcases hVs with ⟨r, rfl⟩ | ⟨hg, rfl⟩
  · intro u hu ⟨h1, φ, hφ, hlt⟩
    have sh : ∀ ψ : ℝ → ℝ, Chooser ψ → ∀ s, Chooser fun y => ψ (y + s) := fun ψ hψ s => by
      refine ⟨fun a b hab => hψ.1 (by linarith), convex_univ, fun a _ b _ α β hα hβ hαβ => ?_⟩
      have := hψ.2.2 (Set.mem_univ (a + s)) (Set.mem_univ (b + s)) hα hβ hαβ
      simp only [smul_eq_mul] at this ⊢
      rwa [show α * (a + s) + β * (b + s) = α * a + β * b + s by linear_combination s * hαβ] at this
    refine absurd ⟨fun ψ hψ => ?_, _, sh φ hφ r, hlt⟩ (ht.2.2 u hu.1)
    have := h1 _ (sh ψ hψ (-r))
    simpa only [add_neg_cancel_right, neg_add_cancel_right] using this
  · refine suffD_of_permitted (S := LeftG p g D H) (fun _ (k : _ ∈ LeftG p g D H) => k.1) ((Precaution.permitted_iff hp hD hH htot ht.1).2 ?_)
    refine ((mem_leftG_iff hp hD hH htot).1 ht).2.trans ?_
    unfold clamp01
    exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))

theorem level_eq (hD : 0 < D) (hH : 0 < H) : clamp01 ((0 + H) / (D + H)) = H / (D + H) := by
  rw [zero_add]
  exact clamp01_of_mem (by positivity) (by rw [div_le_one (by linarith)]; linarith)

include hp hD hH htot in

theorem gap_suff_iff (hg : 0 < g) {t : ℝ} (ht : t ∈ LeftG p g D H) :
    SuffD (Precaution.V p 0 D H) (Precaution.V p g D H) (LeftG p g D H) t ↔ t ≤ H / (D + H) := by
  have h := low_gap (g := g) hp hD hH htot (by linarith)
  constructor
  · intro hs
    by_contra hlt
    push Not at hlt
    have hρ : H / (D + H) ∈ LeftG p g D H :=
      (h.mem _).2 ⟨by positivity, hlt.le.trans ((h.mem t).1 ht).2⟩
    have e : cross (-0 - H) H 0 D = (0 + H) / (D + H) := by unfold cross; rw [add_comm H D]; ring
    have hb := beats_of_gt_of_lt (K := fun φ => (1 - p) * φ (-0)) (s₁ := p) (b₁ := -0 - H) (d₁ := H) (s₂ := 1)
      (b₂ := 0) (d₂ := D) hp one_pos hH hD (by linarith) ht.1.2 (by rw [e, level_eq hD hH]; exact hlt)
    rw [e, level_eq hD hH, ← Precaution.V_eq] at hb
    exact h.range.split hρ ht hlt.ne (hs _ hρ hb)
  · intro hle
    exact suffD_of_permitted (S := LeftG p g D H) (fun _ (k : _ ∈ LeftG p g D H) => k.1)
      ((Precaution.permitted_iff hp hD hH htot ht.1).2 (by rw [level_eq hD hH]; exact hle))

theorem kept_split {Suff F : ℝ → Prop} {ρ : ℝ} (hs : ∀ t ∈ S, (Suff t ↔ t ≤ ρ))
    (hR : ∀ x ∈ S, ∀ y ∈ S, Rights x → Rights y)
    (h0 : (0 : ℝ) ∈ S) (hρ : 0 ≤ ρ) :
    ((∀ x ∈ S, ∀ y ∈ S, F x → F y) → undom [Suff, fun _ => True, Rights, F] S = {t | t ∈ S ∧ t ≤ ρ}) ∧
      ((1 : ℝ) ∈ S → ρ < 1 → (∀ t ∈ S, (F t ↔ t = 1)) →
        undom [Suff, fun _ => True, Rights, F] S = {t | t ∈ S ∧ t ≤ ρ} ∪ {1}) ∧
      ((∀ t ∈ S, (F t ↔ t = 0)) → undom [Suff, fun _ => True, Rights, F] S = {0}) := by
  have dom : ∀ {P : ℝ → Prop}, P ∈ [Suff, fun _ => True, Rights, F] → P = Suff ∨ (∀ t, P t) ∨ P = Rights ∨ P = F := by
    intro P hP
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl fun _ => trivial)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨fun hF => ?_, fun h1 hρ1 hF => ?_, fun hF => ?_⟩
  · ext t
    constructor
    · rintro ⟨ht, hnd⟩
      refine ⟨ht, ?_⟩
      by_contra hn
      refine hnd 0 h0 ⟨fun P hP hPt => ?_, Suff, by simp, (hs 0 h0).2 hρ, fun k => hn ((hs t ht).1 k)⟩
      rcases dom hP with rfl | k | rfl | rfl
      · exact (hs 0 h0).2 hρ
      · exact k 0
      · exact hR t ht 0 h0 hPt
      · exact hF t ht 0 h0 hPt
    · rintro ⟨ht, hle⟩
      refine ⟨ht, fun c hc ⟨_, P, hP, hPc, hPt⟩ => hPt ?_⟩
      rcases dom hP with rfl | k | rfl | rfl
      · exact (hs t ht).2 hle
      · exact k t
      · exact hR c hc t ht hPc
      · exact hF c hc t ht hPc
  · ext t
    constructor
    · rintro ⟨ht, hnd⟩
      by_contra hn
      have hn1 : t ≠ 1 := fun e => hn (Or.inr e)
      have hn2 : ¬ t ≤ ρ := fun e => hn (Or.inl ⟨ht, e⟩)
      refine hnd 1 h1 ⟨fun P hP hPt => ?_, F, by simp, (hF 1 h1).2 rfl, fun k => hn1 ((hF t ht).1 k)⟩
      rcases dom hP with rfl | k | rfl | rfl
      · exact absurd ((hs t ht).1 hPt) hn2
      · exact k 1
      · exact hR t ht 1 h1 hPt
      · exact (hF 1 h1).2 rfl
    · rintro (⟨ht, hle⟩ | e)
      · refine ⟨ht, fun c hc ⟨k1, P, hP, hPc, hPt⟩ => hPt ?_⟩
        have hcρ := (hs c hc).1 (k1 Suff (by simp) ((hs t ht).2 hle))
        rcases dom hP with rfl | k | rfl | rfl
        · exact (hs t ht).2 hle
        · exact k t
        · exact hR c hc t ht hPc
        · exact absurd ((hF c hc).1 hPc) (by linarith)
      · rw [Set.mem_singleton_iff] at e
        subst e
        refine ⟨h1, fun c hc ⟨k1, P, hP, hPc, hPt⟩ => hPt ?_⟩
        have : c = 1 := (hF c hc).1 (k1 F (by simp) ((hF 1 h1).2 rfl))
        exact this ▸ hPc
  · refine undom_eq_single _ _ h0 (fun P hP t ht hPt => ?_) fun t ht hne =>
      ⟨F, by simp, (hF 0 h0).2 rfl, fun k => hne ((hF t ht).1 k)⟩
    rcases dom hP with rfl | k | rfl | rfl
    · exact (hs 0 h0).2 hρ
    · exact k 0
    · exact hR t ht 0 h0 hPt
    · exact (hF 0 h0).2 rfl

include hp hD hH htot hR in

theorem gap_open_mid (hg : 0 < g) (hgD : g < D) (hDg : D ≤ g + H) (L : ℝ) :
    undom [SuffD (Precaution.V p 0 D H) (Precaution.V p g D H) (LeftG p g D H), fun _ => True, Rights, FloorG g D H L]
      (LeftG p g D H) = {t | 0 ≤ t ∧ t ≤ H / (D + H)} := by
  have h := low_gap (g := g) hp hD hH htot (by linarith)
  have hlt : ∀ t ∈ LeftG p g D H, t < 1 := fun t ht => ((h.mem t).1 ht).2.trans_lt (top_lt_one hD hH hgD)
  have hF : ∀ x ∈ LeftG p g D H, ∀ y ∈ LeftG p g D H, FloorG g D H L x → FloorG g D H L y := fun x hx y _ k => by
    have := k.1 (hlt x hx)
    refine ⟨fun _ => this, fun _ => this.trans ?_⟩
    exact (min_le_left _ _).trans (le_min (by linarith) (by linarith))
  rw [(kept_split (F := FloorG g D H L) (fun t ht => gap_suff_iff hp hD hH htot hg ht) hR h.zero_mem
    (by positivity)).1 hF]
  · ext t
    constructor
    · rintro ⟨k1, k2⟩; exact ⟨k1.1.1, k2⟩
    rintro ⟨k1, k2⟩
    refine ⟨(h.mem t).2 ⟨k1, k2.trans ?_⟩, k2⟩
    rw [← level_eq hD hH]
    unfold top clamp01
    exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith)))

include hp hD hH htot hR in

theorem gap_open_high (hgD : D ≤ g) :
    undom [SuffD (Precaution.V p 0 D H) (Precaution.V p g D H) (LeftG p g D H), fun _ => True, Rights,
      FloorG g D H (-g)] (LeftG p g D H) = {t | 0 ≤ t ∧ t ≤ H / (D + H)} ∪ {1} := by
  have h := low_gap (g := g) hp hD hH htot (by linarith)
  have h1 : (1 : ℝ) ∈ LeftG p g D H := top_eq_one hD hH hgD ▸ h.top_mem
  have hρ : H / (D + H) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hF : ∀ t ∈ LeftG p g D H, (FloorG g D H (-g) t ↔ t = 1) := fun t ht => by
    constructor
    · intro k
      by_contra hne
      have := (k.1 (lt_of_le_of_ne ht.1.2 hne)).trans (min_le_left _ _)
      linarith
    · rintro rfl
      exact ⟨fun k => absurd k (lt_irrefl 1), fun _ => le_min le_rfl (by linarith)⟩
  rw [(kept_split (F := FloorG g D H (-g)) (fun t ht => gap_suff_iff hp hD hH htot (by linarith) ht) hR h.zero_mem
    (by positivity)).2.1 h1 hρ hF]
  congr 1
  ext t
  constructor
  · rintro ⟨k1, k2⟩; exact ⟨k1.1.1, k2⟩
  · rintro ⟨k1, k2⟩
    exact ⟨(h.mem t).2 ⟨k1, by rw [top_eq_one hD hH hgD]; linarith⟩, k2⟩

include hp hD hH htot hR in

theorem gap_open_low (hg : 0 < g) (hgD : g + H < D) :
    undom [SuffD (Precaution.V p 0 D H) (Precaution.V p g D H) (LeftG p g D H), fun _ => True, Rights,
      FloorG g D H (-g - H)] (LeftG p g D H) = {0} := by
  have h := low_gap (g := g) hp hD hH htot (by linarith)
  refine (kept_split (F := FloorG g D H (-g - H)) (fun t ht => gap_suff_iff hp hD hH htot hg ht) hR h.zero_mem
    (by positivity)).2.2 fun t ht => ?_
  constructor
  · intro k
    by_contra hne
    have := (k.2 (h.pos_of_ne ht hne)).trans (min_le_right _ _)
    linarith
  · rintro rfl
    exact ⟨fun _ => le_min le_rfl (by linarith), fun k => absurd k (lt_irrefl 0)⟩

end Thms

end Gap

theorem example_pain (L : ℝ) :
    undom [SuffD (fun φ t => 0 + 1 / 4 * φ (-4 + t * 4)) (SuspV (1 / 4) 2 4) (SuspLeft (1 / 4) 2 4), fun _ => True,
      fun _ => True, FloorR (-2) (-4) L] (SuspLeft (1 / 4) 2 4) = {2 / 3} := by
  have := below_harm (x := 1 / 4) (D := 2) (H := 4) (Rights := fun _ => True) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ _ _ _ _ => trivial)
    (rises_one (K := fun _ => 0) (m := 1 / 4) (a := -4) (H := 4) (by norm_num) (by norm_num)) (by norm_num) L
  rw [this]; norm_num

theorem example_open :
    undom [SuffD (Precaution.V (1 / 2) 0 1 1) (Precaution.V (1 / 2) 2 1 1) (LeftG (1 / 2) 2 1 1), fun _ => True,
      fun _ => True, FloorG 2 1 1 (-2)] (LeftG (1 / 2) 2 1 1) = {t | 0 ≤ t ∧ t ≤ 1 / 2} ∪ {1} := by
  have := gap_open_high (p := 1 / 2) (g := 2) (D := 1) (H := 1) (Rights := fun _ => True) (by norm_num) one_pos one_pos
    (by norm_num) (fun _ _ _ _ _ => trivial) (by norm_num)
  rw [this]; norm_num

end Lex.OneSuffering
