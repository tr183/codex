import Lex.Step1DefaultsA
import Lex.SettledFamilies
import Lex.GeneralTheorems

open Finset

namespace Lex
namespace BandsPeriods

section Model

def V (f : ℕ → ℝ) (N : ℕ) : ℝ := ∑ t ∈ range N, f t

def Crossing (f : ℕ → ℝ) (T : ℕ) : Prop := (∀ t < T, 0 ≤ f t) ∧ ∀ t, T ≤ t → f t ≤ 0

def StrictCrossing (f : ℕ → ℝ) (T : ℕ) : Prop := (∀ t < T, 0 < f t) ∧ ∀ t, T ≤ t → f t < 0

theorem StrictCrossing.crossing {f : ℕ → ℝ} {T : ℕ} (h : StrictCrossing f T) : Crossing f T :=
  ⟨fun t ht => (h.1 t ht).le, fun t ht => (h.2 t ht).le⟩

theorem V_add {f : ℕ → ℝ} {N M : ℕ} (h : N ≤ M) : V f M = V f N + ∑ t ∈ Ico N M, f t := by
  unfold V; rw [sum_range_add_sum_Ico _ h]

theorem V_mono_below {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) {N M : ℕ} (hNM : N ≤ M) (hM : M ≤ T) :
    V f N ≤ V f M := by
  rw [V_add hNM]
  have : 0 ≤ ∑ t ∈ Ico N M, f t :=
    sum_nonneg fun t ht => h.1 t (lt_of_lt_of_le (mem_Ico.1 ht).2 hM)
  linarith

theorem V_anti_above {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) {N M : ℕ} (hT : T ≤ N) (hNM : N ≤ M) :
    V f M ≤ V f N := by
  rw [V_add hNM]
  have : ∑ t ∈ Ico N M, f t ≤ 0 :=
    sum_nonpos fun t ht => h.2 t (hT.trans (mem_Ico.1 ht).1)
  linarith

theorem V_monotoneOn {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) : MonotoneOn (V f) (Set.Iic T) :=
  fun _ _ _ hM hNM => V_mono_below h hNM hM

theorem V_antitoneOn {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) : AntitoneOn (V f) (Set.Ici T) :=
  fun _ hN _ _ hNM => V_anti_above h hN hNM

theorem V_le_crossing {f : ℕ → ℝ} {T : ℕ} (h : Crossing f T) (N : ℕ) : V f N ≤ V f T := by
  rcases le_total N T with hN | hN
  · exact V_mono_below h hN le_rfl
  · exact V_anti_above h le_rfl hN

theorem V_strictMono_below {f : ℕ → ℝ} {T : ℕ} (h : StrictCrossing f T) {N M : ℕ} (hNM : N < M) (hM : M ≤ T) :
    V f N < V f M := by
  rw [V_add hNM.le]
  have : 0 < ∑ t ∈ Ico N M, f t :=
    sum_pos (fun t ht => h.1 t (lt_of_lt_of_le (mem_Ico.1 ht).2 hM)) ⟨N, mem_Ico.2 ⟨le_rfl, hNM⟩⟩
  linarith

theorem V_strictAnti_above {f : ℕ → ℝ} {T : ℕ} (h : StrictCrossing f T) {N M : ℕ} (hT : T ≤ N) (hNM : N < M) :
    V f M < V f N := by
  rw [V_add hNM.le]
  have : ∑ t ∈ Ico N M, f t < 0 :=
    sum_neg (fun t ht => h.2 t (hT.trans (mem_Ico.1 ht).1)) ⟨N, mem_Ico.2 ⟨le_rfl, hNM⟩⟩
  linarith

theorem V_lt_crossing {f : ℕ → ℝ} {T : ℕ} (h : StrictCrossing f T) {N : ℕ} (hN : N ≠ T) : V f N < V f T := by
  rcases lt_or_gt_of_ne hN with hN | hN
  · exact V_strictMono_below h hN le_rfl
  · exact V_strictAnti_above h le_rfl hN

theorem antitone_sub {b c : ℕ → ℝ} (hb : Antitone b) (hc : Monotone c) : Antitone fun t => b t - c t :=
  fun _ _ h => sub_le_sub (hb h) (hc h)

noncomputable def firstCross (b c : ℕ → ℝ) (h : ∃ t, b t ≤ c t) : ℕ := by
  classical exact Nat.find h

theorem crossing_firstCross {b c : ℕ → ℝ} (hb : Antitone b) (hc : Monotone c) (h : ∃ t, b t ≤ c t) :
    Crossing (fun t => b t - c t) (firstCross b c h) := by
  classical
  unfold firstCross
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := Nat.find_min h ht
    simp only [not_le] at this
    simp only; linarith
  · have h0 := Nat.find_spec h
    have := antitone_sub hb hc ht
    simp only at this ⊢
    linarith

theorem strictCrossing_of_strictAnti {f : ℕ → ℝ} (hf : StrictAnti f) {T : ℕ} (hT : f T < 0)
    (hT' : ∀ t < T, 0 < f t) : StrictCrossing f T :=
  ⟨hT', fun _ ht => lt_of_le_of_lt (hf.antitone ht) hT⟩

theorem best_period {b c : ℕ → ℝ} (hb : Antitone b) (hc : Monotone c) (h : ∃ t, b t ≤ c t) (N : ℕ) :
    V (fun t => b t - c t) N ≤ V (fun t => b t - c t) (firstCross b c h) :=
  V_le_crossing (crossing_firstCross hb hc h) N

end Model

section Edge

variable {Θ : Type*} (f : Θ → ℕ → ℝ) (T : Θ → ℕ) (A : Set Θ)

theorem edge_lower (hc : ∀ θ ∈ A, Crossing (f θ) (T θ)) {d : ℕ} (hd : ∀ θ ∈ A, d ≤ T θ)
    (htight : ∃ θ ∈ A, T θ = d ∧ StrictCrossing (f θ) d) :
    (∀ θ ∈ A, ∀ N ≤ d, V (f θ) N ≤ V (f θ) d) ∧ ∀ N, d < N → ∃ θ ∈ A, V (f θ) N < V (f θ) d := by
  refine ⟨General.edge_low (fun θ => V (f θ)) T A (fun θ hθ => V_monotoneOn (hc θ hθ)) hd, fun N hN => ?_⟩
  obtain ⟨θ, hθ, -, hs⟩ := htight
  exact ⟨θ, hθ, V_strictAnti_above hs le_rfl hN⟩

theorem edge_upper (hc : ∀ θ ∈ A, Crossing (f θ) (T θ)) {d : ℕ} (hd : ∀ θ ∈ A, T θ ≤ d)
    (htight : ∃ θ ∈ A, T θ = d ∧ StrictCrossing (f θ) d) :
    (∀ θ ∈ A, ∀ N, d ≤ N → V (f θ) N ≤ V (f θ) d) ∧ ∀ N < d, ∃ θ ∈ A, V (f θ) N < V (f θ) d := by
  refine ⟨General.edge_high (fun θ => V (f θ)) T A (fun θ hθ => V_antitoneOn (hc θ hθ)) hd, fun N hN => ?_⟩
  obtain ⟨θ, hθ, -, hs⟩ := htight
  exact ⟨θ, hθ, V_strictMono_below hs hN le_rfl⟩

theorem band_split {lo hi : ℕ} (hlo : ∃ θ ∈ A, StrictCrossing (f θ) lo) (hhi : ∃ θ ∈ A, StrictCrossing (f θ) hi)
    {N M : ℕ} (hN : lo ≤ N) (hNM : N < M) (hM : M ≤ hi) :
    (∃ θ ∈ A, V (f θ) M < V (f θ) N) ∧ ∃ θ ∈ A, V (f θ) N < V (f θ) M := by
  obtain ⟨θ₁, h₁, s₁⟩ := hlo
  obtain ⟨θ₂, h₂, s₂⟩ := hhi
  exact ⟨⟨θ₁, h₁, V_strictAnti_above s₁ hN hNM⟩, ⟨θ₂, h₂, V_strictMono_below s₂ hNM hM⟩⟩

theorem outside_band (hc : ∀ θ ∈ A, Crossing (f θ) (T θ)) {lo hi : ℕ} (hlo : ∀ θ ∈ A, lo ≤ T θ)
    (hhi : ∀ θ ∈ A, T θ ≤ hi) :
    (∀ θ ∈ A, ∀ N M, N ≤ M → M ≤ lo → V (f θ) N ≤ V (f θ) M) ∧
      ∀ θ ∈ A, ∀ N M, hi ≤ N → N ≤ M → V (f θ) M ≤ V (f θ) N :=
  ⟨fun θ hθ _ _ h hM => V_mono_below (hc θ hθ) h (hM.trans (hlo θ hθ)),
    fun θ hθ _ _ hN h => V_anti_above (hc θ hθ) ((hhi θ hθ).trans hN) h⟩

end Edge

section Closed

theorem linear_singlePeaked {b₀ c₀ kb kc : ℝ} (hK : 0 < kb + kc) :
    General.SinglePeaked (ChoicesSettled.held (b₀ - c₀) (kb + kc)) ((b₀ - c₀) / (kb + kc)) :=
  General.singlePeaked_quadratic hK

theorem linear_edge {b₀ c₀ kb kc blo chi kbhi kchi : ℝ} (hb : blo ≤ b₀) (hc : c₀ ≤ chi) (hkb : kb ≤ kbhi)
    (hkc : kc ≤ kchi) (h0 : chi ≤ blo) (hK : 0 < kb + kc) :
    (blo - chi) / (kbhi + kchi) ≤ (b₀ - c₀) / (kb + kc) :=
  div_le_div₀ (by linarith) (by linarith) hK (by linarith)

theorem linear_edge_rule {b₀ c₀ kb kc blo chi kbhi kchi : ℝ} (hb : blo ≤ b₀) (hc : c₀ ≤ chi) (hkb : kb ≤ kbhi)
    (hkc : kc ≤ kchi) (h0 : chi ≤ blo) (hK : 0 < kb + kc) {D : ℝ} (hD : D ≤ (blo - chi) / (kbhi + kchi)) :
    ChoicesSettled.held (b₀ - c₀) (kb + kc) D ≤
      ChoicesSettled.held (b₀ - c₀) (kb + kc) ((blo - chi) / (kbhi + kchi)) :=
  (General.default_level _).1 _ _ D (linear_singlePeaked hK) (linear_edge hb hc hkb hkc h0 hK) hD

theorem linear_edge_tight {blo chi kbhi kchi : ℝ} (hK : 0 < kbhi + kchi) {D : ℝ}
    (hD : (blo - chi) / (kbhi + kchi) < D) :
    ChoicesSettled.held (blo - chi) (kbhi + kchi) D <
      ChoicesSettled.held (blo - chi) (kbhi + kchi) ((blo - chi) / (kbhi + kchi)) := by
  set p := (blo - chi) / (kbhi + kchi) with hp
  have hA : blo - chi = (kbhi + kchi) * p := by rw [hp]; field_simp
  unfold ChoicesSettled.held
  rw [hA]
  have : 0 < (D - p) ^ 2 := by nlinarith
  nlinarith

theorem geometric_cross_iff {B C r : ℝ} (hB : 0 < B) (hC : 0 < C) (hr0 : 0 < r) (t : ℕ) :
    B * r ^ t ≤ C ↔ Real.log (B / C) ≤ t * Real.log (1 / r) := by
  have hrt : 0 < r ^ t := pow_pos hr0 t
  have h1 : B * r ^ t ≤ C ↔ B / C ≤ (1 / r) ^ t := by
    rw [one_div_pow, le_div_iff₀ hrt, div_mul_eq_mul_div, div_le_one hC]
  rw [h1, ← Real.log_le_log_iff (div_pos hB hC) (pow_pos (one_div_pos.2 hr0) t), Real.log_pow]

theorem geometric_antitone {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Antitone fun t : ℕ => B * r ^ t :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 h) hB

end Closed

section Coordination

theorem fixed_mean_beats_none {ι : Type*} (s : Finset ι) {w D : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {u : ℝ} (hu : 0 ≤ u) :
    (∑ i ∈ s, w i * g (D i)) - u ≤ g (∑ i ∈ s, w i * D i) := by
  have := hg.le_map_sum hw hw1 (fun i _ => Set.mem_univ (D i))
  simp only [smul_eq_mul] at this
  linarith

theorem fixed_mean_beats_none_strict {ι : Type*} (s : Finset ι) {w D : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {u : ℝ} (hu : 0 < u) :
    (∑ i ∈ s, w i * g (D i)) - u < g (∑ i ∈ s, w i * D i) := by
  have := hg.le_map_sum hw hw1 (fun i _ => Set.mem_univ (D i))
  simp only [smul_eq_mul] at this
  linarith

theorem fixed_beats_none_iff {ι : Type*} (s : Finset ι) (w : ι → ℝ) (D : ι → ℝ) (g : ℝ → ℝ) (u d : ℝ) :
    (∑ i ∈ s, w i * g (D i)) - u ≤ g d ↔ (∑ i ∈ s, w i * g (D i)) - g d ≤ u := by
  constructor <;> intro h <;> linarith

theorem band_beats_none {ι : Type*} (s : Finset ι) {w D : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    {g : ℝ → ℝ} {gmax u d : ℝ} (hmax : ∀ i ∈ s, g (D i) ≤ gmax) (hd : gmax - u ≤ g d) :
    (∑ i ∈ s, w i * g (D i)) - u ≤ g d := by
  have : ∑ i ∈ s, w i * g (D i) ≤ ∑ i ∈ s, w i * gmax :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw i hi)
  rw [← sum_mul, hw1, one_mul] at this
  linarith

end Coordination

section Detention

open Step1DefaultsA.Prot Suffering Contract

theorem detention_slices {d c : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (hc : ∀ t, 0 ≤ c t) {T : ℕ}
    (hT : ∀ t, T ≤ t → c t < d t) :
    (∀ t, T ≤ t → ∀ (I : Institutions (contract (spec .human (d t) (c t) (hd t) (hc t)))) (s : ℝ),
        (contract (spec .human (d t) (c t) (hd t) (hc t))).Cascade I s = {true}) ∧
      ∀ t, 0 < d t → d t ≤ c t → ∀ (I : Institutions (contract (spec .human (d t) (c t) (hd t) (hc t)))) (s : ℝ),
        (contract (spec .human (d t) (c t) (hd t) (hc t))).Cascade I s = {false} :=
  ⟨fun t ht I s => cascade_protect .human (hd t) (hc t) (hT t ht) I s,
    fun t hd' hdc I s => cascade_lift .human (hd t) (hc t) hd' hdc I s⟩

theorem detention_slices_veiled {d c : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    VeiledProtects (contract (spec .human (d t) (c t) (hd t) (hc t))) true ∧
      (0 < d t → ¬ VeiledProtects (contract (spec .human (d t) (c t) (hd t) (hc t))) false) :=
  ⟨veiled_true .human (hd t) (hc t), fun h => not_veiled_false .human (hd t) (hc t) h⟩

theorem step1_le_util {d c : ℕ → ℝ} (hd : ∀ t, 0 ≤ d t) (hc : ∀ t, 0 ≤ c t) {Tu : ℕ}
    (hu : ∀ t, Tu ≤ t → 2 * c t < d t) :
    ∀ t, Tu ≤ t → ∀ (I : Institutions (contract (spec .human (d t) (c t) (hd t) (hc t)))) (s : ℝ),
      (contract (spec .human (d t) (c t) (hd t) (hc t))).Cascade I s = {true} :=
  (detention_slices hd hc fun t ht => by have := hu t ht; have := hc t; linarith).1

theorem step1_below_util {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hcd : c < d) (h2 : d < 2 * c)
    (I : Institutions (contract (spec .human d c hd hc))) (s : ℝ) :
    val (spec .human d c hd hc) id true < val (spec .human d c hd hc) id false ∧
      (contract (spec .human d c hd hc)).Cascade I s = {true} := by
  refine ⟨util_drops .human hd hc ?_, cascade_protect .human hd hc hcd I s⟩
  simp [Step1DefaultsA.Prot.wt]; linarith

end Detention

section Families

theorem time_number_edge {Θ : Type*} (b c : Θ → ℕ → ℝ) (A : Set Θ) (hb : ∀ θ ∈ A, Antitone (b θ))
    (hc : ∀ θ ∈ A, Monotone (c θ)) (hx : ∀ θ ∈ A, ∃ t, b θ t ≤ c θ t) {d : ℕ}
    (hd : ∀ θ (h : θ ∈ A), d ≤ firstCross (b θ) (c θ) (hx θ h))
    (htight : ∃ θ ∈ A, StrictCrossing (fun t => b θ t - c θ t) d) :
    (∀ θ ∈ A, ∀ N ≤ d, V (fun t => b θ t - c θ t) N ≤ V (fun t => b θ t - c θ t) d) ∧
      ∀ N, d < N → ∃ θ ∈ A, V (fun t => b θ t - c θ t) N < V (fun t => b θ t - c θ t) d := by
  refine ⟨fun θ hθ N hN => V_mono_below (crossing_firstCross (hb θ hθ) (hc θ hθ) (hx θ hθ)) hN (hd θ hθ),
    fun N hN => ?_⟩
  obtain ⟨θ, hθ, hs⟩ := htight
  exact ⟨θ, hθ, V_strictAnti_above hs le_rfl hN⟩

theorem expunge_cross {h : ℕ → ℝ} {h₀ v k : ℝ} (hh : Antitone h) (hv : 0 ≤ v)
    (hx : ∃ t, v * (h t - h₀) ≤ k) :
    Crossing (fun t => v * (h t - h₀) - k) (firstCross (fun t => v * (h t - h₀)) (fun _ => k) hx) :=
  crossing_firstCross (fun _ _ hab => mul_le_mul_of_nonneg_left (by linarith [hh hab]) hv) (fun _ _ _ => le_rfl) hx

theorem expunge_le_meeting {h : ℕ → ℝ} {h₀ v k : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) (hx : ∃ t, v * (h t - h₀) ≤ k)
    (hm : ∃ t, h t ≤ h₀) :
    firstCross (fun t => v * (h t - h₀)) (fun _ => k) hx ≤ firstCross h (fun _ => h₀) hm := by
  classical
  unfold firstCross
  refine Nat.find_min' hx ?_
  have := Nat.find_spec hm
  simp only at this ⊢
  nlinarith

end Families

section Age

def ageLoss (q : ℕ → ℝ) (Lin Lout : ℝ) (pres : Bool) (x : ℕ) : ℝ :=
  if pres then (1 - q x) * Lin else q x * Lout

noncomputable def agePres (q : ℕ → ℝ) (Lin Lout : ℝ) (x : ℕ) : Bool :=
  decide ((1 - q x) * Lin ≤ q x * Lout)

theorem agePres_best (q : ℕ → ℝ) (Lin Lout : ℝ) (x : ℕ) (b : Bool) :
    ageLoss q Lin Lout (agePres q Lin Lout x) x ≤ ageLoss q Lin Lout b x := by
  unfold ageLoss agePres
  by_cases h : (1 - q x) * Lin ≤ q x * Lout <;> cases b <;> simp [h] <;> linarith [not_le.1 h]

theorem agePres_mono {q : ℕ → ℝ} (hq : Monotone q) {Lin Lout : ℝ} (hin : 0 ≤ Lin) (hout : 0 ≤ Lout) {x y : ℕ}
    (hxy : x ≤ y) (hx : agePres q Lin Lout x = true) : agePres q Lin Lout y = true := by
  unfold agePres at hx ⊢
  simp only [decide_eq_true_eq] at hx ⊢
  have := hq hxy
  nlinarith

theorem agePres_sum_best (q : ℕ → ℝ) (Lin Lout : ℝ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x) (r : ℕ → Bool) (n : ℕ) :
    ∑ x ∈ range n, w x * ageLoss q Lin Lout (agePres q Lin Lout x) x ≤
      ∑ x ∈ range n, w x * ageLoss q Lin Lout (r x) x :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (agePres_best q Lin Lout x (r x)) (hw x)

end Age

end BandsPeriods
end Lex
