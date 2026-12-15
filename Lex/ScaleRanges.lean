import Lex.Basic
import Lex.ChooserFacts

open Finset

set_option linter.unusedSectionVars false

namespace Lex.ScaleRanges

section Ext

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def LotOn (S : Finset ι) (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ i, i ∉ S → p i = 0) ∧ ∑ i, p i = 1

def eu (U : ι → ℝ) (p : ι → ℝ) : ℝ := ∑ i, p i * U i

def SamePrefOn (S : Finset ι) (U V : ι → ℝ) : Prop :=
  ∀ p q, LotOn S p → LotOn S q → (eu U p ≤ eu U q ↔ eu V p ≤ eu V q)

def delta (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

def mix (t : ℝ) (i j : ι) : ι → ℝ := fun k => t * delta i k + (1 - t) * delta j k

theorem sum_delta (i : ι) : ∑ j, delta i j = 1 := by
  simp [delta]

theorem lotOn_delta {S : Finset ι} {i : ι} (hi : i ∈ S) : LotOn S (delta i) := by
  refine ⟨fun j => ?_, fun j hj => ?_, sum_delta i⟩
  · unfold delta; split_ifs <;> norm_num
  · unfold delta
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]

theorem eu_delta (U : ι → ℝ) (i : ι) : eu U (delta i) = U i := by
  simp [eu, delta]

theorem lotOn_mix {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    LotOn S (mix t i j) := by
  obtain ⟨a1, a2, _⟩ := lotOn_delta (S := S) hi
  obtain ⟨b1, b2, _⟩ := lotOn_delta (S := S) hj
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · unfold mix
    have := a1 k; have := b1 k
    have : 0 ≤ 1 - t := by linarith
    positivity
  · unfold mix; rw [a2 k hk, b2 k hk]; ring
  · unfold mix
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_delta, sum_delta]; ring

theorem eu_mix (U : ι → ℝ) (t : ℝ) (i j : ι) : eu U (mix t i j) = t * U i + (1 - t) * U j := by
  have h : ∀ k, mix t i j k * U k = t * (delta i k * U k) + (1 - t) * (delta j k * U k) := by
    intro k; unfold mix; ring
  unfold eu
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := eu_delta U i; have h2 := eu_delta U j
  unfold eu at h1 h2
  rw [h1, h2]

theorem eu_affine (U : ι → ℝ) (a c : ℝ) {S : Finset ι} {p : ι → ℝ} (hp : LotOn S p) :
    eu (fun i => a * U i + c) p = a * eu U p + c := by
  unfold eu
  have h : ∀ i, p i * (a * U i + c) = a * (p i * U i) + c * p i := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2.2,
    mul_one]

theorem samePrefOn_affine (S : Finset ι) (U : ι → ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    SamePrefOn S U (fun i => a * U i + c) := by
  intro p q hp hq
  rw [eu_affine U a c hp, eu_affine U a c hq]
  constructor
  · intro h; nlinarith
  · intro h
    by_contra hn
    push_neg at hn
    have := mul_lt_mul_of_pos_left hn ha
    linarith

theorem samePrefOn_eq {S : Finset ι} {U V : ι → ℝ} (h : SamePrefOn S U V) {p q : ι → ℝ} (hp : LotOn S p)
    (hq : LotOn S q) (e : eu U p = eu U q) : eu V p = eu V q :=
  le_antisymm ((h p q hp hq).1 e.le) ((h q p hq hp).1 e.ge)

theorem samePrefOn_affine_unique {S : Finset ι} {U V : ι → ℝ} (h : SamePrefOn S U V) :
    ∃ a c : ℝ, 0 < a ∧ ∀ i ∈ S, V i = a * U i + c := by
  by_cases hS : S.Nonempty
  swap
  · refine ⟨1, 0, one_pos, fun i hi => absurd ⟨i, hi⟩ hS⟩
  by_cases hc : ∃ i ∈ S, ∃ j ∈ S, U i < U j
  · obtain ⟨lo, hlo, hlo'⟩ := S.exists_min_image U hS
    obtain ⟨hi, hhi, hhi'⟩ := S.exists_max_image U hS
    obtain ⟨i, hiS, j, hjS, hij⟩ := hc
    have hlt : U lo < U hi := lt_of_le_of_lt (hlo' i hiS) (lt_of_lt_of_le hij (hhi' j hjS))
    have hd : 0 < U hi - U lo := by linarith
    have hV : V lo < V hi := by
      by_contra hn
      push_neg at hn
      have := (h (delta hi) (delta lo) (lotOn_delta hhi) (lotOn_delta hlo)).2
        (by rw [eu_delta, eu_delta]; exact hn)
      rw [eu_delta, eu_delta] at this
      linarith
    refine ⟨(V hi - V lo) / (U hi - U lo), V lo - (V hi - V lo) / (U hi - U lo) * U lo,
      div_pos (by linarith) hd, fun k hk => ?_⟩
    set t := (U k - U lo) / (U hi - U lo) with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith [hlo' k hk]) hd.le
    have t1 : t ≤ 1 := (div_le_one hd).2 (by linarith [hhi' k hk])
    have hm := lotOn_mix (S := S) hhi hlo t0 t1
    have eU : eu U (mix t hi lo) = eu U (delta k) := by
      rw [eu_mix, eu_delta, ht]; field_simp; ring
    have eV := samePrefOn_eq h hm (lotOn_delta hk) eU
    rw [eu_mix, eu_delta, ht] at eV
    rw [← eV]; field_simp; ring
  · push_neg at hc
    obtain ⟨i0, hi0⟩ := hS
    refine ⟨1, V i0 - U i0, one_pos, fun k hk => ?_⟩
    have eU : eu U (delta k) = eu U (delta i0) := by
      rw [eu_delta, eu_delta]; exact le_antisymm (hc i0 hi0 k hk) (hc k hk i0 hi0)
    have := samePrefOn_eq h (lotOn_delta hk) (lotOn_delta hi0) eU
    rw [eu_delta, eu_delta] at this
    rw [eu_delta, eu_delta] at eU
    rw [this, eU]; ring

theorem samePref_iff_affine {U V : ι → ℝ} :
    SamePrefOn Finset.univ U V ↔ ∃ a c : ℝ, 0 < a ∧ ∀ i, V i = a * U i + c := by
  constructor
  · intro h
    obtain ⟨a, c, ha, hv⟩ := samePrefOn_affine_unique h
    exact ⟨a, c, ha, fun i => hv i (Finset.mem_univ i)⟩
  · rintro ⟨a, c, ha, hv⟩
    have : V = fun i => a * U i + c := funext hv
    rw [this]; exact samePrefOn_affine _ U ha c

theorem samePrefOn_symm {S : Finset ι} {U V : ι → ℝ} (h : SamePrefOn S U V) : SamePrefOn S V U :=
  fun p q hp hq => (h p q hp hq).symm

theorem samePrefOn_trans {S : Finset ι} {U V X : ι → ℝ} (h : SamePrefOn S U V) (h' : SamePrefOn S V X) :
    SamePrefOn S U X := fun p q hp hq => (h p q hp hq).trans (h' p q hp hq)

variable {β : Type*} [DecidableEq β]

def posOf (who : ι → β) (b : β) : Finset ι := Finset.univ.filter fun i => who i = b

def Accepts (who : ι → β) (u U : ι → ℝ) : Prop := ∀ b, SamePrefOn (posOf who b) u U

theorem acceptance_cnc (who : ι → β) {u U V : ι → ℝ} (hU : Accepts who u U) (hV : Accepts who u V) :
    ∃ a c : β → ℝ, (∀ b, 0 < a b) ∧ ∀ i, V i = a (who i) * U i + c (who i) := by
  have h : ∀ b, ∃ a c : ℝ, 0 < a ∧ ∀ i ∈ posOf who b, V i = a * U i + c := fun b =>
    samePrefOn_affine_unique (samePrefOn_trans (samePrefOn_symm (hU b)) (hV b))
  choose a c ha hv using h
  exact ⟨a, c, ha, fun i => hv (who i) i (by simp [posOf])⟩

theorem accepts_cnc (who : ι → β) {u U : ι → ℝ} (hU : Accepts who u U) (a c : β → ℝ) (ha : ∀ b, 0 < a b) :
    Accepts who u (fun i => a (who i) * U i + c (who i)) := by
  intro b p q hp hq
  have e : ∀ r, LotOn (posOf who b) r →
      eu (fun i => a (who i) * U i + c (who i)) r = eu (fun i => a b * U i + c b) r := by
    intro r hr
    unfold eu
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : who i = b
    · show r i * (a (who i) * U i + c (who i)) = r i * (a b * U i + c b)
      rw [hi]
    · have : r i = 0 := hr.2.1 i (by simp [posOf, hi])
      rw [this]; ring
  rw [e p hp, e q hq]
  exact (hU b p q hp hq).trans (samePrefOn_affine _ U (ha b) (c b) p q hp hq)

end Ext

section Veil

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

noncomputable def val (w : κ → ℝ) (U : ι → ℝ) (φ : ℝ → ℝ) (x : κ → ι) : ℝ := ∑ k, w k * φ (U (x k))

def AllPrefer (w : κ → ℝ) (U : ι → ℝ) (x y : κ → ι) : Prop :=
  ∀ φ, Chooser φ → val w U φ y ≤ val w U φ x

def Sup (w : κ → ℝ) (U : ι → ℝ) (x y : κ → ι) : Prop :=
  AllPrefer w U x y ∧ ∃ φ, Chooser φ ∧ val w U φ y < val w U φ x

theorem chooser_affine {φ : ℝ → ℝ} (hφ : Chooser φ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Chooser fun y => φ (a * y + c) :=
  Chooser.comp_affine hφ ha.le c

theorem chooser_comp {φ k : ℝ → ℝ} (hφ : Chooser φ) (hk : Chooser k) : Chooser (φ ∘ k) :=
  Chooser.comp hφ hk

theorem val_affine (w : κ → ℝ) (U : ι → ℝ) (φ : ℝ → ℝ) (x : κ → ι) (a c : ℝ) :
    val w (fun i => a * U i + c) φ x = val w U (fun y => φ (a * y + c)) x := rfl

theorem allPrefer_affine (w : κ → ℝ) (U : ι → ℝ) (x y : κ → ι) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    AllPrefer w U x y ↔ AllPrefer w (fun i => a * U i + c) x y := by
  constructor
  · intro h φ hφ
    rw [val_affine, val_affine]
    exact h _ (chooser_affine hφ ha c)
  · intro h φ hφ
    have hinv := chooser_affine hφ (inv_pos.2 ha) (-(c / a))
    have := h _ hinv
    rw [val_affine, val_affine] at this
    have e : ∀ v, (fun y => φ (a⁻¹ * y + -(c / a))) (a * v + c) = φ v := by
      intro v; simp only; congr 1; field_simp; ring
    unfold val at this ⊢
    simpa only [e] using this

theorem allPrefer_samePref (w : κ → ℝ) {U V : ι → ℝ} (h : SamePrefOn Finset.univ U V) (x y : κ → ι) :
    AllPrefer w U x y ↔ AllPrefer w V x y := by
  obtain ⟨a, c, ha, hv⟩ := samePref_iff_affine.1 h
  have : V = fun i => a * U i + c := funext hv
  rw [this]; exact allPrefer_affine w U x y ha c

theorem sup_samePref (w : κ → ℝ) {U V : ι → ℝ} (h : SamePrefOn Finset.univ U V) (x y : κ → ι) :
    Sup w U x y → Sup w V x y := by
  rintro ⟨hw, φ, hφ, hs⟩
  refine ⟨(allPrefer_samePref w h x y).1 hw, ?_⟩
  obtain ⟨a, c, ha, hv⟩ := samePref_iff_affine.1 (samePrefOn_symm h)
  have hU : U = fun i => a * V i + c := funext hv
  refine ⟨fun y => φ (a * y + c), chooser_affine hφ ha c, ?_⟩
  rw [← val_affine, ← val_affine, ← hU]; exact hs

def HoldsOn (E : Set (ι → ℝ)) (w : κ → ℝ) (x y : κ → ι) : Prop := ∀ U ∈ E, AllPrefer w U x y

theorem holdsOn_anti {E F : Set (ι → ℝ)} (hEF : E ⊆ F) (w : κ → ℝ) (x y : κ → ι) :
    HoldsOn F w x y → HoldsOn E w x y := fun h U hU => h U (hEF hU)

def cfcClosure (E : Set (ι → ℝ)) : Set (ι → ℝ) := {V | ∃ U ∈ E, SamePrefOn Finset.univ U V}

theorem holdsOn_cfc_closure (E : Set (ι → ℝ)) (w : κ → ℝ) (x y : κ → ι) :
    HoldsOn (cfcClosure E) w x y ↔ HoldsOn E w x y := by
  constructor
  · intro h U hU
    exact h U ⟨U, hU, fun p q _ _ => Iff.rfl⟩
  · rintro h V ⟨U, hU, hUV⟩
    exact (allPrefer_samePref w hUV x y).1 (h U hU)

def concaveClosure (E : Set (ι → ℝ)) : Set (ι → ℝ) := {V | ∃ U ∈ E, ∃ k, Chooser k ∧ V = k ∘ U}

theorem allPrefer_comp (w : κ → ℝ) (U : ι → ℝ) (x y : κ → ι) {k : ℝ → ℝ} (hk : Chooser k)
    (h : AllPrefer w U x y) : AllPrefer w (k ∘ U) x y := fun φ hφ => h (φ ∘ k) (chooser_comp hφ hk)

theorem holdsOn_concave_closure (E : Set (ι → ℝ)) (w : κ → ℝ) (x y : κ → ι) :
    HoldsOn (concaveClosure E) w x y ↔ HoldsOn E w x y := by
  constructor
  · intro h U hU
    have := h U ⟨U, hU, id, chooser_id, rfl⟩
    simpa using this
  · rintro h V ⟨U, hU, k, hk, rfl⟩
    exact allPrefer_comp w U x y hk (h U hU)

theorem band_iff_least_concave (w : κ → ℝ) (m : ι → ℝ) (x y : κ → ι) {Θ : Type*} (ψ : Θ → ℝ → ℝ) (θ₀ : Θ)
    (hband : ∀ θ, ∃ k, Chooser k ∧ ψ θ = k ∘ ψ θ₀) :
    (∀ θ, AllPrefer w (ψ θ ∘ m) x y) ↔ AllPrefer w (ψ θ₀ ∘ m) x y := by
  constructor
  · intro h; exact h θ₀
  · intro h θ
    obtain ⟨k, hk, e⟩ := hband θ
    rw [e, Function.comp_assoc]
    exact allPrefer_comp w _ x y hk h

theorem val_id_segment (w : κ → ℝ) (U₀ U₁ : ι → ℝ) (x : κ → ι) (t : ℝ) :
    val w (fun i => (1 - t) * U₀ i + t * U₁ i) id x = (1 - t) * val w U₀ id x + t * val w U₁ id x := by
  unfold val
  simp only [id]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem util_segment_iff (w : κ → ℝ) (U₀ U₁ : ι → ℝ) (x y : κ → ι) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      val w (fun i => (1 - t) * U₀ i + t * U₁ i) id y ≤ val w (fun i => (1 - t) * U₀ i + t * U₁ i) id x) ↔
    (val w U₀ id y ≤ val w U₀ id x ∧ val w U₁ id y ≤ val w U₁ id x) := by
  constructor
  · intro h
    have h0 := h 0 ⟨le_refl _, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_refl _⟩
    simp only [val_id_segment] at h0 h1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ t ⟨t0, t1⟩
    rw [val_id_segment, val_id_segment]
    have a : 0 ≤ 1 - t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h0 a, mul_le_mul_of_nonneg_left h1 t0]

end Veil

theorem box_iff {n : Type*} [Fintype n] (c lo hi : n → ℝ) (hlh : ∀ i, lo i ≤ hi i) :
    (∀ α : n → ℝ, (∀ i, lo i ≤ α i ∧ α i ≤ hi i) → 0 ≤ ∑ i, c i * α i) ↔
      0 ≤ ∑ i, min (lo i * c i) (hi i * c i) := by
  constructor
  · intro h
    classical
    let α : n → ℝ := fun i => if lo i * c i ≤ hi i * c i then lo i else hi i
    have hα := h α fun i => by
      simp only [α]; split_ifs
      · exact ⟨le_refl _, hlh i⟩
      · exact ⟨hlh i, le_refl _⟩
    refine hα.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp only [α]; split_ifs with hi
    · rw [min_eq_left hi]; ring
    · rw [min_eq_right (le_of_lt (not_le.mp hi))]; ring
  · intro h α hα
    refine h.trans (Finset.sum_le_sum fun i _ => ?_)
    obtain ⟨a1, a2⟩ := hα i
    rcases le_total 0 (c i) with hc | hc
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)

def val3 (φ : ℝ → ℝ) (v : Fin 3 → ℝ) : ℝ := ∑ b, φ (v b)

def xs (t : ℝ) : Fin 3 → ℝ := ![5 - 8 * t, 8 - 4 * t, 0]

def ys (t : ℝ) : Fin 3 → ℝ := ![8 - 8 * t, 0 - 4 * t, 4]

theorem segment_is_cuc (t : ℝ) (b : Fin 3) :
    xs t b = xs 0 b + t * ![-8, -4, 0] b ∧ ys t b = ys 0 b + t * ![-8, -4, 0] b := by
  fin_cases b <;> constructor <;> norm_num [xs, ys] <;> ring

theorem end0_allPrefer {φ : ℝ → ℝ} (hφ : Chooser φ) : val3 φ (ys 0) ≤ val3 φ (xs 0) := by
  simp only [val3, xs, ys, Fin.sum_univ_three]
  norm_num
  have := hφ.1 (show (4 : ℝ) ≤ 5 by norm_num)
  linarith

theorem end1_allPrefer {φ : ℝ → ℝ} (hφ : Chooser φ) : val3 φ (ys 1) ≤ val3 φ (xs 1) := by
  simp only [val3, xs, ys, Fin.sum_univ_three]
  norm_num
  have := hφ.1 (show (-4 : ℝ) ≤ -3 by norm_num)
  linarith

theorem ends_util_strict : val3 id (ys 0) < val3 id (xs 0) ∧ val3 id (ys 1) < val3 id (xs 1) := by
  simp only [val3, xs, ys, Fin.sum_univ_three, id]
  norm_num

theorem mid_cautious : val3 (fun v => min v 4) (xs (1 / 2)) < val3 (fun v => min v 4) (ys (1 / 2)) := by
  simp only [val3, xs, ys, Fin.sum_univ_three]
  norm_num

theorem family_not_ends :
    (∀ φ, Chooser φ → val3 φ (ys 0) ≤ val3 φ (xs 0)) ∧ (∀ φ, Chooser φ → val3 φ (ys 1) ≤ val3 φ (xs 1)) ∧
      val3 id (ys 0) < val3 id (xs 0) ∧ val3 id (ys 1) < val3 id (xs 1) ∧
      ∃ φ, Chooser φ ∧ val3 φ (xs (1 / 2)) < val3 φ (ys (1 / 2)) :=
  ⟨fun _ h => end0_allPrefer h, fun _ h => end1_allPrefer h, ends_util_strict.1, ends_util_strict.2,
    fun v => min v 4, chooser_min 4, mid_cautious⟩

noncomputable def ru {ι β : Type*} (who : ι → β) (u : ι → ℝ) (lo hi : β → ℝ) : ι → ℝ :=
  fun i => (u i - lo (who i)) / (hi (who i) - lo (who i))

theorem ru_invariant {ι β : Type*} (who : ι → β) (u : ι → ℝ) (lo hi : β → ℝ) (hlh : ∀ b, lo b < hi b)
    (a c : β → ℝ) (ha : ∀ b, 0 < a b) :
    ru who (fun i => a (who i) * u i + c (who i)) (fun b => a b * lo b + c b) (fun b => a b * hi b + c b) =
      ru who u lo hi := by
  funext i
  unfold ru
  have h1 : hi (who i) - lo (who i) ≠ 0 := by linarith [hlh (who i)]
  have h2 : a (who i) ≠ 0 := (ha (who i)).ne'
  have e : a (who i) * hi (who i) + c (who i) - (a (who i) * lo (who i) + c (who i)) =
      a (who i) * (hi (who i) - lo (who i)) := by ring
  rw [e]
  field_simp
  ring

theorem ru_affine {ι β : Type*} (who : ι → β) (u : ι → ℝ) (lo hi : β → ℝ) (hlh : ∀ b, lo b < hi b) :
    ∃ a c : β → ℝ, (∀ b, 0 < a b) ∧ ∀ i, ru who u lo hi i = a (who i) * u i + c (who i) := by
  refine ⟨fun b => 1 / (hi b - lo b), fun b => -lo b / (hi b - lo b),
    fun b => one_div_pos.2 (by linarith [hlh b]), fun i => ?_⟩
  unfold ru
  have h1 : hi (who i) - lo (who i) ≠ 0 := by linarith [hlh (who i)]
  field_simp
  ring

end Lex.ScaleRanges
