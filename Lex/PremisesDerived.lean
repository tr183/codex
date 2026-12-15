import Lex.ResidueCivil
import Lex.PaternalismInfo
import Lex.EvidenceBreakpoint
import Lex.General.Shared

open Finset

namespace Lex.PremisesDerived

alias sure_ge_lottery := General.Shared.sure_ge_lottery

theorem sure_groupwise {ι G : Type*} [Fintype ι] [Fintype G] [DecidableEq G] {w x : ι → ℝ} {grp : ι → G}
    {c : G → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ) (hw : ∀ i, 0 ≤ w i)
    (hmean : ∀ g, ∑ i ∈ univ.filter (fun i => grp i = g), w i * x i ≤
      (∑ i ∈ univ.filter (fun i => grp i = g), w i) * c g) :
    ∑ i, w i * φ (x i) ≤ ∑ i, w i * φ (c (grp i)) := by
  rw [← Finset.sum_fiberwise univ grp (fun i => w i * φ (x i)),
    ← Finset.sum_fiberwise univ grp (fun i => w i * φ (c (grp i)))]
  refine Finset.sum_le_sum fun g _ => ?_
  have hR : ∑ i ∈ univ.filter (fun i => grp i = g), w i * φ (c (grp i)) =
      (∑ i ∈ univ.filter (fun i => grp i = g), w i) * φ (c g) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  rw [hR]
  have hW0 : 0 ≤ ∑ i ∈ univ.filter (fun i => grp i = g), w i := Finset.sum_nonneg fun i _ => hw i
  rcases hW0.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ univ.filter (fun i => grp i = g), w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 h0.symm
    rw [← h0, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul])
  · set W := ∑ i ∈ univ.filter (fun i => grp i = g), w i with hWdef
    have hWne : W ≠ 0 := hpos.ne'
    have hw' : ∀ i ∈ univ.filter (fun i => grp i = g), 0 ≤ w i / W := fun i _ => div_nonneg (hw i) hpos.le
    have h1 : ∑ i ∈ univ.filter (fun i => grp i = g), w i / W = 1 := by
      rw [← Finset.sum_div]; exact div_self hWne
    have hc : ∑ i ∈ univ.filter (fun i => grp i = g), w i / W * x i ≤ c g := by
      have e : ∑ i ∈ univ.filter (fun i => grp i = g), w i / W * x i =
          (∑ i ∈ univ.filter (fun i => grp i = g), w i * x i) / W := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, div_le_iff₀ hpos]
      calc ∑ i ∈ univ.filter (fun i => grp i = g), w i * x i ≤ W * c g := hmean g
        _ = c g * W := mul_comm _ _
    have hj := sure_ge_lottery hφ hw' h1 hc
    have e2 : ∑ i ∈ univ.filter (fun i => grp i = g), w i * φ (x i) =
        W * ∑ i ∈ univ.filter (fun i => grp i = g), w i / W * φ (x i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left hj hpos.le

section IN

open ResidueCivil

theorem excess_symm (a L π : ℝ) :
    social a L (a - π * L) (a - π * L) - social a L (a - L) (a - L) = L ^ 2 * (1 - π) ^ 2 := by
  rw [social_excess]; ring

theorem min_le_social (a L f₁ f₂ : ℝ) : social a L (a - L) (a - L) ≤ social a L f₁ f₂ := by
  have := social_excess a L f₁ f₂
  nlinarith [sq_nonneg (f₁ - (a - L)), sq_nonneg (f₂ - (a - L))]

theorem joint_weak {ι : Type*} {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {base SCA SCJ m : ℝ}
    (hmean : ∑ i ∈ t, w i * x i ≤ base - SCA / 2) (hload : m ≤ (SCA - SCJ) / 2) :
    ∑ i ∈ t, w i * φ (x i) ≤ φ (base - SCJ / 2 - m) :=
  sure_ge_lottery hφ hw h1 (by linarith)

theorem joint_beats_every_rule {ι : Type*} {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {a L base m f₁ f₂ : ℝ}
    (hmean : ∑ i ∈ t, w i * x i ≤ base - social a L f₁ f₂ / 2)
    (hload : m ≤ (social a L f₁ f₂ - social a L (a - L) (a - L)) / 2) :
    ∑ i ∈ t, w i * φ (x i) ≤ φ (base - social a L (a - L) (a - L) / 2 - m) :=
  joint_weak hφ hw h1 hmean hload

theorem joint_beats_every_rule_free {ι : Type*} {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {a L base f₁ f₂ : ℝ}
    (hmean : ∑ i ∈ t, w i * x i ≤ base - social a L f₁ f₂ / 2) :
    ∑ i ∈ t, w i * φ (x i) ≤ φ (base - social a L (a - L) (a - L) / 2 - 0) :=
  joint_beats_every_rule hφ hw h1 hmean (by linarith [min_le_social a L f₁ f₂])

theorem joint_vs_judgmentProof {ι : Type*} {t : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1) {a L base m πu πJ : ℝ}
    (hmean : ∑ i ∈ t, w i * x i ≤ base - social a L (a - πu * L) (a - πu * L) / 2)
    (hload : m ≤ L ^ 2 * ((1 - πu) ^ 2 - (1 - πJ) ^ 2) / 2) :
    ∑ i ∈ t, w i * φ (x i) ≤ φ (base - social a L (a - πJ * L) (a - πJ * L) / 2 - m) := by
  refine joint_weak hφ hw h1 hmean ?_
  have e1 := excess_symm a L πu
  have e2 := excess_symm a L πJ
  have : (1 - πu) ^ 2 * L ^ 2 - (1 - πJ) ^ 2 * L ^ 2 = L ^ 2 * ((1 - πu) ^ 2 - (1 - πJ) ^ 2) := by ring
  nlinarith

theorem load_split :
    (-1 - 1 / 4 : ℝ) < 1 / 2 * 0 + 1 / 2 * (-2) ∧
      1 / 2 * min (0 : ℝ) (-1) + 1 / 2 * min (-2 : ℝ) (-1) < min (-1 - 1 / 4 : ℝ) (-1) := by
  norm_num [min_def]

theorem pool_pd {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a b u n : ℝ} (hu : 0 ≤ u) (hn : 1 ≤ n)
    (hab : a + n * u ≤ b) : φ a + n * φ b ≤ φ (a + n * u) + n * φ (b - u) := by
  have hn0 : 0 < n := by linarith
  have hnu : 0 ≤ n * u := mul_nonneg hn0.le hu
  have hbu : a ≤ b - u := by nlinarith
  rcases eq_or_lt_of_le (show a ≤ b by linarith) with h | h
  · have hu0 : u = 0 := by nlinarith
    subst hu0; simp
  · have c1 := Contract.chord hφ (u := a) (t := a + n * u) (v := b) (by linarith) hab
    have c2 := Contract.chord hφ (u := a) (t := b - u) (v := b) hbu (by linarith)
    have c2' := mul_le_mul_of_nonneg_left c2 hn0.le
    have key : (b - a) * (φ a + n * φ b) ≤ (b - a) * (φ (a + n * u) + n * φ (b - u)) := by nlinarith
    exact le_of_mul_le_mul_left key (by linarith)

theorem pool_cautious_ok {a b u n : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) (hn : 0 ≤ n) (hbu : a ≤ b - u) :
    min a a + n * min b a ≤ min (a + n * u) a + n * min (b - u) a := by
  rw [min_self, min_eq_right hab, min_eq_right (by nlinarith : a ≤ a + n * u), min_eq_right hbu]

theorem pool_objection {a b u n : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) (hgap : b < a + n * u) :
    min (a + n * u) b + n * min (b - u) b < min a b + n * min b b := by
  rw [min_eq_right hgap.le, min_eq_left (by linarith : b - u ≤ b), min_eq_left hab, min_self]
  nlinarith

end IN

section PI

open PaternalismInfo

variable {S X Y A : Type*} [Fintype S] [Fintype X] [Fintype Y] [Fintype A]

theorem duty_dominates {q : S → X × Y → ℝ} {u : A → S → ℝ} {r : X × Y → A} (r₁ : X → A) (d : Y → A) {c : ℝ}
    (hc : c ≤ val q u r - val q u (fun p => d p.2)) :
    val q u (fun p => d p.2) ≤ max (val q u (fun p => r₁ p.1)) (val q u r - c) :=
  le_max_of_le_right (inform_then_choose d hc)

theorem duty_residue_iff {q : S → X × Y → ℝ} {u : A → S → ℝ} {r : X × Y → A} (r₁ : X → A) (d : Y → A) {c : ℝ} :
    max (val q u (fun p => r₁ p.1)) (val q u r - c) < val q u (fun p => d p.2) ↔
      val q u (fun p => r₁ p.1) < val q u (fun p => d p.2) ∧ val q u r - val q u (fun p => d p.2) < c := by
  rw [max_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

def AdviceOptimal (q : S → X × Y → ℝ) (u : A → S → ℝ) (d : Y → A) (ρ : X × A → A) : Prop :=
  ∀ ρ' : X × A → A, val q u (fun p => ρ' (p.1, d p.2)) ≤ val q u (fun p => ρ (p.1, d p.2))

theorem advice_ge_official {q : S → X × Y → ℝ} {u : A → S → ℝ} {d : Y → A} {ρ : X × A → A}
    (h : AdviceOptimal q u d ρ) : val q u (fun p => d p.2) ≤ val q u (fun p => ρ (p.1, d p.2)) :=
  h Prod.snd

theorem exists_adviceOptimal [DecidableEq X] [DecidableEq A] [Nonempty A] (q : S → X × Y → ℝ) (u : A → S → ℝ)
    (d : Y → A) : ∃ ρ, AdviceOptimal q u d ρ := by
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_max_image (Finset.univ : Finset (X × A → A))
    (fun ρ => val q u (fun p => ρ (p.1, d p.2))) Finset.univ_nonempty
  exact ⟨ρ, fun ρ' => hρ ρ' (Finset.mem_univ _)⟩

theorem advise_then_choose {q : S → X × Y → ℝ} {u : A → S → ℝ} {d : Y → A} {ρ : X × A → A}
    (h : AdviceOptimal q u d ρ) {c : ℝ} (hc : c ≤ val q u (fun p => ρ (p.1, d p.2)) - val q u (fun p => d p.2)) :
    val q u (fun p => d p.2) ≤ val q u (fun p => ρ (p.1, d p.2)) - c := by
  have := advice_ge_official h
  linarith

theorem advise_free {q : S → X × Y → ℝ} {u : A → S → ℝ} {d : Y → A} {ρ : X × A → A}
    (h : AdviceOptimal q u d ρ) : val q u (fun p => d p.2) ≤ val q u (fun p => ρ (p.1, d p.2)) - 0 := by
  rw [sub_zero]; exact advice_ge_official h

end PI

section CR

variable {ι : Type*} [Fintype ι]

open Classical in

noncomputable def compliers (resp fixed : ι → Bool) (k β : ι → ℝ) (r : ℝ) : Finset ι :=
  univ.filter (fun i => if resp i then k i - r ≤ β i else fixed i = true)

theorem compliers_mono (resp fixed : ι → Bool) (k β : ι → ℝ) {r r' : ℝ} (h : r ≤ r') :
    compliers resp fixed k β r ⊆ compliers resp fixed k β r' := by
  intro i hi
  simp only [compliers, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  split_ifs at hi ⊢ with hr
  · linarith
  · exact hi

theorem conditional_ge_unconditional (resp fixed : ι → Bool) (k β : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    compliers resp fixed k β 0 ⊆ compliers resp fixed k β r :=
  compliers_mono resp fixed k β hr

theorem conditional_strict (resp fixed : ι → Bool) (k β : ι → ℝ) {r : ℝ} {i : ι} (hi : resp i = true)
    (hlo : β i < k i) (hhi : k i - r ≤ β i) :
    i ∈ compliers resp fixed k β r ∧ i ∉ compliers resp fixed k β 0 := by
  simp only [compliers, Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true]
  exact ⟨hhi, by linarith⟩

theorem full_compliance (resp fixed : ι → Bool) (k β : ι → ℝ) {r : ℝ} (h : ∀ i, resp i = true → k i - β i ≤ r)
    {i : ι} (hi : resp i = true) : i ∈ compliers resp fixed k β r := by
  simp only [compliers, Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true]
  linarith [h i hi]

theorem infection_le (resp fixed : ι → Bool) (k β : ι → ℝ) {I : Finset ι → ℝ}
    (hI : ∀ s t : Finset ι, s ⊆ t → I t ≤ I s) {r : ℝ} (hr : 0 ≤ r) :
    I (compliers resp fixed k β r) ≤ I (compliers resp fixed k β 0) :=
  hI _ _ (conditional_ge_unconditional resp fixed k β hr)

end CR

section PS

variable {Ω : Type*} [Fintype Ω]

theorem arbitration_beats_strike {p g k h : Ω → ℝ} (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) (hh : ∀ s, 0 ≤ h s)
    {o y z ga kb a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hga : ∑ s, p s * g s ≤ ga) (hkb : kb ≤ ∑ s, p s * k s) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    a * ∑ s, p s * φ (o + g s) + b * ∑ s, p s * φ (y - k s) + e * ∑ s, p s * φ (z - h s) ≤
      a * φ (o + ga) + b * φ (y - kb) + e * φ z := by
  have hw : ∀ s ∈ (univ : Finset Ω), 0 ≤ p s := fun s _ => hp s
  have mean : ∀ (c : ℝ) (f : Ω → ℝ), ∑ s, p s * (c + f s) = c + ∑ s, p s * f s := by
    intro c f
    have h1 : ∑ s, p s * (c + f s) = ∑ s, (c * p s + p s * f s) := Finset.sum_congr rfl fun s _ => by ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, mul_one]
  have j1 := sure_ge_lottery hφ hw hp1 (x := fun s => o + g s) (c := o + ga) (by rw [mean]; linarith)
  have j2 := sure_ge_lottery hφ hw hp1 (x := fun s => y - k s) (c := y - kb) (by
    have := mean y (fun s => -k s)
    simp only [← sub_eq_add_neg] at this
    rw [this]
    have e1 : ∑ s, p s * -k s = -∑ s, p s * k s := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1]; linarith)
  have j3 := sure_ge_lottery hφ hw hp1 (x := fun s => z - h s) (c := z) (by
    have := mean z (fun s => -h s)
    simp only [← sub_eq_add_neg] at this
    rw [this]
    have e1 : ∑ s, p s * -h s = -∑ s, p s * h s := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1]
    have : 0 ≤ ∑ s, p s * h s := Finset.sum_nonneg fun s _ => mul_nonneg (hp s) (hh s)
    linarith)
  have := mul_le_mul_of_nonneg_left j1 ha
  have := mul_le_mul_of_nonneg_left j2 hb
  have := mul_le_mul_of_nonneg_left j3 he
  linarith

theorem arbitration_strict_util {p g k h : Ω → ℝ} (hp1 : ∑ s, p s = 1) {o y z a b e : ℝ} (he : 0 < e)
    (hharm : 0 < ∑ s, p s * h s) :
    a * ∑ s, p s * (o + g s) + b * ∑ s, p s * (y - k s) + e * ∑ s, p s * (z - h s) <
      a * (o + ∑ s, p s * g s) + b * (y - ∑ s, p s * k s) + e * z := by
  have m : ∀ (c : ℝ) (f : Ω → ℝ) (σ : ℝ), ∑ s, p s * (c + σ * f s) = c + σ * ∑ s, p s * f s := by
    intro c f σ
    have h1 : ∑ s, p s * (c + σ * f s) = ∑ s, (c * p s + σ * (p s * f s)) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, mul_one]
  have e1 : ∑ s, p s * (o + g s) = o + ∑ s, p s * g s := by
    have := m o g 1; simp only [one_mul] at this; exact this
  have e2 : ∑ s, p s * (y - k s) = y - ∑ s, p s * k s := by
    have := m y k (-1); simp only [neg_one_mul, ← sub_eq_add_neg] at this; exact this
  have e3 : ∑ s, p s * (z - h s) = z - ∑ s, p s * h s := by
    have := m z h (-1); simp only [neg_one_mul, ← sub_eq_add_neg] at this; exact this
  rw [e1, e2, e3]
  nlinarith

end PS

section Review

variable {Θ X : Type*} [Fintype Θ] [Fintype X] [DecidableEq X]

def vFixed (pq : Θ → X → ℝ) (uA : Θ → ℝ) : ℝ := ∑ θ, ∑ x, pq θ x * uA θ

def vReview (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X) : ℝ :=
  ∑ θ, ∑ x, pq θ x * (if x ∈ T then uB θ - k else uA θ)

def gain (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (x : X) : ℝ := ∑ θ, pq θ x * (uB θ - uA θ - k)

theorem review_eq (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X) :
    vReview pq uA uB k T = vFixed pq uA + ∑ x ∈ T, gain pq uA uB k x := by
  unfold vReview vFixed gain
  have e : ∀ θ x, pq θ x * (if x ∈ T then uB θ - k else uA θ) =
      pq θ x * uA θ + (if x ∈ T then pq θ x * (uB θ - uA θ - k) else 0) := by
    intro θ x; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib]
  congr 1
  calc ∑ θ, ∑ x, (if x ∈ T then pq θ x * (uB θ - uA θ - k) else 0)
      = ∑ x, ∑ θ, (if x ∈ T then pq θ x * (uB θ - uA θ - k) else 0) := Finset.sum_comm
    _ = ∑ x, (if x ∈ T then ∑ θ, pq θ x * (uB θ - uA θ - k) else 0) :=
        Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = ∑ x ∈ T, ∑ θ, pq θ x * (uB θ - uA θ - k) := by rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem review_ge_iff_voi (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X) :
    vFixed pq uA ≤ vReview pq uA uB k T ↔
      k * ∑ x ∈ T, ∑ θ, pq θ x ≤ ∑ x ∈ T, ∑ θ, pq θ x * (uB θ - uA θ) := by
  rw [review_eq]
  have e : ∑ x ∈ T, gain pq uA uB k x = ∑ x ∈ T, ∑ θ, pq θ x * (uB θ - uA θ) - k * ∑ x ∈ T, ∑ θ, pq θ x := by
    unfold gain
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun θ _ => by ring
  rw [e]
  constructor <;> intro h <;> linarith

open Classical in

noncomputable def trigger (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) : Finset X :=
  univ.filter (fun x => 0 ≤ gain pq uA uB k x)

theorem mem_trigger {pq : Θ → X → ℝ} {uA uB : Θ → ℝ} {k : ℝ} {x : X} :
    x ∈ trigger pq uA uB k ↔ 0 ≤ gain pq uA uB k x := by
  classical
  unfold trigger
  simp

theorem review_breakpoint_ge (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) :
    vFixed pq uA ≤ vReview pq uA uB k (trigger pq uA uB k) := by
  classical
  rw [review_eq]
  have : 0 ≤ ∑ x ∈ trigger pq uA uB k, gain pq uA uB k x :=
    Finset.sum_nonneg fun x hx => mem_trigger.1 hx
  linarith

theorem review_breakpoint_best (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X) :
    vReview pq uA uB k T ≤ vReview pq uA uB k (trigger pq uA uB k) := by
  classical
  rw [review_eq, review_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun x => 0 ≤ gain pq uA uB k x) (gain pq uA uB k)
  have hneg : ∑ x ∈ T.filter (fun x => ¬ 0 ≤ gain pq uA uB k x), gain pq uA uB k x ≤ 0 :=
    Finset.sum_nonpos fun x hx => le_of_lt (not_le.1 (Finset.mem_filter.1 hx).2)
  have hsub : ∑ x ∈ T.filter (fun x => 0 ≤ gain pq uA uB k x), gain pq uA uB k x ≤
      ∑ x ∈ trigger pq uA uB k, gain pq uA uB k x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro x hx
      exact mem_trigger.2 (Finset.mem_filter.1 hx).2
    · intro x hx _
      exact mem_trigger.1 hx
  linarith

theorem review_every_chooser (pq : Θ → X → ℝ) (uA uB : Θ → (ℝ → ℝ) → ℝ) (k : ℝ) (T : Finset X)
    (hT : ∀ x ∈ T, ∀ φ, Chooser φ → 0 ≤ gain pq (fun θ => uA θ φ) (fun θ => uB θ φ) k x) :
    ∀ φ, Chooser φ → vFixed pq (fun θ => uA θ φ) ≤ vReview pq (fun θ => uA θ φ) (fun θ => uB θ φ) k T := by
  intro φ hφ
  rw [review_eq]
  have := Finset.sum_nonneg fun x hx => hT x hx φ hφ
  linarith

theorem review_strict (pq : Θ → X → ℝ) (uA uB : Θ → ℝ) (k : ℝ) (T : Finset X)
    (hT : ∀ x ∈ T, 0 ≤ gain pq uA uB k x) {x₀ : X} (hx₀ : x₀ ∈ T) (hpos : 0 < gain pq uA uB k x₀) :
    vFixed pq uA < vReview pq uA uB k T := by
  rw [review_eq]
  have : 0 < ∑ x ∈ T, gain pq uA uB k x := lt_of_lt_of_le hpos (Finset.single_le_sum hT hx₀)
  linarith

end Review

section Breakpoints

open EvidenceBreakpoint

theorem band_sub_Ici_iff {m w j t : ℝ} (hj : 0 ≤ j) (htm : t ≤ m) :
    Band m w j ⊆ Set.Ici t ↔ w ^ 2 * j ≤ (m - t) ^ 2 :=
  Chooser.sqBand_sub_Ici_iff (mul_nonneg (sq_nonneg w) hj) htm

theorem gt_band_iff {j : ℝ} (hj : 0 ≤ j) : Band (63 / 200) (33 / 200) j ⊆ Set.Ici 0 ↔ j ≤ 441 / 121 := by
  rw [band_sub_Ici_iff hj (by norm_num)]
  constructor <;> intro h <;> nlinarith

theorem ps_band_iff {j : ℝ} (hj : 0 ≤ j) : Band (133 / 100) (117 / 100) j ⊆ Set.Ici 0 ↔ j ≤ 17689 / 13689 := by
  rw [band_sub_Ici_iff hj (by norm_num)]
  constructor <;> intro h <;> nlinarith

theorem ps_mancha_band_iff {j : ℝ} (hj : 0 ≤ j) :
    Band (107 / 200) (23 / 200) j ⊆ Set.Ici 0 ↔ j ≤ 11449 / 529 := by
  rw [band_sub_Ici_iff hj (by norm_num)]
  constructor <;> intro h <;> nlinarith

theorem becker_same_conduct {ι : Type*} (gain : ι → ℝ) (pc wT wR : ℝ) (hw : wT = wR) :
    {i | pc * wT < gain i} = {i | pc * wR < gain i} := by
  rw [hw]

theorem ds_breakpoint {e Hc ω ρ W : ℝ} (hH : 0 < Hc) : e * Hc < ω * ρ * W ↔ e < ω * ρ * W / Hc := by
  rw [lt_div_iff₀ hH]

end Breakpoints

section GR

noncomputable def piT : Fin 5 → ℝ := ![1 / 10, 1 / 10, 1 / 10, 7 / 20, 7 / 20]

noncomputable def piV : Fin 5 → ℝ := ![3 / 10, 3 / 10, 3 / 10, 1 / 20, 1 / 20]

theorem general_law_head_count :
    (∀ i, piT i < 1 / 2) ∧ ∑ i, piT i = 1 ∧ ∑ i, piV i = 1 ∧
      ∑ i, (piV i * 1 - piT i * 2) < 0 ∧
      0 < piV 0 * 1 - piT 0 * 2 ∧ 0 < piV 1 * 1 - piT 1 * 2 ∧ 0 < piV 2 * 1 - piT 2 * 2 := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [piT] <;> norm_num
  · simp [piT, Fin.sum_univ_five]; norm_num
  · simp [piV, Fin.sum_univ_five]; norm_num
  · simp [piT, piV, Fin.sum_univ_five]; norm_num
  all_goals simp [piT, piV]; norm_num

end GR

end Lex.PremisesDerived
