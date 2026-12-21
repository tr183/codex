import Lex.CostlyTwoGroupOrder

namespace Lex.WSMkt

open CostlyTwoGroup MinCascade CostlyTwoGroupOrder

variable (n₁ n₂ lam : ℝ)

noncomputable def wshift (s x y : ℝ) : ℝ × ℝ :=
  (x + min s (lam * s) / n₁, y - max (lam * s) s / n₂)

noncomputable def weqLevel (x y : ℝ) : ℝ :=
  if x ≤ y then (lam * n₁ * x + n₂ * y) / (lam * n₁ + n₂) else (n₁ * x + lam * n₂ * y) / (n₁ + lam * n₂)

noncomputable def weqShift (x y : ℝ) : ℝ :=
  if x ≤ y then (y - x) / (1 / n₁ + lam / n₂) else -((x - y) / (1 / n₂ + lam / n₁))

def WBeats (a b : ℝ × ℝ) : Prop :=
  (∀ φ, Chooser φ → n₁ * φ b.1 + n₂ * φ b.2 ≤ n₁ * φ a.1 + n₂ * φ a.2) ∧
    ∃ φ, Chooser φ ∧ n₁ * φ b.1 + n₂ * φ b.2 < n₁ * φ a.1 + n₂ * φ a.2

variable (u v G L : ℝ)

noncomputable def wlev (l : Law) : ℝ × ℝ := wshift n₁ n₂ lam l.2 (base u v G L l.1).1 (base u v G L l.1).2

def wJm : Set Law := {l | ∀ m : Law, ¬ WBeats n₁ n₂ (wlev n₁ n₂ lam u v G L m) (wlev n₁ n₂ lam u v G L l)}

noncomputable def wgF : ℝ := weqLevel n₁ n₂ lam u v

noncomputable def wgR : ℝ := weqLevel n₁ n₂ lam (u + G) (v - L)

noncomputable def wtstar : ℝ := max (wgF n₁ n₂ lam u v) (wgR n₁ n₂ lam u v G L)

def wtests (Suff Rights : Law → Prop) (phi : Prop) : List (Law → Prop) :=
  [Suff, fun l => l.1 = false ∨ phi, Rights, fun l => wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L l)]

noncomputable def wFstar : Law := (false, weqShift n₁ n₂ lam u v)

noncomputable def wRstar : Law := (true, weqShift n₁ n₂ lam (u + G) (v - L))

variable {n₁ n₂ lam u v G L}

theorem wshift_one (s x y : ℝ) : wshift 1 1 lam s x y = shift lam s x y := by
  simp [wshift, shift]

theorem weqLevel_one (x y : ℝ) : weqLevel 1 1 lam x y = eqLevel lam x y := by
  unfold weqLevel eqLevel
  split_ifs with h
  · rw [max_eq_right h, min_eq_left h]; congr 1 <;> ring
  · have h' := (not_le.1 h).le
    rw [max_eq_left h', min_eq_right h']; congr 1 <;> ring

section Guar

theorem wshift_of_nonneg (hl : 1 < lam) {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    wshift n₁ n₂ lam s x y = (x + s / n₁, y - lam * s / n₂) := by
  have h : s ≤ lam * s := by nlinarith
  simp only [wshift, min_eq_left h, max_eq_left h]

theorem wshift_of_nonpos (hl : 1 < lam) {s : ℝ} (hs : s ≤ 0) (x y : ℝ) :
    wshift n₁ n₂ lam s x y = (x + lam * s / n₁, y - s / n₂) := by
  have h : lam * s ≤ s := by nlinarith
  simp only [wshift, min_eq_right h, max_eq_right h]

theorem weqLevel_of_le {x y : ℝ} (h : x ≤ y) :
    weqLevel n₁ n₂ lam x y = (lam * n₁ * x + n₂ * y) / (lam * n₁ + n₂) := by
  simp only [weqLevel, h, ↓reduceIte]

theorem weqLevel_of_lt {x y : ℝ} (h : y < x) :
    weqLevel n₁ n₂ lam x y = (n₁ * x + lam * n₂ * y) / (n₁ + lam * n₂) := by
  simp only [weqLevel, show ¬ x ≤ y from not_le.2 h, ↓reduceIte]

theorem weqShift_of_le {x y : ℝ} (h : x ≤ y) :
    weqShift n₁ n₂ lam x y = (y - x) / (1 / n₁ + lam / n₂) := by
  simp only [weqShift, h, ↓reduceIte]

theorem weqShift_of_lt {x y : ℝ} (h : y < x) :
    weqShift n₁ n₂ lam x y = -((x - y) / (1 / n₂ + lam / n₁)) := by
  simp only [weqShift, show ¬ x ≤ y from not_le.2 h, ↓reduceIte]

theorem weqLevel_mul_le (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {x y : ℝ} (h : x ≤ y) :
    (lam * n₁ + n₂) * weqLevel n₁ n₂ lam x y = lam * n₁ * x + n₂ * y := by
  rw [weqLevel_of_le h]
  have : lam * n₁ + n₂ ≠ 0 := by nlinarith
  field_simp

theorem weqLevel_mul_lt (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {x y : ℝ} (h : y < x) :
    (n₁ + lam * n₂) * weqLevel n₁ n₂ lam x y = n₁ * x + lam * n₂ * y := by
  rw [weqLevel_of_lt h]
  have : n₁ + lam * n₂ ≠ 0 := by nlinarith
  field_simp

theorem wguar_le (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (s x y : ℝ) :
    guar (wshift n₁ n₂ lam s x y) ≤ weqLevel n₁ n₂ lam x y := by
  have hA : n₁ * (s / n₁) = s := mul_div_cancel₀ s hn₁.ne'
  have hB : n₂ * (lam * s / n₂) = lam * s := mul_div_cancel₀ _ hn₂.ne'
  have hA' : n₁ * (lam * s / n₁) = lam * s := mul_div_cancel₀ _ hn₁.ne'
  have hB' : n₂ * (s / n₂) = s := mul_div_cancel₀ s hn₂.ne'
  have hl0 : 0 < lam := by linarith
  unfold guar
  rcases le_or_gt x y with hp | hp
  · have hE := weqLevel_mul_le hn₁ hn₂ hl hp
    have hD : 0 < lam * n₁ + n₂ := by nlinarith
    rcases le_total 0 s with hs | hs
    · rw [wshift_of_nonneg hl hs]
      simp only
      set m := min (x + s / n₁) (y - lam * s / n₂)
      have a1 : m ≤ x + s / n₁ := min_le_left _ _
      have a2 : m ≤ y - lam * s / n₂ := min_le_right _ _
      have b1 : lam * n₁ * m ≤ lam * n₁ * (x + s / n₁) := mul_le_mul_of_nonneg_left a1 (by positivity)
      have b2 : n₂ * m ≤ n₂ * (y - lam * s / n₂) := mul_le_mul_of_nonneg_left a2 hn₂.le
      have : (lam * n₁ + n₂) * m ≤ (lam * n₁ + n₂) * weqLevel n₁ n₂ lam x y := by
        have e1 : lam * n₁ * (x + s / n₁) = lam * n₁ * x + lam * (n₁ * (s / n₁)) := by ring
        have e2 : n₂ * (y - lam * s / n₂) = n₂ * y - n₂ * (lam * s / n₂) := by ring
        rw [e1, hA] at b1; rw [e2, hB] at b2
        nlinarith
      exact le_of_mul_le_mul_left this hD
    · rw [wshift_of_nonpos hl hs]
      simp only

      have hx : x ≤ weqLevel n₁ n₂ lam x y := by
        have : (lam * n₁ + n₂) * x ≤ (lam * n₁ + n₂) * weqLevel n₁ n₂ lam x y := by
          rw [hE]; nlinarith
        exact le_of_mul_le_mul_left this hD
      have : lam * s / n₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hn₁.le
      exact le_trans (min_le_left _ _) (by linarith)
  · have hE := weqLevel_mul_lt hn₁ hn₂ hl hp
    have hD : 0 < n₁ + lam * n₂ := by nlinarith
    rcases le_total 0 s with hs | hs
    · rw [wshift_of_nonneg hl hs]
      simp only
      have hy : y ≤ weqLevel n₁ n₂ lam x y := by
        have : (n₁ + lam * n₂) * y ≤ (n₁ + lam * n₂) * weqLevel n₁ n₂ lam x y := by
          rw [hE]; nlinarith
        exact le_of_mul_le_mul_left this hD
      have : 0 ≤ lam * s / n₂ := div_nonneg (by nlinarith) hn₂.le
      exact le_trans (min_le_right _ _) (by linarith)
    · rw [wshift_of_nonpos hl hs]
      simp only
      set m := min (x + lam * s / n₁) (y - s / n₂)
      have a1 : m ≤ x + lam * s / n₁ := min_le_left _ _
      have a2 : m ≤ y - s / n₂ := min_le_right _ _
      have b1 : n₁ * m ≤ n₁ * (x + lam * s / n₁) := mul_le_mul_of_nonneg_left a1 hn₁.le
      have b2 : lam * n₂ * m ≤ lam * n₂ * (y - s / n₂) := mul_le_mul_of_nonneg_left a2 (by positivity)
      have : (n₁ + lam * n₂) * m ≤ (n₁ + lam * n₂) * weqLevel n₁ n₂ lam x y := by
        have e1 : n₁ * (x + lam * s / n₁) = n₁ * x + n₁ * (lam * s / n₁) := by ring
        have e2 : lam * n₂ * (y - s / n₂) = lam * n₂ * y - lam * (n₂ * (s / n₂)) := by ring
        rw [e1, hA'] at b1; rw [e2, hB'] at b2
        nlinarith
      exact le_of_mul_le_mul_left this hD

theorem weq_of_le (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {s x y : ℝ}
    (h : weqLevel n₁ n₂ lam x y ≤ guar (wshift n₁ n₂ lam s x y)) : s = weqShift n₁ n₂ lam x y := by
  have hA : n₁ * (s / n₁) = s := mul_div_cancel₀ s hn₁.ne'
  have hB : n₂ * (lam * s / n₂) = lam * s := mul_div_cancel₀ _ hn₂.ne'
  have hA' : n₁ * (lam * s / n₁) = lam * s := mul_div_cancel₀ _ hn₁.ne'
  have hB' : n₂ * (s / n₂) = s := mul_div_cancel₀ s hn₂.ne'
  have hl0 : 0 < lam := by linarith
  unfold guar at h
  rw [le_min_iff] at h
  obtain ⟨ha, hb⟩ := h
  rcases lt_trichotomy x y with hp | hp | hp
  · have hE := weqLevel_mul_le hn₁ hn₂ hl hp.le
    have hD : 0 < lam * n₁ + n₂ := by nlinarith
    have hx : x < weqLevel n₁ n₂ lam x y := by
      have : (lam * n₁ + n₂) * x < (lam * n₁ + n₂) * weqLevel n₁ n₂ lam x y := by
        rw [hE]; nlinarith
      exact lt_of_mul_lt_mul_left this hD.le
    rcases le_total 0 s with hs | hs
    · rw [wshift_of_nonneg hl hs] at ha hb
      simp only at ha hb

      have c1 : lam * n₁ * weqLevel n₁ n₂ lam x y ≤ lam * n₁ * (x + s / n₁) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      have c2 : n₂ * weqLevel n₁ n₂ lam x y ≤ n₂ * (y - lam * s / n₂) := mul_le_mul_of_nonneg_left hb hn₂.le
      have e1 : lam * n₁ * (x + s / n₁) = lam * n₁ * x + lam * (n₁ * (s / n₁)) := by ring
      have e2 : n₂ * (y - lam * s / n₂) = n₂ * y - n₂ * (lam * s / n₂) := by ring
      rw [e1, hA] at c1; rw [e2, hB] at c2

      have q1 : n₂ * (y - lam * s / n₂) ≤ n₂ * weqLevel n₁ n₂ lam x y := by
        rw [e2, hB]; nlinarith
      have q1' : y - lam * s / n₂ ≤ weqLevel n₁ n₂ lam x y := le_of_mul_le_mul_left q1 hn₂
      have q2 : lam * n₁ * (x + s / n₁) ≤ lam * n₁ * weqLevel n₁ n₂ lam x y := by
        rw [e1, hA]; nlinarith
      have q2' : x + s / n₁ ≤ weqLevel n₁ n₂ lam x y := le_of_mul_le_mul_left q2 (by positivity)
      have heq : x + s / n₁ = y - lam * s / n₂ := by linarith
      have hden : 0 < 1 / n₁ + lam / n₂ := by positivity
      rw [weqShift_of_le hp.le, eq_div_iff hden.ne']
      have : s * (1 / n₁ + lam / n₂) = s / n₁ + lam * s / n₂ := by ring
      rw [this]; linarith
    · rw [wshift_of_nonpos hl hs] at ha
      simp only at ha
      have : lam * s / n₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hn₁.le
      linarith
  · subst hp
    have hlev : weqLevel n₁ n₂ lam x x = x := by
      rw [weqLevel_of_le le_rfl]
      have : lam * n₁ + n₂ ≠ 0 := by nlinarith
      rw [div_eq_iff this]; ring
    have hsh : weqShift n₁ n₂ lam x x = 0 := by rw [weqShift_of_le le_rfl]; simp
    rw [hsh]; rw [hlev] at ha hb
    rcases le_total 0 s with hs | hs
    · rw [wshift_of_nonneg hl hs] at hb
      simp only at hb
      have : lam * s / n₂ ≤ 0 := by linarith
      have : lam * s ≤ 0 := by
        have := mul_le_mul_of_nonneg_left this hn₂.le; rw [hB] at this; linarith
      nlinarith
    · rw [wshift_of_nonpos hl hs] at ha
      simp only at ha
      have : 0 ≤ lam * s / n₁ := by linarith
      have : 0 ≤ lam * s := by
        have := mul_le_mul_of_nonneg_left this hn₁.le; rw [hA'] at this; linarith
      nlinarith
  · have hE := weqLevel_mul_lt hn₁ hn₂ hl hp
    have hD : 0 < n₁ + lam * n₂ := by nlinarith
    have hy : y < weqLevel n₁ n₂ lam x y := by
      have : (n₁ + lam * n₂) * y < (n₁ + lam * n₂) * weqLevel n₁ n₂ lam x y := by
        rw [hE]; nlinarith
      exact lt_of_mul_lt_mul_left this hD.le
    rcases le_total 0 s with hs | hs
    · rw [wshift_of_nonneg hl hs] at hb
      simp only at hb
      have : 0 ≤ lam * s / n₂ := div_nonneg (by nlinarith) hn₂.le
      linarith
    · rw [wshift_of_nonpos hl hs] at ha hb
      simp only at ha hb
      have c1 : n₁ * weqLevel n₁ n₂ lam x y ≤ n₁ * (x + lam * s / n₁) := mul_le_mul_of_nonneg_left ha hn₁.le
      have c2 : lam * n₂ * weqLevel n₁ n₂ lam x y ≤ lam * n₂ * (y - s / n₂) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      have e1 : n₁ * (x + lam * s / n₁) = n₁ * x + n₁ * (lam * s / n₁) := by ring
      have e2 : lam * n₂ * (y - s / n₂) = lam * n₂ * y - lam * (n₂ * (s / n₂)) := by ring
      rw [e1, hA'] at c1; rw [e2, hB'] at c2
      have q1 : n₁ * (x + lam * s / n₁) ≤ n₁ * weqLevel n₁ n₂ lam x y := by
        rw [e1, hA']; nlinarith
      have q1' : x + lam * s / n₁ ≤ weqLevel n₁ n₂ lam x y := le_of_mul_le_mul_left q1 hn₁
      have q2 : lam * n₂ * (y - s / n₂) ≤ lam * n₂ * weqLevel n₁ n₂ lam x y := by
        rw [e2, hB']; nlinarith
      have q2' : y - s / n₂ ≤ weqLevel n₁ n₂ lam x y := le_of_mul_le_mul_left q2 (by positivity)
      have heq : x + lam * s / n₁ = y - s / n₂ := by linarith
      have hden : 0 < 1 / n₂ + lam / n₁ := by positivity
      have key : -s = (x - y) / (1 / n₂ + lam / n₁) := by
        rw [eq_div_iff hden.ne']
        have : -s * (1 / n₂ + lam / n₁) = -(s / n₂ + lam * s / n₁) := by ring
        rw [this]; linarith
      rw [weqShift_of_lt hp, ← key]; ring

theorem wshift_weqShift (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (x y : ℝ) :
    wshift n₁ n₂ lam (weqShift n₁ n₂ lam x y) x y = (weqLevel n₁ n₂ lam x y, weqLevel n₁ n₂ lam x y) := by
  have hl0 : 0 < lam := by linarith
  rcases le_or_gt x y with hp | hp
  · have hs : 0 ≤ weqShift n₁ n₂ lam x y := by
      rw [weqShift_of_le hp]; exact div_nonneg (by linarith) (by positivity)
    rw [wshift_of_nonneg hl hs, weqLevel_of_le hp, weqShift_of_le hp]
    have h1 : lam * n₁ + n₂ ≠ 0 := by nlinarith
    rw [Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · have hs : weqShift n₁ n₂ lam x y ≤ 0 := by
      rw [weqShift_of_lt hp]
      exact neg_nonpos.2 (div_nonneg (by linarith) (by positivity))
    rw [wshift_of_nonpos hl hs, weqLevel_of_lt hp, weqShift_of_lt hp]
    have h1 : n₁ + lam * n₂ ≠ 0 := by nlinarith
    rw [Prod.mk.injEq]
    constructor <;> field_simp <;> ring

end Guar

section Model

theorem weqLevel_base_false : weqLevel n₁ n₂ lam (base u v G L false).1 (base u v G L false).2 =
    wgF n₁ n₂ lam u v := rfl

theorem weqLevel_base_true : weqLevel n₁ n₂ lam (base u v G L true).1 (base u v G L true).2 =
    wgR n₁ n₂ lam u v G L := rfl

theorem wtop_le (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (l : Law) :
    guar (wlev n₁ n₂ lam u v G L l) ≤ wtstar n₁ n₂ lam u v G L := by
  obtain ⟨b, s⟩ := l
  have h := wguar_le hn₁ hn₂ hl s (base u v G L b).1 (base u v G L b).2
  cases b
  · rw [weqLevel_base_false] at h; exact le_trans h (le_max_left _ _)
  · rw [weqLevel_base_true] at h; exact le_trans h (le_max_right _ _)

theorem wlev_Fstar (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) :
    wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v) = (wgF n₁ n₂ lam u v, wgF n₁ n₂ lam u v) :=
  wshift_weqShift hn₁ hn₂ hl u v

theorem wlev_Rstar (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) :
    wlev n₁ n₂ lam u v G L (wRstar n₁ n₂ lam u v G L) = (wgR n₁ n₂ lam u v G L, wgR n₁ n₂ lam u v G L) :=
  wshift_weqShift hn₁ hn₂ hl (u + G) (v - L)

theorem wtop_cases (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {l : Law}
    (h : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L l)) :
    (l.1 = false ∧ l = wFstar n₁ n₂ lam u v ∧ wgF n₁ n₂ lam u v = wtstar n₁ n₂ lam u v G L) ∨
      (l.1 = true ∧ l = wRstar n₁ n₂ lam u v G L ∧ wgR n₁ n₂ lam u v G L = wtstar n₁ n₂ lam u v G L) := by
  obtain ⟨b, s⟩ := l
  have hle := wguar_le hn₁ hn₂ hl s (base u v G L b).1 (base u v G L b).2
  cases b
  · rw [weqLevel_base_false] at hle
    have h2 : wgF n₁ n₂ lam u v ≤ wtstar n₁ n₂ lam u v G L := le_max_left _ _
    have e : wgF n₁ n₂ lam u v = wtstar n₁ n₂ lam u v G L := le_antisymm h2 (le_trans h hle)
    have hs : s = weqShift n₁ n₂ lam u v := by
      apply weq_of_le hn₁ hn₂ hl
      show wgF n₁ n₂ lam u v ≤ _
      exact le_trans (le_of_eq e) h
    left; exact ⟨rfl, Prod.ext rfl hs, e⟩
  · rw [weqLevel_base_true] at hle
    have h2 : wgR n₁ n₂ lam u v G L ≤ wtstar n₁ n₂ lam u v G L := le_max_right _ _
    have e : wgR n₁ n₂ lam u v G L = wtstar n₁ n₂ lam u v G L := le_antisymm h2 (le_trans h hle)
    have hs : s = weqShift n₁ n₂ lam (u + G) (v - L) := by
      apply weq_of_le hn₁ hn₂ hl
      show wgR n₁ n₂ lam u v G L ≤ _
      exact le_trans (le_of_eq e) h
    right; exact ⟨rfl, Prod.ext rfl hs, e⟩

theorem wtop_lev (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {l : Law}
    (h : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L l)) :
    wlev n₁ n₂ lam u v G L l = (wtstar n₁ n₂ lam u v G L, wtstar n₁ n₂ lam u v G L) := by
  rcases wtop_cases hn₁ hn₂ hl h with ⟨-, rfl, e⟩ | ⟨-, rfl, e⟩
  · rw [wlev_Fstar hn₁ hn₂ hl, e]
  · rw [wlev_Rstar hn₁ hn₂ hl, e]

theorem guar_ge_of_wbeats (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a : ℝ × ℝ} {t : ℝ}
    (h : WBeats n₁ n₂ a (t, t)) : t ≤ guar a := by
  have hw := h.1 _ (chooser_min t)
  simp only [min_self] at hw
  have m1 : min a.1 t ≤ t := min_le_right _ _
  have m2 : min a.2 t ≤ t := min_le_right _ _
  unfold guar
  rw [le_min_iff]
  constructor
  · by_contra hc0
    have hc := not_le.1 hc0
    rw [min_eq_left hc.le] at hw
    nlinarith
  · by_contra hc0
    have hc := not_le.1 hc0
    rw [min_eq_left hc.le] at hw
    nlinarith

theorem wtop_mem (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) {l : Law}
    (h : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L l)) : l ∈ wJm n₁ n₂ lam u v G L := by
  show ∀ m : Law, ¬ WBeats n₁ n₂ (wlev n₁ n₂ lam u v G L m) (wlev n₁ n₂ lam u v G L l)
  intro m hb
  rw [wtop_lev hn₁ hn₂ hl h] at hb
  have hm := guar_ge_of_wbeats hn₁ hn₂ hb
  rw [wtop_lev hn₁ hn₂ hl hm] at hb
  obtain ⟨-, φ, -, hst⟩ := hb
  exact lt_irrefl _ hst

theorem wguar_Fstar (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) :
    guar (wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v)) = wgF n₁ n₂ lam u v := by
  rw [wlev_Fstar hn₁ hn₂ hl]; exact min_self _

theorem wguar_Rstar (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) :
    guar (wlev n₁ n₂ lam u v G L (wRstar n₁ n₂ lam u v G L)) = wgR n₁ n₂ lam u v G L := by
  rw [wlev_Rstar hn₁ hn₂ hl]; exact min_self _

theorem mem_wtests {Suff Rights : Law → Prop} {phi : Prop} {P : Law → Prop} :
    P ∈ wtests n₁ n₂ lam u v G L Suff Rights phi ↔
      P = Suff ∨ P = (fun l => l.1 = false ∨ phi) ∨ P = Rights ∨
        P = (fun l => wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L l)) := by
  simp only [wtests, List.mem_cons, List.not_mem_nil, or_false]

theorem od_R_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hlt : wgF n₁ n₂ lam u v < wgR n₁ n₂ lam u v G L)
    {Suff Rights : Law → Prop} {phi : Prop} (hphi : phi)
    (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) = {wRstar n₁ n₂ lam u v G L} := by
  have ht : wtstar n₁ n₂ lam u v G L = wgR n₁ n₂ lam u v G L := max_eq_right hlt.le
  have hM : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wRstar n₁ n₂ lam u v G L)) := by
    rw [wguar_Rstar hn₁ hn₂ hl]; exact le_of_eq ht
  have hMJ := wtop_mem hn₁ hn₂ hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_wtests.1 hP with rfl | rfl | rfl | rfl
    · exact (hS l hl' _ hMJ).1 hPl
    · exact Or.inr hphi
    · exact (hRt l hl' _ hMJ).1 hPl
    · exact hM
  · refine ⟨_, mem_wtests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, fun hfl => hne ?_⟩
    rcases wtop_cases hn₁ hn₂ hl hfl with ⟨-, -, e⟩ | ⟨-, rfl, -⟩
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)
    · rfl

theorem od_F_w (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hl : 1 < lam) (hlt : wgR n₁ n₂ lam u v G L < wgF n₁ n₂ lam u v)
    {Suff Rights : Law → Prop} {phi : Prop}
    (hS : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ wJm n₁ n₂ lam u v G L, ∀ b ∈ wJm n₁ n₂ lam u v G L, (Rights a ↔ Rights b)) :
    undom (wtests n₁ n₂ lam u v G L Suff Rights phi) (wJm n₁ n₂ lam u v G L) = {wFstar n₁ n₂ lam u v} := by
  have ht : wtstar n₁ n₂ lam u v G L = wgF n₁ n₂ lam u v := max_eq_left hlt.le
  have hM : wtstar n₁ n₂ lam u v G L ≤ guar (wlev n₁ n₂ lam u v G L (wFstar n₁ n₂ lam u v)) := by
    rw [wguar_Fstar hn₁ hn₂ hl]; exact le_of_eq ht
  have hMJ := wtop_mem hn₁ hn₂ hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_wtests.1 hP with rfl | rfl | rfl | rfl
    · exact (hS l hl' _ hMJ).1 hPl
    · exact Or.inl rfl
    · exact (hRt l hl' _ hMJ).1 hPl
    · exact hM
  · refine ⟨_, mem_wtests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, fun hfl => hne ?_⟩
    rcases wtop_cases hn₁ hn₂ hl hfl with ⟨-, rfl, -⟩ | ⟨-, -, e⟩
    · rfl
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)

end Model

end Lex.WSMkt
