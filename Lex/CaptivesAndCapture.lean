import Lex.HijackedVehicles
import Lex.InfoGuarantee
import Lex.BareAtLeast

namespace Lex.CaptivesAndCapture

open Finset Filter Contract

variable {W : World} {C : Contract W} {G : Finset W.Being} {f o : C.State → W.Being → ℝ} {c : W.Being}

def Struck (C : Contract W) (u : C.State → W.Being → ℝ) (b : W.Being) (lo hi p : ℝ) : Prop :=
  ∃ H ⊆ C.states, (∀ s ∈ H, u s b = lo) ∧ (∀ s, s ∉ H → u s b = hi) ∧ ∑ s ∈ H, C.prob s = p * ∑ s ∈ C.states, C.prob s

theorem Struck.never {u : C.State → W.Being → ℝ} {b : W.Being} {z : ℝ} (h : ∀ s, u s b = z) (lo : ℝ) : Struck C u b lo z 0 :=
  ⟨∅, Finset.empty_subset _, by simp, fun s _ => h s, by simp⟩

theorem Struck.surely {u : C.State → W.Being → ℝ} {b : W.Being} {z : ℝ} (h : ∀ s, u s b = z) (hi : ℝ) : Struck C u b z hi 1 :=
  ⟨C.states, Finset.Subset.refl _, fun s _ => h s, fun s hs => absurd (C.mem_states s) hs, by simp⟩

theorem Struck.sum {u : C.State → W.Being → ℝ} {b : W.Being} {lo hi p : ℝ} (h : Struck C u b lo hi p) (g : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * g (u s b) = (∑ s ∈ C.states, C.prob s) * (p * g lo + (1 - p) * g hi) := by
  classical
  obtain ⟨H, hH, h1, h2, h3⟩ := h
  have e := Finset.sum_sdiff (f := fun s => C.prob s) hH
  rw [← Finset.sum_sdiff hH, Finset.sum_congr rfl fun s hs => by rw [h2 s (Finset.mem_sdiff.1 hs).2],
    Finset.sum_congr (rfl : H = H) fun s hs => by rw [h1 s hs], ← Finset.sum_mul, ← Finset.sum_mul]
  have e' : ∑ s ∈ C.states \ H, C.prob s = (1 - p) * ∑ s ∈ C.states, C.prob s := by linarith
  rw [e', h3]; ring

theorem table_iff (hne : C.states.Nonempty) (hc : c ∉ G) (same : ∀ s b, b ≠ c → b ∉ G → f s b = o s b)
    {l₁ h₁ p₁ l₂ h₂ p₂ : ℝ} (c1 : Struck C f c l₁ h₁ p₁) (c2 : Struck C o c l₂ h₂ p₂) {a₁ b₁ q₁ a₂ b₂ q₂ : W.Being → ℝ}
    (g1 : ∀ i ∈ G, Struck C f i (a₁ i) (b₁ i) (q₁ i)) (g2 : ∀ i ∈ G, Struck C o i (a₂ i) (b₂ i) (q₂ i)) :
    (PrefersP C f o ↔ ∀ k, C.chance c * (p₂ * min l₂ k + (1 - p₂) * min h₂ k) +
        ∑ i ∈ G, C.chance i * (q₂ i * min (a₂ i) k + (1 - q₂ i) * min (b₂ i) k) ≤
      C.chance c * (p₁ * min l₁ k + (1 - p₁) * min h₁ k) +
        ∑ i ∈ G, C.chance i * (q₁ i * min (a₁ i) k + (1 - q₁ i) * min (b₁ i) k)) ∧
    (PrefersP C f o → C.chance c * (p₂ * l₂ + (1 - p₂) * h₂) + ∑ i ∈ G, C.chance i * (q₂ i * a₂ i + (1 - q₂ i) * b₂ i) ≤
      C.chance c * (p₁ * l₁ + (1 - p₁) * h₁) + ∑ i ∈ G, C.chance i * (q₁ i * a₁ i + (1 - q₁ i) * b₁ i)) := by
  classical
  have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  have ho : ∀ s b, b ∉ insert c G → f s b = o s b := fun s b hb => by
    rw [Finset.mem_insert, not_or] at hb; exact same s b hb.1 hb.2
  have key : ∀ (u : C.State → W.Being → ℝ) (l h p : ℝ) (a b q : W.Being → ℝ), Struck C u c l h p →
      (∀ i ∈ G, Struck C u i (a i) (b i) (q i)) → ∀ g : ℝ → ℝ,
      ∑ i ∈ C.states ×ˢ insert c G, C.prob i.1 * C.chance i.2 * g (u i.1 i.2) = (∑ s ∈ C.states, C.prob s) *
        (C.chance c * (p * g l + (1 - p) * g h) + ∑ i ∈ G, C.chance i * (q i * g (a i) + (1 - q i) * g (b i))) := by
    intro u l h p a b q h1 h2 g
    have e : ∀ x, ∑ s ∈ C.states, C.prob s * C.chance x * g (u s x) = C.chance x * ∑ s ∈ C.states, C.prob s * g (u s x) := fun x => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_product_right, Finset.sum_insert hc, mul_add, Finset.mul_sum]
    congr 1
    · exact (e c).trans (by rw [h1.sum g]; ring)
    · exact Finset.sum_congr rfl fun i hi => (e i).trans (by rw [(h2 i hi).sum g]; ring)
  constructor
  · rw [BareAnyTwo.prefersP_iff_caps ho]
    refine forall_congr' fun k => ?_
    rw [key o _ _ _ _ _ _ c2 g2 fun x => min x k, key f _ _ _ _ _ _ c1 g1 fun x => min x k]
    exact mul_le_mul_iff_right₀ hP
  · intro h
    have := BareAnyTwo.net_nonneg_of_prefersP ho h
    rw [BareAnyTwo.net_eq, sub_nonneg] at this
    have e1 := key o _ _ _ _ _ _ c2 g2 id
    have e2 := key f _ _ _ _ _ _ c1 g1 id
    simp only [id] at e1 e2
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this hP

def LossShare (m M k L X : ℝ) : Prop := (k ≤ m → L ≤ 0) ∧ (m ≤ k → k ≤ M → (M - m) * L ≤ (k - m) * X) ∧ (M ≤ k → L ≤ X)

def GainShare (m M k L X : ℝ) : Prop := (k ≤ m → 0 ≤ L) ∧ (m ≤ k → k ≤ M → (k - m) * X ≤ (M - m) * L) ∧ (M ≤ k → X ≤ L)

theorem loss_place {m M y x : ℝ} (k : ℝ) (hx : 0 ≤ x) (h1 : M ≤ y) (h2 : m ≤ y - x) : LossShare m M k (min y k - min (y - x) k) x := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), sub_self]
  · rw [min_eq_right (by linarith : k ≤ y)]
    rcases le_total (y - x) k with e | e
    · rw [min_eq_left e]
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]
    · rw [min_eq_right e, sub_self, mul_zero]; exact mul_nonneg (sub_nonneg.2 h) hx
  · rcases le_total (y - x) k with e | e
    · rw [min_eq_left e]; linarith [min_le_left y k]
    · rw [min_eq_right e]; linarith [min_le_right y k]

theorem gain_place {m M y x : ℝ} (k : ℝ) (hx : 0 ≤ x) (h1 : y ≤ M) (h2 : y - x ≤ m) : GainShare m M k (min y k - min (y - x) k) x := by
  refine ⟨fun _ => sub_nonneg.2 (min_le_min_right k (by linarith)), fun h h' => ?_, fun h => ?_⟩
  · rw [min_eq_left (by linarith : y - x ≤ k)]
    rcases le_total y k with e | e
    · rw [min_eq_left e]; nlinarith [mul_nonneg (sub_nonneg.2 h') hx]
    · rw [min_eq_right e]
      nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]
  · rw [min_eq_left (by linarith : y ≤ k), min_eq_left (by linarith : y - x ≤ k)]; linarith

variable {m M k L X L' X' : ℝ}

theorem LossShare.smul {w : ℝ} (hw : 0 ≤ w) (h : LossShare m M k L X) : LossShare m M k (w * L) (w * X) :=
  ⟨fun e => mul_nonpos_of_nonneg_of_nonpos hw (h.1 e), fun e e' => by linarith [mul_le_mul_of_nonneg_left (h.2.1 e e') hw],
    fun e => mul_le_mul_of_nonneg_left (h.2.2 e) hw⟩

theorem GainShare.smul {w : ℝ} (hw : 0 ≤ w) (h : GainShare m M k L X) : GainShare m M k (w * L) (w * X) :=
  ⟨fun e => mul_nonneg hw (h.1 e), fun e e' => by linarith [mul_le_mul_of_nonneg_left (h.2.1 e e') hw],
    fun e => mul_le_mul_of_nonneg_left (h.2.2 e) hw⟩

theorem LossShare.add (h : LossShare m M k L X) (h' : LossShare m M k L' X') : LossShare m M k (L + L') (X + X') :=
  ⟨fun e => by linarith [h.1 e, h'.1 e], fun e e' => by linarith [h.2.1 e e', h'.2.1 e e'], fun e => by linarith [h.2.2 e, h'.2.2 e]⟩

theorem LossShare.sum {ι : Type*} {I : Finset ι} {l x : ι → ℝ} (h : ∀ i ∈ I, LossShare m M k (l i) (x i)) :
    LossShare m M k (∑ i ∈ I, l i) (∑ i ∈ I, x i) :=
  ⟨fun e => Finset.sum_nonpos fun i hi => (h i hi).1 e, fun e e' => by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (h i hi).2.1 e e',
    fun e => Finset.sum_le_sum fun i hi => (h i hi).2.2 e⟩

theorem GainShare.sum {ι : Type*} {I : Finset ι} {l x : ι → ℝ} (h : ∀ i ∈ I, GainShare m M k (l i) (x i)) :
    GainShare m M k (∑ i ∈ I, l i) (∑ i ∈ I, x i) :=
  ⟨fun e => Finset.sum_nonneg fun i hi => (h i hi).1 e, fun e e' => by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (h i hi).2.1 e e',
    fun e => Finset.sum_le_sum fun i hi => (h i hi).2.2 e⟩

theorem balance (h : LossShare m M k L X) (h' : GainShare m M k L' X') (hX : X ≤ X') : L ≤ L' := by
  rcases le_total k m with e | e
  · exact (h.1 e).trans (h'.1 e)
  rcases le_total M k with e' | e'
  · exact (h.2.2 e').trans (hX.trans (h'.2.2 e'))
  rcases (e.trans e').eq_or_lt with q | q
  · exact (h.1 (by linarith)).trans (h'.1 (by linarith))
  · refine le_of_mul_le_mul_left ?_ (sub_pos.2 q)
    exact (h.2.1 e e').trans ((mul_le_mul_of_nonneg_left hX (sub_nonneg.2 e)).trans (h'.2.1 e e'))

theorem one_pays_iff (hne : C.states.Nonempty) (hc : c ∉ G) (same : ∀ s b, b ≠ c → b ∉ G → f s b = o s b) {P x D r : ℝ}
    (hx : 0 ≤ x) (hD : x ≤ D) (r0 : 0 ≤ r) (r1 : r ≤ 1) (c1 : Struck C f c (P - D) (P - x) r) (c2 : ∀ s, o s c = P)
    {b h q' q : W.Being → ℝ} (hh : ∀ i ∈ G, 0 ≤ h i) (hq : ∀ i ∈ G, q' i ≤ q i) (g1 : ∀ i ∈ G, Struck C f i (b i - h i) (b i) (q' i))
    (g2 : ∀ i ∈ G, Struck C o i (b i - h i) (b i) (q i)) (before : ∀ i ∈ G, b i ≤ P) (after : ∀ i ∈ G, b i - h i ≤ P - D) :
    (PrefersP C f o ↔ C.chance c * ((1 - r) * x + r * D) ≤ ∑ i ∈ G, C.chance i * ((q i - q' i) * h i)) ∧
      (C.chance c * ((1 - r) * x + r * D) < ∑ i ∈ G, C.chance i * ((q i - q' i) * h i) → SuperiorP C f o) := by
  have T := table_iff hne hc same c1 (Struck.never c2 P) g1 g2
  have T' := table_iff hne hc (fun s b h1 h2 => (same s b h1 h2).symm) (Struck.never c2 P) c1 g2 g1
  have e : ∀ F : ℝ → ℝ, ∑ i ∈ G, C.chance i * ((q i - q' i) * (F (b i) - F (b i - h i))) =
      ∑ i ∈ G, C.chance i * (q' i * F (b i - h i) + (1 - q' i) * F (b i)) -
        ∑ i ∈ G, C.chance i * (q i * F (b i - h i) + (1 - q i) * F (b i)) := fun F => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e0 := e id
  simp only [id, sub_sub_cancel] at e0
  have main : PrefersP C f o ↔ C.chance c * ((1 - r) * x + r * D) ≤ ∑ i ∈ G, C.chance i * ((q i - q' i) * h i) := by
    refine ⟨fun h => by have := T.2 h; rw [e0]; linarith, fun ht => T.1.2 fun k => ?_⟩
    have l1 := ((loss_place (m := P - D) (M := P) (y := P) k hx le_rfl (by linarith)).smul (sub_nonneg.2 r1)).add
      ((loss_place (m := P - D) (M := P) (y := P) k (hx.trans hD) le_rfl le_rfl).smul r0)
    have l2 : GainShare (P - D) P k _ _ := GainShare.sum (I := G) fun i hi =>
      ((gain_place k (hh i hi) (before i hi) (after i hi)).smul (sub_nonneg.2 (hq i hi))).smul (C.chance_pos i).le
    have := balance (l1.smul (C.chance_pos c).le) l2 ht
    rw [e fun t => min t k] at this
    linarith
  refine ⟨main, fun hlt => ?_⟩
  classical
  refine (HijackedVehicles.superior_iff (S := insert c G) fun s b hb => ?_).2 ⟨main.2 hlt.le, fun h => ?_⟩
  · rw [Finset.mem_insert, not_or] at hb; exact same s b hb.1 hb.2
  · have := T'.2 h
    rw [e0] at hlt
    linarith

theorem one_spared_iff (hne : C.states.Nonempty) (hc : c ∉ G) (same : ∀ s b, b ≠ c → b ∉ G → f s b = o s b) {a D : ℝ} (hD : 0 ≤ D)
    (c1 : ∀ s, f s c = a) (c2 : ∀ s, o s c = a - D) {b h q' q : W.Being → ℝ} (hh : ∀ i ∈ G, 0 ≤ h i) (hq : ∀ i ∈ G, q' i ≤ q i)
    (g1 : ∀ i ∈ G, Struck C f i (b i - h i) (b i) (q i)) (g2 : ∀ i ∈ G, Struck C o i (b i - h i) (b i) (q' i))
    (before : ∀ i ∈ G, a ≤ b i) (after : ∀ i ∈ G, a - D ≤ b i - h i) :
    (PrefersP C f o ↔ ∑ i ∈ G, C.chance i * ((q i - q' i) * h i) ≤ C.chance c * D) ∧
      (∑ i ∈ G, C.chance i * ((q i - q' i) * h i) < C.chance c * D → SuperiorP C f o) := by
  have T := table_iff hne hc same (Struck.never c1 a) (Struck.never c2 a) g1 g2
  have T' := table_iff hne hc (fun s b h1 h2 => (same s b h1 h2).symm) (Struck.never c2 a) (Struck.never c1 a) g2 g1
  have e : ∀ F : ℝ → ℝ, ∑ i ∈ G, C.chance i * ((q i - q' i) * (F (b i) - F (b i - h i))) =
      ∑ i ∈ G, C.chance i * (q' i * F (b i - h i) + (1 - q' i) * F (b i)) -
        ∑ i ∈ G, C.chance i * (q i * F (b i - h i) + (1 - q i) * F (b i)) := fun F => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e0 := e id
  simp only [id, sub_sub_cancel] at e0
  have main : PrefersP C f o ↔ ∑ i ∈ G, C.chance i * ((q i - q' i) * h i) ≤ C.chance c * D := by
    refine ⟨fun h => by have := T.2 h; rw [e0]; linarith, fun ht => T.1.2 fun k => ?_⟩
    have l1 := gain_place (m := a - D) (M := a) (y := a) k hD le_rfl le_rfl
    have l2 : LossShare (a - D) a k _ _ := LossShare.sum (I := G) fun i hi =>
      ((loss_place k (hh i hi) (before i hi) (after i hi)).smul (sub_nonneg.2 (hq i hi))).smul (C.chance_pos i).le
    have := balance l2 (l1.smul (C.chance_pos c).le) ht
    rw [e fun t => min t k] at this
    linarith
  refine ⟨main, fun hlt => ?_⟩
  classical
  refine (HijackedVehicles.superior_iff (S := insert c G) fun s b hb => ?_).2 ⟨main.2 hlt.le, fun h => ?_⟩
  · rw [Finset.mem_insert, not_or] at hb; exact same s b hb.1 hb.2
  · have := T'.2 h
    rw [e0] at hlt
    linarith

theorem capture_iff (hne : C.states.Nonempty) (hc : c ∉ G) (same : ∀ s b, b ≠ c → b ∉ G → f s b = o s b) {a D : ℝ} (hD : 0 ≤ D)
    (captured : ∀ s, f s c = a) (killed : ∀ s, o s c = a - D) {b h π : W.Being → ℝ} (hh : ∀ i ∈ G, 0 ≤ h i) (hπ : ∀ i ∈ G, 0 ≤ π i)
    (risk : ∀ i ∈ G, Struck C f i (b i - h i) (b i) (π i)) (safe : ∀ i ∈ G, ∀ s, o s i = b i)
    (no_lower : ∀ i ∈ G, a ≤ b i) (no_greater : ∀ i ∈ G, h i ≤ D) :
    (PrefersP C f o ↔ ∑ i ∈ G, C.chance i * (π i * h i) ≤ C.chance c * D) ∧
      (∑ i ∈ G, C.chance i * (π i * h i) < C.chance c * D → SuperiorP C f o) := by
  have := one_spared_iff (q' := fun _ => 0) hne hc same hD captured killed hh hπ risk (fun i hi => Struck.never (safe i hi) _) no_lower
    fun i hi => by linarith [no_lower i hi, no_greater i hi]
  simpa only [sub_zero] using this

theorem capture_guards_lower (hne : C.states.Nonempty) (hc : c ∉ G) (same : ∀ s b, b ≠ c → b ∉ G → f s b = o s b) (hG : G.card = 3)
    (hw : ∀ i ∈ G, C.chance i = C.chance c) (captured : ∀ s, f s c = 10) (killed : ∀ s, o s c = 0)
    (risk : ∀ i ∈ G, Struck C f i 0 5 (1 / 2)) (safe : ∀ i ∈ G, ∀ s, o s i = 5) : ¬ PrefersP C f o ∧ ¬ PrefersP C o f := by
  have hp := C.chance_pos c
  have T := table_iff hne hc same (Struck.never captured 0) (Struck.never killed 0) risk fun i hi => Struck.never (safe i hi) 0
  have T' := table_iff hne hc (fun s b h1 h2 => (same s b h1 h2).symm) (Struck.never killed 0) (Struck.never captured 0)
    (fun i hi => Struck.never (safe i hi) 0) risk
  have e : ∀ t : ℝ, ∑ i ∈ G, C.chance i * t = 3 * (C.chance c * t) := fun t => by
    rw [Finset.sum_congr rfl fun i hi => by rw [hw i hi], Finset.sum_const, hG, nsmul_eq_mul]; norm_num
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := T.1.1 h 5
    rw [e, e] at this
    norm_num at this
    linarith
  · have := T'.2 h
    rw [e, e] at this
    norm_num at this
    linarith

theorem suspension_iff (hne : C.states.Nonempty) (hc : c ∉ G) (same : ∀ s b, b ≠ c → b ∉ G → f s b = o s b) {P x D r : ℝ}
    (hx : 0 ≤ x) (hD : x ≤ D) (r0 : 0 ≤ r) (r1 : r ≤ 1) (suspended : Struck C f c (P - D) (P - x) r) (lesser : ∀ s, o s c = P)
    {b h q' q : W.Being → ℝ} (hh : ∀ i ∈ G, 0 ≤ h i) (nobody_worse : ∀ i ∈ G, q' i ≤ q i)
    (g1 : ∀ i ∈ G, Struck C f i (b i - h i) (b i) (q' i)) (g2 : ∀ i ∈ G, Struck C o i (b i - h i) (b i) (q i))
    (before : ∀ i ∈ G, b i ≤ P) (after : ∀ i ∈ G, b i - h i ≤ P - D) :
    (PrefersP C f o ↔ C.chance c * ((1 - r) * x + r * D) ≤ ∑ i ∈ G, C.chance i * ((q i - q' i) * h i)) ∧
      (C.chance c * ((1 - r) * x + r * D) < ∑ i ∈ G, C.chance i * ((q i - q' i) * h i) → SuperiorP C f o) :=
  one_pays_iff hne hc same hx hD r0 r1 suspended lesser hh nobody_worse g1 g2 before after

theorem suspension_others_worse (hne : C.states.Nonempty) {y z : W.Being} (hcy : c ≠ y) (hcz : c ≠ z) (hyz : y ≠ z)
    (hy : C.chance y = C.chance c) (hz : C.chance z = C.chance c) (same : ∀ s b, b ≠ c → b ≠ y → b ≠ z → f s b = o s b)
    (fc : ∀ s, f s c = 3) (oc : ∀ s, o s c = 4) (fy : ∀ s, f s y = 4) (oy : Struck C o y 0 4 (3 / 4))
    (fz : Struck C f z (-1) 0 (1 / 2)) (oz : ∀ s, o s z = 0) : ¬ PrefersP C f o ∧ ¬ PrefersP C o f := by
  classical
  have hp := C.chance_pos c
  have hG : c ∉ ({y, z} : Finset W.Being) := by simp [hcy, hcz]
  have hs : ∀ s b, b ≠ c → b ∉ ({y, z} : Finset W.Being) → f s b = o s b := fun s b h1 h2 => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2; exact same s b h1 h2.1 h2.2
  have g1 : ∀ i ∈ ({y, z} : Finset W.Being), Struck C f i (if i = y then 0 else -1) (if i = y then 4 else 0)
      (if i = y then 0 else 1 / 2) := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simpa using Struck.never fy 0
    · rw [Finset.mem_singleton.1 hi]; simpa [hyz.symm] using fz
  have g2 : ∀ i ∈ ({y, z} : Finset W.Being), Struck C o i (if i = y then 0 else -1) (if i = y then 4 else 0)
      (if i = y then 3 / 4 else 0) := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simpa using oy
    · rw [Finset.mem_singleton.1 hi]; simpa [hyz.symm] using Struck.never oz (-1)
  have T := table_iff hne hG hs (Struck.never fc 0) (Struck.never oc 0) g1 g2
  have T' := table_iff hne hG (fun s b h1 h2 => (hs s b h1 h2).symm) (Struck.never oc 0) (Struck.never fc 0) g2 g1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := T.1.1 h 0
    simp only [Finset.sum_pair hyz, ite_true, hyz.symm, ite_false, hy, hz] at this
    norm_num at this
    linarith
  · have := T'.2 h
    simp only [Finset.sum_pair hyz, ite_true, hyz.symm, ite_false, hy, hz] at this
    norm_num at this
    linarith

theorem act_over_ban {act ban : C.State → W.Being → ℝ} (hne : C.states.Nonempty) (hc : c ∉ G)
    (same : ∀ s b, b ≠ c → b ∉ G → act s b = ban s b) {l e : ℝ} (he : 0 ≤ e) (lb : ∀ s, ban s c = l) (la : ∀ s, act s c = l - e)
    {h g : W.Being → ℝ} (hg : ∀ i ∈ G, 0 ≤ g i) (hb : ∀ i ∈ G, ∀ s, ban s i = h i) (ha : ∀ i ∈ G, ∀ s, act s i = h i + g i)
    (low : ∀ i ∈ G, h i ≤ l - e) (counted : C.chance c * e ≤ ∑ i ∈ G, C.chance i * (min (h i + g i) l - h i)) :
    PrefersP C act ban := by
  classical
  refine BareAtLeast.prefersP_mono (u := fun s b => if b ∈ G then min (act s b) l else act s b) (v := ban) ?_
    (fun s b => by split_ifs; exacts [min_le_left _ _, le_rfl]) fun _ _ => le_rfl
  have := (one_pays_iff (C := C) (c := c) (G := G) (f := fun s b => if b ∈ G then min (act s b) l else act s b) (o := ban)
    (P := l) (x := e) (D := e) (r := 0) (b := fun i => min (h i + g i) l) (h := fun i => min (h i + g i) l - h i) (q' := fun _ => 0)
    (q := fun _ => 1) hne hc (fun s b h1 h2 => by rw [ite_eq_right h2]; exact same s b h1 h2) he le_rfl le_rfl zero_le_one
    (Struck.never (fun s => by rw [ite_eq_right hc]; exact la s) _) lb
    (fun i hi => sub_nonneg.2 (le_min (by linarith [hg i hi]) (by linarith [low i hi]))) (fun _ _ => zero_le_one)
    (fun i hi => Struck.never (fun s => by rw [ite_eq_left hi, ha i hi]) _)
    (fun i hi => Struck.surely (fun s => by rw [hb i hi, sub_sub_cancel]) _) (fun i _ => min_le_right _ _)
    fun i hi => by rw [sub_sub_cancel]; exact low i hi).1.2
  exact this (by simpa using counted)

theorem act_over_ban_outcomes {act ban : C.State → W.Being → ℝ} {L : Finset W.Being} (hLG : Disjoint L G)
    (same : ∀ s b, b ∉ L → b ∉ G → act s b = ban s b) (loses : ∀ j ∈ L, ∀ s, act s j ≤ ban s j) (gains : ∀ i ∈ G, ∀ s, ban s i ≤ act s i)
    (low : ∀ i ∈ G, ∀ j ∈ L, ∀ s s', ban s i ≤ act s' j) {m : ℝ} (lowest : ∀ j ∈ L, ∀ s, m ≤ ban s j) (attained : ∃ j ∈ L, ∃ s, ban s j = m) :
    (∑ x ∈ C.states ×ˢ L, C.prob x.1 * C.chance x.2 * (ban x.1 x.2 - act x.1 x.2) ≤
        ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (act x.1 x.2) m - ban x.1 x.2) → PrefersP C act ban) ∧
      (∑ x ∈ C.states ×ˢ L, C.prob x.1 * C.chance x.2 * (ban x.1 x.2 - act x.1 x.2) <
        ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (act x.1 x.2) m - ban x.1 x.2) → SuperiorP C act ban) := by
  classical
  obtain ⟨j₀, hj₀, s₀, hm⟩ := attained
  have ho : ∀ s b, b ∉ L ∪ G → act s b = ban s b := fun s b hb' => by
    rw [Finset.mem_union, not_or] at hb'; exact same s b hb'.1 hb'.2
  have hdis : Disjoint (C.states ×ˢ L) (C.states ×ˢ G) := Finset.disjoint_product.2 (Or.inr hLG)
  have split : C.states ×ˢ (L ∪ G) = C.states ×ˢ L ∪ C.states ×ˢ G := Finset.product_union

  obtain ⟨x₁, hx₁, hmin⟩ := Finset.exists_min_image (C.states ×ˢ L) (fun x => act x.1 x.2)
    ⟨(s₀, j₀), Finset.mem_product.2 ⟨C.mem_states s₀, hj₀⟩⟩
  have hx₁' := (Finset.mem_product.1 hx₁).2
  have hhm : ∀ x ∈ C.states ×ˢ G, ban x.1 x.2 ≤ min (act x.1 x.2) m := fun x hx =>
    le_min (gains _ (Finset.mem_product.1 hx).2 _) (hm ▸ (low _ (Finset.mem_product.1 hx).2 j₀ hj₀ x.1 s₀).trans (loses j₀ hj₀ s₀))
  have up : ∀ k, ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (min (act x.1 x.2) m) k - min (ban x.1 x.2) k) ≤
      ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (act x.1 x.2) k - min (ban x.1 x.2) k) := fun k => Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_min_right k (min_le_left _ _)) _) (C.weight_pos x.1 x.2).le
  have pref : ∑ x ∈ C.states ×ˢ L, C.prob x.1 * C.chance x.2 * (ban x.1 x.2 - act x.1 x.2) ≤
      ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (act x.1 x.2) m - ban x.1 x.2) → PrefersP C act ban := by
    intro ht
    rw [BareAnyTwo.prefersP_iff_caps ho]
    intro k
    rw [split, Finset.sum_union hdis, Finset.sum_union hdis]
    have l1 : LossShare (act x₁.1 x₁.2) m k
        (∑ x ∈ C.states ×ˢ L, C.prob x.1 * C.chance x.2 * (min (ban x.1 x.2) k - min (act x.1 x.2) k))
        (∑ x ∈ C.states ×ˢ L, C.prob x.1 * C.chance x.2 * (ban x.1 x.2 - act x.1 x.2)) := LossShare.sum fun x hx => by
      have hj := (Finset.mem_product.1 hx).2
      have := (loss_place (m := act x₁.1 x₁.2) (M := m) (y := ban x.1 x.2) (x := ban x.1 x.2 - act x.1 x.2) k
        (sub_nonneg.2 (loses _ hj _)) (lowest _ hj _) (by rw [sub_sub_cancel]; exact hmin x hx)).smul (C.weight_pos x.1 x.2).le
      rwa [sub_sub_cancel] at this
    have l2 : GainShare (act x₁.1 x₁.2) m k
        (∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (min (act x.1 x.2) m) k - min (ban x.1 x.2) k))
        (∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (act x.1 x.2) m - ban x.1 x.2)) := GainShare.sum fun x hx => by
      have := (gain_place (m := act x₁.1 x₁.2) (M := m) (y := min (act x.1 x.2) m) (x := min (act x.1 x.2) m - ban x.1 x.2) k
        (sub_nonneg.2 (hhm x hx)) (min_le_right _ _)
        (by rw [sub_sub_cancel]; exact low _ (Finset.mem_product.1 hx).2 _ hx₁' _ _)).smul (C.weight_pos x.1 x.2).le
      rwa [sub_sub_cancel] at this
    have b := (balance l1 l2 ht).trans (up k)
    simp only [mul_sub, Finset.sum_sub_distrib] at b
    linarith
  refine ⟨pref, fun hlt => (HijackedVehicles.superior_iff ho).2 ⟨pref hlt.le, fun h' => ?_⟩⟩
  have := BareAnyTwo.net_nonneg_of_prefersP (fun s b hb' => (ho s b hb').symm) h'
  unfold BareAnyTwo.net at this
  rw [split, Finset.sum_union hdis] at this
  have up' : ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (min (act x.1 x.2) m - ban x.1 x.2) ≤
      ∑ x ∈ C.states ×ˢ G, C.prob x.1 * C.chance x.2 * (act x.1 x.2 - ban x.1 x.2) := Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left _ _) _) (C.weight_pos x.1 x.2).le
  simp only [mul_sub, Finset.sum_sub_distrib] at this up' hlt
  linarith

theorem ban_over_act {act ban : C.State → W.Being → ℝ} (hne : C.states.Nonempty) (hc : c ∉ G)
    (same : ∀ s b, b ≠ c → b ∉ G → act s b = ban s b) {l e m : ℝ} (lb : ∀ s, ban s c = l) (la : ∀ s, act s c = l - e)
    {h g : W.Being → ℝ} (hg : ∀ i ∈ G, 0 ≤ g i) (hb : ∀ i ∈ G, ∀ s, ban s i = h i) (ha : ∀ i ∈ G, ∀ s, act s i = h i + g i)
    (high : ∀ i ∈ G, l - e ≤ h i) (lowest : ∀ i ∈ G, m ≤ h i + g i)
    (counted : ∑ i ∈ G, C.chance i * g i ≤ C.chance c * (min l m - (l - e))) : PrefersP C ban act := by
  classical
  have hD : 0 ≤ min l m - (l - e) := by
    have h0 : 0 ≤ C.chance c * (min l m - (l - e)) :=
      (Finset.sum_nonneg fun i hi => mul_nonneg (C.chance_pos i).le (hg i hi)).trans counted
    exact nonneg_of_mul_nonneg_right h0 (C.chance_pos c)
  refine BareAtLeast.prefersP_mono (u := fun s b => if b = c then min l m else ban s b) (v := act) ?_
    (fun s b => by split_ifs with e1; exacts [by rw [e1, lb]; exact min_le_left _ _, le_rfl]) fun _ _ => le_rfl
  have ne : ∀ i ∈ G, i ≠ c := fun i hi e1 => hc (e1 ▸ hi)
  have := (one_spared_iff (C := C) (c := c) (G := G) (f := fun s b => if b = c then min l m else ban s b) (o := act) (a := min l m)
    (D := min l m - (l - e)) (b := fun i => h i + g i) (h := g) (q' := fun _ => 0) (q := fun _ => 1) hne hc
    (fun s b h1 h2 => by rw [ite_eq_right h1]; exact (same s b h1 h2).symm) hD (fun s => by rw [ite_eq_left rfl])
    (fun s => by rw [la, sub_sub_cancel]) hg (fun _ _ => zero_le_one)
    (fun i hi => Struck.surely (fun s => by rw [ite_eq_right (ne i hi), hb i hi]; ring) _)
    (fun i hi => Struck.never (ha i hi) _) (fun i hi => (min_le_right _ _).trans (lowest i hi))
    fun i hi => by rw [sub_sub_cancel]; linarith [high i hi]).1.2
  exact this (by simpa using counted)

theorem amounts_of_levels {rescue ban : C.State → W.Being → ℝ} (hne : C.states.Nonempty) (hc : c ∉ G)
    (same : ∀ s b, b ≠ c → b ∉ G → rescue s b = ban s b) {z D : ℝ} (r1 : ∀ s, rescue s c = z - D) (b1 : ∀ s, ban s c = z)
    {a x : W.Being → ℝ} (hx : ∀ i ∈ G, 0 ≤ x i) (r2 : ∀ i ∈ G, ∀ s, rescue s i = a i) (b2 : ∀ i ∈ G, ∀ s, ban s i = a i - x i)
    (weight : ∀ i ∈ G, C.chance c ≤ C.chance i) (levels : PrefersP C rescue ban) {m : ℝ} (hm : 0 ≤ m) :
    C.chance c * min D m ≤ ∑ i ∈ G, C.chance i * min (x i) m := by
  have hp := C.chance_pos c
  by_cases h : ∃ i ∈ G, m ≤ x i
  · obtain ⟨i, hi, hi'⟩ := h
    calc C.chance c * min D m ≤ C.chance c * m := mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le
      _ ≤ C.chance i * m := mul_le_mul_of_nonneg_right (weight i hi) hm
      _ = C.chance i * min (x i) m := by rw [min_eq_right hi']
      _ ≤ _ := Finset.single_le_sum (f := fun i => C.chance i * min (x i) m)
        (fun j hj => mul_nonneg (C.chance_pos j).le (le_min (hx j hj) hm)) hi
  · push Not at h
    have T := (table_iff hne hc same (Struck.never r1 0) (Struck.never b1 0) (fun i hi => Struck.never (r2 i hi) 0)
      fun i hi => Struck.never (b2 i hi) 0).2 levels
    simp only [zero_mul, sub_zero, one_mul, zero_add, mul_sub, Finset.sum_sub_distrib] at T
    calc C.chance c * min D m ≤ C.chance c * D := mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le
      _ ≤ ∑ i ∈ G, C.chance i * x i := by linarith
      _ = _ := Finset.sum_congr rfl fun i hi => by rw [min_eq_left (h i hi).le]

theorem amounts_smaller_weight {rescue ban : C.State → W.Being → ℝ} (hne : C.states.Nonempty) {y : W.Being} (hcy : c ≠ y)
    (hw : C.chance c = 2 * C.chance y) (same : ∀ s b, b ≠ c → b ≠ y → rescue s b = ban s b) (r1 : ∀ s, rescue s c = 8)
    (b1 : ∀ s, ban s c = 10) (r2 : ∀ s, rescue s y = 10) (b2 : ∀ s, ban s y = 6) :
    PrefersP C rescue ban ∧ C.chance y * min 4 1 < C.chance c * min 2 1 := by
  have hp := C.chance_pos y
  refine ⟨?_, by rw [hw]; norm_num; linarith⟩
  have := (one_pays_iff (C := C) (c := c) (G := {y}) (f := rescue) (o := ban) (P := 10) (x := 2) (D := 2) (r := 0) (b := fun _ => 10)
    (h := fun _ => 4) (q' := fun _ => 0) (q := fun _ => 1) hne (by simpa using hcy) (fun s b h1 h2 => same s b h1 (by simpa using h2))
    (by norm_num) le_rfl le_rfl zero_le_one (Struck.never (fun s => by rw [r1]; norm_num) _) b1 (by simp) (by simp)
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact Struck.never r2 _)
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact Struck.surely (fun s => by rw [b2]; norm_num) _) (by simp)
    (fun _ _ => by norm_num)).1.2
  refine this ?_
  rw [Finset.sum_singleton, hw]; norm_num; linarith

section Numbers

open InfoGuarantee Worlds.Space4

noncomputable abbrev drawn (n : ℕ) [NeZero n] (w : Bool → Fin n → B4 → ℝ) : Contract sw :=
  natC (Fin n) (fun _ => 1) (fun _ => one_pos) Bool Set.univ w

theorem drawn_struck {n : ℕ} [NeZero n] {w : Bool → Fin n → B4 → ℝ} {l : Bool} {b : B4} {lo hi p : ℝ} (A : Finset (Fin n))
    (h1 : ∀ ω ∈ A, w l ω b = lo) (h2 : ∀ ω, ω ∉ A → w l ω b = hi) (hp : (A.card : ℝ) = p * n) :
    Struck (drawn n w) ((drawn n w).welfare l) b lo hi p := by
  refine ⟨(Finset.univ : Finset (Fin 4)) ×ˢ A, fun s _ => Finset.mem_univ _, fun s hs => h1 s.2 (Finset.mem_product.1 hs).2,
    fun s hs => h2 s.2 fun h => hs (Finset.mem_product.2 ⟨Finset.mem_univ _, h⟩), ?_⟩
  change ∑ s ∈ (Finset.univ : Finset (Fin 4)) ×ˢ A, (1 : ℝ) = p * ∑ s : Fin 4 × Fin n, (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
  push_cast
  rw [hp]; ring

theorem drawn_nonempty {n : ℕ} [NeZero n] {w : Bool → Fin n → B4 → ℝ} : (drawn n w).states.Nonempty := ⟨((0 : Fin 4), (0 : Fin n)), Finset.mem_univ _⟩

noncomputable def wCapture : Bool → Fin 2 → B4 → ℝ := fun l ω b =>
  if b = 0 then (if l then 10 else 0) else if l = true ∧ ω = 0 then 0 else 5

theorem capture_contract : let C := drawn 2 wCapture; ¬ C.Prefers true false ∧ ¬ C.Prefers false true := by
  refine capture_guards_lower (C := drawn 2 wCapture) (c := (0 : Fin 4)) (G := ({1, 2, 3} : Finset (Fin 4)))
    (f := (drawn 2 wCapture).welfare true) (o := (drawn 2 wCapture).welfare false) drawn_nonempty (by decide) ?_ (by decide)
    (fun _ _ => rfl) (fun s => ?_) (fun s => ?_) (fun i hi => ?_) fun i hi s => ?_
  · intro s b h1 h2
    exfalso
    revert h1 h2
    revert b
    change ∀ b : Fin 4, b ≠ 0 → b ∉ ({1, 2, 3} : Finset (Fin 4)) → False
    decide
  · change wCapture true s.2 0 = 10; simp [wCapture]
  · change wCapture false s.2 0 = 0; simp [wCapture]
  · have h0 : i ≠ (0 : Fin 4) := by rintro rfl; revert hi; decide
    refine drawn_struck {0} (fun ω hω => ?_) (fun ω hω => ?_) (by norm_num)
    · rw [Finset.mem_singleton.1 hω]; simp [wCapture, h0]
    · have : ω ≠ 0 := by simpa using hω
      simp [wCapture, h0, this]
  · have h0 : i ≠ (0 : Fin 4) := by rintro rfl; revert hi; decide
    change wCapture false s.2 i = 5; simp [wCapture, h0]

noncomputable def wSuspend : Bool → Fin 4 → B4 → ℝ := fun l ω b =>
  if b = 0 then (if l then 3 else 4) else if b = 1 then (if l then 4 else if ω = 0 then 4 else 0)
    else if b = 2 then (if l then (if ω = 0 ∨ ω = 1 then -1 else 0) else 0) else 5

theorem suspension_contract : let C := drawn 4 wSuspend; ¬ C.Prefers true false ∧ ¬ C.Prefers false true := by
  refine suspension_others_worse (C := drawn 4 wSuspend) (c := (0 : Fin 4)) (y := (1 : Fin 4)) (z := (2 : Fin 4))
    (f := (drawn 4 wSuspend).welfare true) (o := (drawn 4 wSuspend).welfare false) drawn_nonempty (by decide) (by decide) (by decide)
    rfl rfl (fun s b h1 h2 h3 => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) ?_ ?_ fun s => ?_
  · change wSuspend true s.2 b = wSuspend false s.2 b; simp [wSuspend, h1, h2, h3]
  · change wSuspend true s.2 0 = 3; simp [wSuspend]
  · change wSuspend false s.2 0 = 4; simp [wSuspend]
  · change wSuspend true s.2 1 = 4; simp [wSuspend]
  · refine drawn_struck {1, 2, 3} (fun ω hω => ?_) (fun ω hω => ?_) (by norm_num)
    · have : ω ≠ 0 := by rintro rfl; revert hω; decide
      simp [wSuspend, this]
    · have : ω = 0 := by revert hω; revert ω; decide
      simp [wSuspend, this]
  · refine drawn_struck {0, 1} (fun ω hω => ?_) (fun ω hω => ?_) (by norm_num)
    · have : ω = 0 ∨ ω = 1 := by simpa using hω
      simp only [wSuspend]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left this]; simp
    · have : ¬ (ω = 0 ∨ ω = 1) := by simpa using hω
      simp only [wSuspend]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right this]; simp
  · change wSuspend false s.2 2 = 0
    simp only [wSuspend]
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp

noncomputable def wAct : Bool → Fin 1 → B4 → ℝ := fun l _ =>
  if l then ![-3, 3, -2, -2] else ![2, 0, -3, -3]

theorem ban_highest_false : (min 2 3 - (-3 : ℝ) = 3 + 1 + 1) ∧ let C := drawn 1 wAct; ¬ C.Prefers false true := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := (BareAnyTwo.prefersP_iff_caps (C := drawn 1 wAct) (S := (Finset.univ : Finset (Fin 4))) (u := (drawn 1 wAct).welfare false)
    (v := (drawn 1 wAct).welfare true) fun s b hb => absurd (Finset.mem_univ _) hb).1 h (-2)
  change ∑ i ∈ (Finset.univ : Finset (Fin 4 × Fin 1)) ×ˢ (Finset.univ : Finset (Fin 4)), (1 : ℝ) * 1 * min (wAct true i.1.2 i.2) (-2) ≤
    ∑ i ∈ (Finset.univ : Finset (Fin 4 × Fin 1)) ×ˢ (Finset.univ : Finset (Fin 4)), (1 : ℝ) * 1 * min (wAct false i.1.2 i.2) (-2) at this
  simp only [Finset.sum_product, Fin.sum_univ_four, Finset.sum_const, wAct] at this
  norm_num [Fintype.card_prod] at this

end Numbers

end Lex.CaptivesAndCapture
