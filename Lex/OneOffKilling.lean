import Lex.KillingRegime

open Finset Set

namespace Lex.OneOffKilling

open KillingRegime

def lv (n Q D d : ℝ) (φ : ℝ → ℝ) : ℝ := Q * φ (-(D + d)) + (n - Q) * φ (-d)

theorem bv_eq (n P D : ℝ) (φ : ℝ → ℝ) : bv n P D φ = lv n P D 0 φ := by
  simp [bv, lv]

theorem rv_eq (n Q D d L : ℝ) (φ : ℝ → ℝ) : rv n Q 0 D d L φ = lv n Q D d φ := by
  simp [rv, lv]

theorem lv_anti {n Q Q' D d d' : ℝ} (hQ' : 0 ≤ Q') (hQQ : Q' ≤ Q) (hQn : Q ≤ n) (hD : 0 ≤ D) (_hd' : 0 ≤ d')
    (hdd : d' ≤ d) {φ : ℝ → ℝ} (hφ : Chooser φ) : lv n Q D d φ ≤ lv n Q' D d' φ := by
  unfold lv
  have a1 := hφ.1 (neg_le_neg (show D + d' ≤ D + d by linarith))
  have a2 := hφ.1 (neg_le_neg hdd)
  have a3 := hφ.1 (neg_le_neg (show d' ≤ D + d' by linarith))
  have p1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ Q by linarith)
  have p2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ n - Q by linarith)
  have p3 := mul_nonneg (show 0 ≤ Q - Q' by linarith) (show 0 ≤ φ (-d') - φ (-(D + d')) by linarith)
  nlinarith

theorem lv_id (n Q D d : ℝ) : lv n Q D d id = -(Q * D) - n * d := by
  simp only [lv, id]; ring

theorem lv_id_lt {n Q Q' D d d' : ℝ} (hD : 0 < D) (hQQ : Q' ≤ Q) (hdd : d' ≤ d) (hn : 0 ≤ n)
    (h : Q' < Q ∨ (0 < n ∧ d' < d)) : lv n Q D d id < lv n Q' D d' id := by
  rw [lv_id, lv_id]
  rcases h with h | ⟨hn', h⟩
  · nlinarith [mul_le_mul_of_nonneg_left hdd hn, mul_lt_mul_of_pos_right h hD]
  · nlinarith [mul_lt_mul_of_pos_left h hn', mul_le_mul_of_nonneg_right hQQ hD.le]

def LSup (a b : (ℝ → ℝ) → ℝ) : Prop := (∀ φ, Chooser φ → b φ ≤ a φ) ∧ ∃ φ, Chooser φ ∧ b φ < a φ

theorem superior_nodread_iff {n P Q D : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPn : P ≤ n) (hQn : Q ≤ n) :
    LSup (lv n Q D 0) (lv n P D 0) ↔ Q < P := by
  constructor
  · rintro ⟨-, φ, hφ, hlt⟩
    by_contra hc
    push Not at hc
    exact absurd (lv_anti hP hc hQn hD.le le_rfl le_rfl hφ) (not_le.2 hlt)
  · intro h
    exact ⟨fun φ hφ => lv_anti hQ h.le hPn hD.le le_rfl le_rfl hφ, id, chooser_id,
      lv_id_lt hD h.le le_rfl (by linarith) (Or.inl h)⟩

theorem cautious_strict {n P Q D d : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hdD : d ≤ D) :
    lv n Q D d (fun z => min z (-D)) < lv n P D 0 (fun z => min z (-D)) := by
  have h := cautious_prefers_ban (n := n) (P := P) (A := 0) hd hQ (show 0 + d ≤ D by linarith) le_rfl
  rw [rv_eq, bv_eq] at h
  exact h

theorem not_sup_of_dread {n P Q D d : ℝ} (hd : 0 < d) (hQ : 0 < Q) (hdD : d ≤ D) :
    ¬ LSup (lv n Q D d) (lv n P D 0) := fun h =>
  absurd (h.1 _ (chooser_min (-D))) (not_le.2 (cautious_strict hd hQ hdD))

theorem ban_all_iff_noavoid {n P Q D d : ℝ} (hd : 0 < d) (hdD : d < D) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPn : P ≤ n) :
    (∀ φ, Chooser φ → lv n Q D d φ ≤ lv n P D 0 φ) ↔ (P - Q) * D ≤ P * d := by
  set L := (D - d) / 2 with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLd : L + d < D := by rw [hL]; linarith
  have key := ban_all_iff (n := n) (P := P) (Q := Q) (A := 0) hd hL0 hLd hQ hPn
  have e : (∀ φ, Chooser φ → lv n Q D d φ ≤ lv n P D 0 φ) ↔
      (∀ φ, Chooser φ → rv n Q 0 D d L φ ≤ bv n P D φ) := by
    simp only [rv_eq, bv_eq]
  rw [e, key]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h
    refine ⟨by linarith, ?_⟩
    have hDL : 0 < D - L := by linarith
    rcases le_or_gt (P - Q) 0 with h0 | h0
    · nlinarith [mul_nonneg hP hd.le, mul_le_mul_of_nonneg_right h0 hDL.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show D - L ≤ D by linarith) h0.le]

theorem util_iff (n P Q D d : ℝ) : lv n P D 0 id < lv n Q D d id ↔ n * d < (P - Q) * D := by
  rw [lv_id, lv_id]; constructor <;> intro h <;> nlinarith

structure Perm where
  k : ℝ
  t : ℝ
  s : ℝ
  b : ℝ
  k_gt : 1 < k
  t0 : 0 ≤ t
  t1 : t ≤ 1
  s0 : 0 ≤ s
  s1 : s ≤ 1
  b0 : 0 ≤ b

namespace Perm

variable (p : Perm)

def banD : ℝ := p.t * p.k

def permD : ℝ := p.t * ((1 - p.s) * p.k + 1) + (1 - p.t) + p.b

def yield : ℝ := p.t * p.s * p.k - 1 - p.b

def wrongful : ℝ := 1 - p.t * p.s + p.b

theorem yield_eq : p.banD - p.permD = p.yield := by unfold banD permD yield; ring

theorem wrongful_eq : p.wrongful = p.t * (1 - p.s) + (1 - p.t) + p.b := by unfold wrongful; ring

theorem ts_le_one : p.t * p.s ≤ 1 := by nlinarith [p.t0, p.t1, p.s0, p.s1]

theorem ts_nonneg : 0 ≤ p.t * p.s := mul_nonneg p.t0 p.s0

theorem wrongful_nonneg : 0 ≤ p.wrongful := by unfold wrongful; linarith [p.ts_le_one, p.b0]

theorem wrongful_zero_iff : p.wrongful = 0 ↔ p.t * p.s = 1 ∧ p.b = 0 := by
  unfold wrongful
  constructor
  · intro h; have := p.ts_le_one; have := p.b0; constructor <;> linarith
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

theorem permD_ge_one : 1 ≤ p.permD := by
  unfold permD
  have := mul_nonneg p.t0 (mul_nonneg (by linarith [p.s1] : 0 ≤ 1 - p.s) (by linarith [p.k_gt] : 0 ≤ p.k))
  nlinarith [p.b0]

theorem banD_nonneg : 0 ≤ p.banD := mul_nonneg p.t0 (by linarith [p.k_gt])

theorem yield_pos_iff : 0 < p.yield ↔ (1 + p.b) / p.k < p.t * p.s := by
  have hk : 0 < p.k := by linarith [p.k_gt]
  rw [div_lt_iff₀ hk]; unfold yield; constructor <;> intro h <;> linarith

theorem yield_nonpos_iff : p.yield ≤ 0 ↔ p.t * p.s ≤ (1 + p.b) / p.k := by
  have hk : 0 < p.k := by linarith [p.k_gt]
  rw [le_div_iff₀ hk]; unfold yield; constructor <;> intro h <;> linarith

theorem step6_iff_ts {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ) :
    δ * p.wrongful < p.yield * D ↔ (1 + p.b) * (D + δ) / (p.k * D + δ) < p.t * p.s := by
  have hk : 0 < p.k * D + δ := by nlinarith [p.k_gt]
  rw [div_lt_iff₀ hk]; unfold wrongful yield; constructor <;> intro h <;> linarith

end Perm

structure Pop where
  n : ℝ
  N : ℝ
  a : ℝ
  δ : ℝ
  D : ℝ
  n_pos : 0 < n
  N_pos : 0 < N
  a0 : 0 ≤ a
  δ0 : 0 ≤ δ
  D_pos : 0 < D

namespace Pop

variable (W : Pop) (p : Perm)

def P : ℝ := W.N * p.banD

def Q : ℝ := W.N * p.permD + W.a

noncomputable def d : ℝ := W.δ * (W.N * p.wrongful / W.n)

def Fits : Prop := W.Q p ≤ W.n ∧ W.P p ≤ W.n ∧ W.d p < W.D

theorem P_nonneg : 0 ≤ W.P p := mul_nonneg W.N_pos.le p.banD_nonneg
theorem Q_pos : 0 < W.Q p := by
  unfold Q; have := p.permD_ge_one; have := W.N_pos; have := W.a0; nlinarith
theorem d_nonneg : 0 ≤ W.d p := by
  unfold d; exact mul_nonneg W.δ0 (div_nonneg (mul_nonneg W.N_pos.le p.wrongful_nonneg) W.n_pos.le)

theorem net_eq : W.P p - W.Q p = W.N * p.yield - W.a := by
  unfold P Q; rw [← p.yield_eq]; ring

theorem d_pos_iff (hδ : 0 < W.δ) : 0 < W.d p ↔ 0 < p.wrongful := by
  unfold d
  constructor
  · intro h
    by_contra hc
    have hw : p.wrongful = 0 := le_antisymm (not_lt.1 hc) p.wrongful_nonneg
    rw [hw] at h; simp at h
  · intro h; exact mul_pos hδ (div_pos (mul_pos W.N_pos h) W.n_pos)

theorem d_zero_of (h : p.wrongful = 0) : W.d p = 0 := by unfold d; rw [h]; simp

theorem perm_superior_iff (hδ : 0 < W.δ) (hF : W.Fits p) :
    LSup (lv W.n (W.Q p) W.D (W.d p)) (lv W.n (W.P p) W.D 0) ↔
      (p.t * p.s = 1 ∧ p.b = 0) ∧ W.a < W.N * p.yield := by
  constructor
  · intro h
    have hw : p.wrongful = 0 := by
      by_contra hc
      have hpos : 0 < p.wrongful := lt_of_le_of_ne p.wrongful_nonneg (Ne.symm hc)
      exact not_sup_of_dread ((W.d_pos_iff p hδ).2 hpos) (W.Q_pos p) hF.2.2.le h
    refine ⟨p.wrongful_zero_iff.1 hw, ?_⟩
    rw [W.d_zero_of p hw] at h
    have := (superior_nodread_iff W.D_pos (W.P_nonneg p) (W.Q_pos p).le hF.2.1 hF.1).1 h
    have := W.net_eq p
    linarith
  · rintro ⟨hc, ha⟩
    have hw : p.wrongful = 0 := p.wrongful_zero_iff.2 hc
    rw [W.d_zero_of p hw]
    refine (superior_nodread_iff W.D_pos (W.P_nonneg p) (W.Q_pos p).le hF.2.1 hF.1).2 ?_
    have := W.net_eq p
    linarith

theorem ban_region_iff (hδ : 0 < W.δ) (hw : 0 < p.wrongful) (hF : W.Fits p) :
    (∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ) ↔
      (W.N * p.yield - W.a) * W.D ≤ W.P p * W.d p := by
  rw [ban_all_iff_noavoid ((W.d_pos_iff p hδ).2 hw) hF.2.2 (W.P_nonneg p) (W.Q_pos p).le hF.2.1, W.net_eq p]

theorem ban_of_yield_nonpos (hy : p.yield ≤ 0) (hF : W.Fits p) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ := by
  intro φ hφ
  have hPQ : W.P p ≤ W.Q p := by
    have := W.net_eq p; have := mul_le_mul_of_nonneg_left hy W.N_pos.le; have := W.a0
    rw [mul_zero] at *; linarith
  exact lv_anti (W.P_nonneg p) hPQ hF.1 W.D_pos.le le_rfl (W.d_nonneg p) hφ

theorem ban_every_dread_iff (hF : W.Fits p) (hδ0 : W.δ = 0) :
    (∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ) ↔ W.N * p.yield ≤ W.a := by
  have hd : W.d p = 0 := by unfold d; rw [hδ0]; ring
  rw [hd]
  constructor
  · intro h
    have h0 := h id chooser_id
    rw [lv_id, lv_id] at h0
    have := W.net_eq p
    nlinarith [W.D_pos]
  · intro h φ hφ
    have hPQ : W.P p ≤ W.Q p := by have := W.net_eq p; linarith
    exact lv_anti (W.P_nonneg p) hPQ hF.1 W.D_pos.le le_rfl le_rfl hφ

theorem step6_iff (ha : W.a = 0) :
    lv W.n (W.P p) W.D 0 id < lv W.n (W.Q p) W.D (W.d p) id ↔
      (1 + p.b) * (W.D + W.δ) / (p.k * W.D + W.δ) < p.t * p.s := by
  rw [util_iff, W.net_eq p, ha, ← p.step6_iff_ts W.D_pos W.δ0]
  have hn := W.n_pos; have hN := W.N_pos
  have e : W.n * W.d p = W.N * (W.δ * p.wrongful) := by unfold d; field_simp
  rw [e, sub_zero, mul_assoc]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hN.le, fun h => mul_lt_mul_of_pos_left h hN⟩

theorem regions (hδ : 0 < W.δ) (ha : W.a = 0) (hF : W.Fits p) :
    (LSup (lv W.n (W.Q p) W.D (W.d p)) (lv W.n (W.P p) W.D 0) ↔ (p.t * p.s = 1 ∧ p.b = 0) ∧ 0 < p.yield) ∧
    (0 < p.wrongful → ((∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ) ↔
      W.N * p.yield * W.D ≤ W.P p * W.d p)) ∧
    (p.t * p.s ≤ (1 + p.b) / p.k → ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ) ∧
    (0 < p.wrongful → ¬ LSup (lv W.n (W.Q p) W.D (W.d p)) (lv W.n (W.P p) W.D 0)) ∧
    (lv W.n (W.P p) W.D 0 id < lv W.n (W.Q p) W.D (W.d p) id ↔
      (1 + p.b) * (W.D + W.δ) / (p.k * W.D + W.δ) < p.t * p.s) := by
  refine ⟨?_, fun hw => ?_, fun h => W.ban_of_yield_nonpos p (p.yield_nonpos_iff.2 h) hF, fun hw =>
    not_sup_of_dread ((W.d_pos_iff p hδ).2 hw) (W.Q_pos p) hF.2.2.le, W.step6_iff p ha⟩
  · rw [W.perm_superior_iff p hδ hF, ha]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_left hc W.N_pos.le]
    · rintro ⟨h1, h2⟩; exact ⟨h1, mul_pos W.N_pos h2⟩
  · rw [W.ban_region_iff p hδ hw hF, ha, sub_zero]

end Pop

theorem ban_on_range_iff {k b lo hi : ℝ} (hk : 0 < k) (hlh : lo ≤ hi) :
    (∀ x ∈ Icc lo hi, x * k - 1 - b ≤ 0) ↔ hi ≤ (1 + b) / k := by
  have key := Chooser.affine_nonpos_Icc (α := -1 - b) (β := k) hlh
  have e : ∀ x : ℝ, x * k - 1 - b ≤ 0 ↔ -1 - b + k * x ≤ 0 := fun x => by
    constructor <;> intro h <;> linarith
  simp only [e]
  rw [key, le_div_iff₀ hk]
  constructor
  · rintro ⟨-, h2⟩; linarith
  · intro h; exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hlh hk.le], by linarith⟩

theorem perm_on_range_iff {k b D δ lo hi : ℝ} (hk : 1 < k) (hD : 0 < D) (hδ : 0 ≤ δ) (hlh : lo ≤ hi) :
    (∀ x ∈ Icc lo hi, δ * (1 - x + b) < (x * k - 1 - b) * D) ↔ (1 + b) * (D + δ) / (k * D + δ) < lo := by
  have hβ : 0 < k * D + δ := by nlinarith
  have key := Chooser.affine_pos_Icc (α := -((1 + b) * (D + δ))) (β := k * D + δ) hlh
  have e : ∀ x : ℝ, δ * (1 - x + b) < (x * k - 1 - b) * D ↔ 0 < -((1 + b) * (D + δ)) + (k * D + δ) * x :=
    fun x => by constructor <;> intro h <;> linarith
  simp only [e]
  rw [key, div_lt_iff₀ hβ]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h; exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left hlh hβ.le]⟩

theorem perm_every_dread_iff (p : Perm) {D : ℝ} (hD : 0 < D) :
    (∀ δ : ℝ, 0 ≤ δ → δ * p.wrongful < p.yield * D) ↔ p.wrongful = 0 ∧ 0 < p.yield := by
  constructor
  · intro h
    have h0 := h 0 le_rfl
    simp only [zero_mul] at h0
    have hy : 0 < p.yield := by
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hD.le]
    refine ⟨?_, hy⟩
    by_contra hc
    have hw : 0 < p.wrongful := lt_of_le_of_ne p.wrongful_nonneg (Ne.symm hc)
    have h1 := h (p.yield * D / p.wrongful) (div_nonneg (mul_nonneg hy.le hD.le) hw.le)
    have e : p.yield * D / p.wrongful * p.wrongful = p.yield * D := by field_simp
    rw [e] at h1
    exact lt_irrefl _ h1
  · rintro ⟨hw, hy⟩ δ _
    rw [hw, mul_zero]; exact mul_pos hy hD

structure Exc extends Perm where
  rT : ℝ
  rF : ℝ
  rT0 : 0 ≤ rT
  rT1 : rT ≤ 1
  rF0 : 0 ≤ rF
  rF1 : rF ≤ 1

namespace Exc

variable (e : Exc)

def excD : ℝ := e.t * (e.rT * e.k + (1 - e.rT) * ((1 - e.s) * e.k + 1)) + ((1 - e.t) + e.b) * (1 - e.rF)

def wE : ℝ := e.t * (1 - e.rT) * (1 - e.s) + ((1 - e.t) + e.b) * (1 - e.rF)

theorem exc_sub_perm : e.excD - e.permD = e.t * e.rT * (e.s * e.k - 1) - ((1 - e.t) + e.b) * e.rF := by
  unfold excD Perm.permD; ring

theorem wE_le_w : e.wE ≤ e.wrongful := by
  rw [Perm.wrongful_eq]; unfold wE
  have h1 : 0 ≤ e.t * e.rT * (1 - e.s) := mul_nonneg (mul_nonneg e.t0 e.rT0) (by linarith [e.s1])
  have h2 : 0 ≤ ((1 - e.t) + e.b) * e.rF := mul_nonneg (by linarith [e.t1, e.b0]) e.rF0
  nlinarith

theorem wE_nonneg : 0 ≤ e.wE := by
  unfold wE
  have := mul_nonneg (mul_nonneg e.t0 (by linarith [e.rT1] : 0 ≤ 1 - e.rT)) (by linarith [e.s1] : 0 ≤ 1 - e.s)
  have := mul_nonneg (by linarith [e.t1, e.b0] : 0 ≤ (1 - e.t) + e.b) (by linarith [e.rF1] : 0 ≤ 1 - e.rF)
  linarith

theorem excD_nonneg : 0 ≤ e.excD := by
  unfold excD
  have hk := e.k_gt
  have h1 := mul_nonneg e.rT0 (by linarith : 0 ≤ e.k)
  have h2 := mul_nonneg (by linarith [e.rT1] : 0 ≤ 1 - e.rT)
    (add_nonneg (mul_nonneg (by linarith [e.s1] : 0 ≤ 1 - e.s) (by linarith : 0 ≤ e.k)) zero_le_one)
  have h3 := mul_nonneg (by linarith [e.t1, e.b0] : 0 ≤ (1 - e.t) + e.b) (by linarith [e.rF1] : 0 ≤ 1 - e.rF)
  exact add_nonneg (mul_nonneg e.t0 (add_nonneg h1 h2)) h3

theorem excuse_weak {n N δ D : ℝ} (hN : 0 < N) (hn : 0 < n) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hres : e.t * e.rT * (e.s * e.k - 1) ≤ ((1 - e.t) + e.b) * e.rF) (hQn : N * e.permD ≤ n) :
    ∀ φ, Chooser φ → lv n (N * e.permD) D (δ * (N * e.wrongful / n)) φ ≤
      lv n (N * e.excD) D (δ * (N * e.wE / n)) φ := by
  intro φ hφ
  have hle : e.excD ≤ e.permD := by have := e.exc_sub_perm; linarith
  refine lv_anti (mul_nonneg hN.le e.excD_nonneg) (mul_le_mul_of_nonneg_left hle hN.le) hQn hD
    (mul_nonneg hδ (div_nonneg (mul_nonneg hN.le e.wE_nonneg) hn.le)) ?_ hφ
  have h1 : N * e.wE ≤ N * e.wrongful := mul_le_mul_of_nonneg_left e.wE_le_w hN.le
  have h2 : N * e.wE / n ≤ N * e.wrongful / n := div_le_div_of_nonneg_right h1 hn.le
  exact mul_le_mul_of_nonneg_left h2 hδ

theorem perm_over_excuse_certain {n N δ D : ℝ} (hN : 0 < N) (hD : 0 < D) (ht : e.t = 1) (hs : e.s = 1)
    (hb : e.b = 0) (hQn : N * e.excD ≤ n) :
    (∀ φ, Chooser φ → lv n (N * e.excD) D (δ * (N * e.wE / n)) φ ≤
      lv n (N * e.permD) D (δ * (N * e.wrongful / n)) φ) ∧
    (0 < e.rT → lv n (N * e.excD) D (δ * (N * e.wE / n)) id <
      lv n (N * e.permD) D (δ * (N * e.wrongful / n)) id) := by
  have hw : e.wrongful = 0 := e.wrongful_zero_iff.2 ⟨by rw [ht, hs]; ring, hb⟩
  have hwE : e.wE = 0 := by unfold wE; rw [ht, hs, hb]; ring
  have hdiff : e.excD - e.permD = e.rT * (e.k - 1) := by rw [e.exc_sub_perm, ht, hs, hb]; ring
  have hk := e.k_gt
  have hk1 : 0 ≤ e.rT * (e.k - 1) := mul_nonneg e.rT0 (by linarith)
  have hle : e.permD ≤ e.excD := by linarith
  have hP0 : 0 ≤ e.permD := by linarith [e.permD_ge_one]
  rw [hw, hwE]
  simp only [mul_zero, zero_div]
  refine ⟨fun φ hφ => lv_anti (mul_nonneg hN.le hP0) (mul_le_mul_of_nonneg_left hle hN.le) hQn hD.le le_rfl
    le_rfl hφ, fun hr => ?_⟩
  have hlt : e.permD < e.excD := by have := mul_pos hr (show 0 < e.k - 1 by linarith); linarith
  exact lv_id_lt hD (mul_le_mul_of_nonneg_left hle hN.le) le_rfl
    (le_trans (mul_nonneg hN.le hP0) (le_trans (mul_le_mul_of_nonneg_left hle hN.le) hQn))
    (Or.inl (mul_lt_mul_of_pos_left hlt hN))

end Exc

open Contract hiding VPrefers VSuperior VeiledProtects exists_veiledProtects negS not_vSuperior_of_eq vSuperior_asymm
  vSuperior_irrefl vSuperior_trans veiled_pair
open Step1Veiled
open Suffering hiding chooser_shift superior_iff_val sval svalue_eq vSuperior_iff_superior vSuperior_iff_sval
  veiledProtects_of_justified

theorem certain_contract (D g : ℝ) (hD : 1 < D) (hg : 0 ≤ g) (I : Institutions (contract (trolleyKR D g hD hg).spec))
    (t : ℝ) :
    (contract (trolleyKR D g hD hg).spec).Superior true false ∧
      {l | (contract (trolleyKR D g hD hg).spec).Justified l} = ({true} : Set Bool) ∧
      (contract (trolleyKR D g hD hg).spec).Cascade I t = {true} ∧
      CascadeV (contract (trolleyKR D g hD hg).spec) (StepOrder.instOf (trolleyKR D g hD hg).spec) t = {true} :=
  trolley D g hD hg I t

theorem nosaving_contract (M : KR) (hd : 0 < M.d) (hSX : M.S ≤ M.X) (I : Institutions (contract M.spec)) (t : ℝ) :
    {l | (contract M.spec).Justified l} = ({false} : Set Bool) ∧
      (contract M.spec).Cascade I t = {false} ∧ CascadeV (contract M.spec) (StepOrder.instOf M.spec) t = {false} :=
  M.ban_region hd (M.ban_of_no_net_saving hd hSX) I t

end Lex.OneOffKilling
