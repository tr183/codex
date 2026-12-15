import Lex.Step1Veiled

open Finset Filter Set

namespace Lex.KillingRegime

open Contract hiding VPrefers VSuperior VeiledProtects exists_veiledProtects negS not_vSuperior_of_eq vSuperior_asymm vSuperior_irrefl
  vSuperior_trans veiled_pair
open Step1Veiled

theorem three_point {φ : ℝ → ℝ} (hφ : Chooser φ) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z - y) * (φ (-x) - φ (-y)) ≤ (y - x) * (φ (-y) - φ (-z)) := by
  have := Chooser.secant_le' hφ (x₁ := -z) (y₁ := -y) (x₂ := -y) (y₂ := -x) (by linarith) (by linarith)
    (by linarith) (by linarith)
  linarith

def bv (n P D : ℝ) (φ : ℝ → ℝ) : ℝ := P * φ (-D) + (n - P) * φ 0

def rv (n Q A D d L : ℝ) (φ : ℝ → ℝ) : ℝ := Q * φ (-(D + d)) + A * φ (-(L + d)) + (n - Q - A) * φ (-d)

def rvS (n Q A D d L : ℝ) (φ : ℝ → ℝ) : ℝ := Q * φ (-D) + A * φ (-(L + d)) + (n - Q - A) * φ (-d)

section Lotteries

variable {n P Q A D d L : ℝ}

theorem thr_dread (hdD : d ≤ D) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    rv n Q A D d L (fun z => min z (-d)) ≤ bv n P D (fun z => min z (-d)) ↔ (P - Q) * D ≤ P * d + A * L := by
  unfold rv bv
  beta_reduce
  have m1 : min (-(D + d)) (-d) = -(D + d) := min_eq_left (by linarith)
  have m2 : min (-(L + d)) (-d) = -(L + d) := min_eq_left (by linarith)
  have m3 : min (0 : ℝ) (-d) = -d := min_eq_right (by linarith)
  have m4 : min (-D) (-d) = -D := min_eq_left (by linarith)
  rw [m1, m2, m3, m4, min_self]
  constructor <;> intro h <;> nlinarith

theorem thr_avoid (hLd : L + d ≤ D) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    rv n Q A D d L (fun z => min z (-(L + d))) ≤ bv n P D (fun z => min z (-(L + d))) ↔
      (P - Q) * (D - L) ≤ P * d := by
  unfold rv bv
  beta_reduce
  have m1 : min (-(D + d)) (-(L + d)) = -(D + d) := min_eq_left (by linarith)
  have m2 : min (-d) (-(L + d)) = -(L + d) := min_eq_right (by linarith)
  have m3 : min (0 : ℝ) (-(L + d)) = -(L + d) := min_eq_right (by linarith)
  have m4 : min (-D) (-(L + d)) = -D := min_eq_left (by linarith)
  rw [m1, m2, m3, m4, min_self]
  constructor <;> intro h <;> nlinarith

theorem cautious_prefers_ban (hd : 0 < d) (hQ : 0 < Q) (hLd : L + d ≤ D) (hL : 0 ≤ L) :
    rv n Q A D d L (fun z => min z (-D)) < bv n P D (fun z => min z (-D)) := by
  unfold rv bv
  beta_reduce
  have hD : 0 < D := by linarith
  have m1 : min (-(D + d)) (-D) = -(D + d) := min_eq_left (by linarith)
  have m2 : min (-(L + d)) (-D) = -D := min_eq_right (by linarith)
  have m3 : min (-d) (-D) = -D := min_eq_right (by linarith)
  have m4 : min (0 : ℝ) (-D) = -D := min_eq_right (by linarith)
  rw [m1, m2, m3, m4, min_self]
  nlinarith

theorem ban_all_iff (hd : 0 < d) (hL : 0 < L) (hLd : L + d < D) (hQ : 0 ≤ Q) (hPn : P ≤ n) :
    (∀ φ, Chooser φ → rv n Q A D d L φ ≤ bv n P D φ) ↔
      (P - Q) * D ≤ P * d + A * L ∧ (P - Q) * (D - L) ≤ P * d := by
  constructor
  · intro h
    exact ⟨(thr_dread (by linarith) hd.le hL.le).1 (h _ (chooser_min _)),
      (thr_avoid hLd.le hd.le hL.le).1 (h _ (chooser_min _))⟩
  · rintro ⟨c1, c2⟩ φ hφ
    set m := D - L - d with hm_def
    have hm : 0 < m := by rw [hm_def]; linarith
    set W := φ (-d) - φ (-(L + d))
    set V := φ (-(L + d)) - φ (-D)
    set Y := φ (-D) - φ (-(D + d))
    set Z := φ 0 - φ (-d)
    have hZ : 0 ≤ Z := by have := hφ.1 (neg_le_neg hd.le); simp only [neg_zero] at this; linarith
    have hW : 0 ≤ W := by have := hφ.1 (neg_le_neg (show d ≤ L + d by linarith)); linarith

    have t1 := three_point hφ (show d ≤ L + d by linarith) (show L + d ≤ D by linarith) (by linarith)
    have t2 := three_point hφ (show L + d ≤ D by linarith) (show D ≤ D + d by linarith) (by linarith)
    have e1 : D - (L + d) = m := by rw [hm_def]; ring
    have e2 : L + d - d = L := by ring
    have e3 : D + d - D = d := by ring
    rw [e1, e2] at t1
    rw [e3, e1] at t2

    obtain ⟨s1, hs1d⟩ : ∃ s, s = W / L := ⟨_, rfl⟩
    obtain ⟨s2, hs2d⟩ : ∃ s, s = V / m := ⟨_, rfl⟩
    obtain ⟨s3, hs3d⟩ : ∃ s, s = Y / d := ⟨_, rfl⟩
    have hW' : W = L * s1 := by rw [hs1d]; field_simp
    have hV' : V = m * s2 := by rw [hs2d]; field_simp
    have hY' : Y = d * s3 := by rw [hs3d]; field_simp
    have hs1 : 0 ≤ s1 := by rw [hs1d]; exact div_nonneg hW hL.le
    have h12 : s1 ≤ s2 := by
      rw [hs1d, hs2d, div_le_div_iff₀ hL hm]; linarith
    have h23 : s2 ≤ s3 := by
      rw [hs2d, hs3d, div_le_div_iff₀ hm hd]; linarith
    have key : bv n P D φ - rv n Q A D d L φ =
        (n - P) * Z + ((P * d + A * L - (P - Q) * D) * s1 + (P * d - (P - Q) * (D - L)) * (s2 - s1) +
          (Q * d) * (s3 - s2)) := by
      have eR : rv n Q A D d L φ = Q * (φ (-D) - Y) + A * (φ (-d) - W) + (n - Q - A) * φ (-d) := by
        unfold rv; ring
      have eB : bv n P D φ = P * φ (-D) + (n - P) * (φ (-d) + Z) := by unfold bv; ring
      have eD : φ (-D) = φ (-d) - W - V := by ring
      rw [eR, eB, eD, hW', hV', hY', hm_def]
      ring
    have p1 : 0 ≤ (n - P) * Z := mul_nonneg (by linarith) hZ
    have p2 : 0 ≤ (P * d + A * L - (P - Q) * D) * s1 := mul_nonneg (by linarith) hs1
    have p3 : 0 ≤ (P * d - (P - Q) * (D - L)) * (s2 - s1) := mul_nonneg (by linarith) (by linarith)
    have p4 : 0 ≤ (Q * d) * (s3 - s2) := mul_nonneg (mul_nonneg hQ hd.le) (by linarith)
    linarith

theorem ban_superior (hd : 0 < d) (hL : 0 < L) (hLd : L + d < D) (hQ : 0 < Q) (hPn : P ≤ n)
    (c1 : (P - Q) * D ≤ P * d + A * L) (c2 : (P - Q) * (D - L) ≤ P * d) :
    (∀ φ, Chooser φ → rv n Q A D d L φ ≤ bv n P D φ) ∧
      ∃ φ, Chooser φ ∧ rv n Q A D d L φ < bv n P D φ :=
  ⟨(ban_all_iff hd hL hLd hQ.le hPn).2 ⟨c1, c2⟩, _, chooser_min _, cautious_prefers_ban hd hQ hLd.le hL.le⟩

theorem ban_all_iff_survivors (hd : 0 ≤ d) (hL : 0 ≤ L) (hLd : L + d < D) (hA : 0 ≤ A) (hQA : Q + A ≤ n) :
    (∀ φ, Chooser φ → rvS n Q A D d L φ ≤ bv n P D φ) ↔ P ≤ Q := by
  constructor
  · intro h
    have h0 := h _ (chooser_min (-(L + d)))
    unfold rvS bv at h0
    beta_reduce at h0
    have m1 : min (-D) (-(L + d)) = -D := min_eq_left (by linarith)
    have m2 : min (-d) (-(L + d)) = -(L + d) := min_eq_right (by linarith)
    have m3 : min (0 : ℝ) (-(L + d)) = -(L + d) := min_eq_right (by linarith)
    rw [m1, m2, m3, min_self] at h0
    by_contra hc
    nlinarith
  · intro hPQ φ hφ
    unfold rvS bv
    have a1 := hφ.1 (neg_le_neg hd)
    have a2 := hφ.1 (neg_le_neg (show 0 ≤ L + d by linarith))
    have a3 := hφ.1 (neg_le_neg (show 0 ≤ D by linarith))
    simp only [neg_zero] at a1 a2 a3
    have : 0 ≤ (n - Q - A) * (φ 0 - φ (-d)) + A * (φ 0 - φ (-(L + d))) + (Q - P) * (φ 0 - φ (-D)) := by
      have := mul_nonneg (show 0 ≤ n - Q - A by linarith) (show 0 ≤ φ 0 - φ (-d) by linarith)
      have := mul_nonneg hA (show 0 ≤ φ 0 - φ (-(L + d)) by linarith)
      have := mul_nonneg (show 0 ≤ Q - P by linarith) (show 0 ≤ φ 0 - φ (-D) by linarith)
      linarith
    nlinarith

theorem ban_of_net_nonpos (hd : 0 < d) (hL : 0 < L) (hLd : L + d < D) (hQ : 0 ≤ Q) (hPn : P ≤ n) (hA : 0 ≤ A)
    (hP : 0 ≤ P) (hM : P ≤ Q) : ∀ φ, Chooser φ → rv n Q A D d L φ ≤ bv n P D φ :=
  (ban_all_iff hd hL hLd hQ hPn).2 ⟨by nlinarith [mul_nonneg hP hd.le], by nlinarith [mul_nonneg hP hd.le]⟩

theorem ban_of_net_nonpos_survivors (hd : 0 ≤ d) (hL : 0 ≤ L) (hLd : L + d < D) (hA : 0 ≤ A) (hQA : Q + A ≤ n)
    (hM : P ≤ Q) : ∀ φ, Chooser φ → rvS n Q A D d L φ ≤ bv n P D φ :=
  (ban_all_iff_survivors hd hL hLd hA hQA).2 hM

end Lotteries

structure KR where
  U : ℕ
  S : ℕ
  X : ℕ
  A : ℕ
  R : ℕ
  D : ℝ
  d : ℝ
  L : ℝ
  g : ℝ
  X_pos : 0 < X
  d_nonneg : 0 ≤ d
  L_pos : 0 < L
  Ld_lt : L + d < D
  g_nonneg : 0 ≤ g

namespace KR

open Suffering hiding chooser_shift superior_iff_val sval svalue_eq vSuperior_iff_superior vSuperior_iff_sval veiledProtects_of_justified

variable (M : KR)

noncomputable abbrev spec : Spec (Fin M.U ⊕ (Fin M.S ⊕ (Fin M.X ⊕ (Fin M.A ⊕ Fin M.R)))) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := M.g
  suffering l _ b :=
    Sum.elim (fun _ => if l = true then M.D + M.d else M.D)
      (Sum.elim (fun _ => if l = true then M.d else M.D)
        (Sum.elim (fun _ => if l = true then M.D + M.d else 0)
          (Sum.elim (fun _ => if l = true then M.L + M.d else 0) (fun _ => if l = true then M.d else 0)))) b
  animalChance := 1 / 2
  cap := (M.U + (M.S + (M.X + (M.A + M.R)))) * M.g
  goods_nonneg _ _ _ := M.g_nonneg
  suffering_nonneg l _ b := by
    have := M.d_nonneg; have := M.L_pos; have := M.Ld_lt
    rcases b with i | i | i | i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := le_of_eq (by simp [Fintype.card_sum])

def n : ℝ := M.U + M.S + M.X + M.A + M.R
def P : ℝ := M.U + M.S
def Q : ℝ := M.U + M.X

theorem sval_true (φ : ℝ → ℝ) : sval M.spec φ true = 2 * rv M.n M.Q M.A M.D M.d M.L φ := by
  simp [sval, Fintype.sum_sum_type, rv, n, Q]
  ring

theorem sval_false (φ : ℝ → ℝ) : sval M.spec φ false = 2 * bv M.n M.P M.D φ := by
  simp [sval, Fintype.sum_sum_type, bv, n, P]
  ring

theorem Q_pos : 0 < M.Q := by
  unfold Q
  have : (0 : ℝ) < M.X := by exact_mod_cast M.X_pos
  have : (0 : ℝ) ≤ M.U := by positivity
  linarith
theorem P_le_n : M.P ≤ M.n := by
  unfold P n
  have : (0 : ℝ) ≤ M.X := by positivity
  have : (0 : ℝ) ≤ M.A := by positivity
  have : (0 : ℝ) ≤ M.R := by positivity
  linarith

theorem goods_const : ∀ l s x, M.spec.goods l s x = M.g := fun _ _ _ => rfl

def BanRegion : Prop := (M.P - M.Q) * M.D ≤ M.P * M.d + M.A * M.L ∧ (M.P - M.Q) * (M.D - M.L) ≤ M.P * M.d

theorem ban_superior_iff (hd : 0 < M.d) : (contract M.spec).Superior false true ↔ M.BanRegion := by
  rw [← vSuperior_iff_superior M.spec M.g M.goods_const, vSuperior_iff_sval]
  simp only [sval_true, sval_false]
  constructor
  · rintro ⟨h, -⟩
    exact (ban_all_iff hd M.L_pos M.Ld_lt M.Q_pos.le M.P_le_n).1 fun φ hφ => by linarith [h φ hφ]
  · intro h
    obtain ⟨h1, φ, hφ, h2⟩ := ban_superior (A := M.A) hd M.L_pos M.Ld_lt M.Q_pos M.P_le_n h.1 h.2
    exact ⟨fun ψ hψ => by linarith [h1 ψ hψ], φ, hφ, by linarith⟩

theorem regime_not_superior (hd : 0 < M.d) : ¬ (contract M.spec).Superior true false := by
  rw [← vSuperior_iff_superior M.spec M.g M.goods_const, vSuperior_iff_sval]
  rintro ⟨h, -⟩
  have h0 := h _ (chooser_min (-M.D))
  rw [sval_true, sval_false] at h0
  have := cautious_prefers_ban (n := M.n) (P := M.P) (A := M.A) hd M.Q_pos M.Ld_lt.le M.L_pos.le
  linarith

theorem ban_region (hd : 0 < M.d) (h : M.BanRegion) (I : Institutions (contract M.spec)) (t : ℝ) :
    {l | (contract M.spec).Justified l} = ({false} : Set Bool) ∧
      (contract M.spec).Cascade I t = {false} ∧ CascadeV (contract M.spec) (StepOrder.instOf M.spec) t = {false} := by
  have hs := (M.ban_superior_iff hd).2 h
  have hJ : {l | (contract M.spec).Justified l} = ({false} : Set Bool) :=
    General.Cascade.justified_eq_single (fun k _ => General.Cascade.bool_cover false k) (Set.mem_univ _) hs
  exact ⟨hJ, Step1DefaultsB.cascade_of_single hJ, cascadeV_single M.spec t hJ⟩

theorem split_J (hd : 0 < M.d) (h : ¬ M.BanRegion) : ∀ l, (contract M.spec).Justified l := by
  intro l
  refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
  cases l <;> cases l'
  · exact Contract.superior_irrefl _ hs
  · exact M.regime_not_superior hd hs
  · exact h ((M.ban_superior_iff hd).1 hs)
  · exact Contract.superior_irrefl _ hs

theorem floor_all {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - (M.D + M.d)) (l : Bool) : Floor (contract M.spec) t l := by
  refine (StepOrder.floor_iff M.spec l t).2 ⟨ht0, fun s b => ?_⟩
  have := M.d_nonneg; have := M.L_pos; have := M.Ld_lt; have := M.g_nonneg
  rcases b with i | i | i | i | i <;> cases l <;> simp <;> linarith

theorem margin_eq (hd : 0 < M.d) :
    margin (contract M.spec) Finset.univ false true = (M.U + M.X + M.A + M.R : ℝ) - M.S := by
  rw [margin_spec]
  have := M.L_pos; have := M.Ld_lt
  have h1 : ∀ x, (if (contract M.spec).expWelfare true (Sum.inr x) < (contract M.spec).expWelfare false (Sum.inr x)
      then (if M.spec.kind x = .animal then M.spec.animalChance else 1) else 0) =
      Sum.elim (fun _ => (1 : ℝ)) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
        (fun _ => 1)))) x := by
    intro x
    rcases x with i | i | i | i | i <;> simp <;> linarith
  have h2 : ∀ x, (if (contract M.spec).expWelfare false (Sum.inr x) < (contract M.spec).expWelfare true (Sum.inr x)
      then (if M.spec.kind x = .animal then M.spec.animalChance else 1) else 0) =
      Sum.elim (fun _ => (0 : ℝ)) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
        (fun _ => 0)))) x := by
    intro x
    rcases x with i | i | i | i | i <;> simp <;> linarith
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_congr rfl fun x _ => h2 x]
  simp [Fintype.sum_sum_type]
  ring

theorem split_region (hd : 0 < M.d) (h : ¬ M.BanRegion) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - (M.D + M.d))
    (hS : (M.S : ℝ) < M.U + M.X + M.A + M.R) :
    (∀ l, (contract M.spec).Justified l) ∧ (∀ l, VeiledProtects (contract M.spec) l) ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false} := by
  have hJ := M.split_J hd h
  refine ⟨hJ, fun l => veiledProtects_of_justified M.spec M.g M.goods_const (hJ l), ?_⟩
  rw [cascadeV_univ M.spec M.g M.goods_const t hJ (M.floor_all ht0 htx)]
  refine step6_pair (C := contract M.spec) (l := false) (l' := true) (fun k => by cases k <;> simp) ?_
  rw [M.margin_eq hd]
  linarith

theorem ban_of_no_net_saving (hd : 0 < M.d) (hSX : M.S ≤ M.X) : M.BanRegion := by
  have hSX' : (M.S : ℝ) ≤ M.X := by exact_mod_cast hSX
  have hM : M.P - M.Q ≤ 0 := by unfold P Q; linarith
  have hP : 0 ≤ M.P := by unfold P; positivity
  have hA : (0 : ℝ) ≤ M.A := by positivity
  have := M.Ld_lt; have := M.L_pos
  exact ⟨by nlinarith, by nlinarith⟩

end KR

open Suffering hiding chooser_shift superior_iff_val sval svalue_eq vSuperior_iff_superior vSuperior_iff_sval veiledProtects_of_justified

noncomputable def trolleyKR (D g : ℝ) (hD : 1 < D) (hg : 0 ≤ g) : KR :=
  ⟨0, 5, 1, 0, 0, D, 0, 1, g, by norm_num, le_rfl, one_pos, by linarith, hg⟩

theorem trolley (D g : ℝ) (hD : 1 < D) (hg : 0 ≤ g) (I : Institutions (contract (trolleyKR D g hD hg).spec)) (t : ℝ) :
    (contract (trolleyKR D g hD hg).spec).Superior true false ∧
      {l | (contract (trolleyKR D g hD hg).spec).Justified l} = ({true} : Set Bool) ∧
      (contract (trolleyKR D g hD hg).spec).Cascade I t = {true} ∧
      CascadeV (contract (trolleyKR D g hD hg).spec) (StepOrder.instOf (trolleyKR D g hD hg).spec) t = {true} := by
  set M := trolleyKR D g hD hg
  have hs : (contract M.spec).Superior true false := by
    rw [← vSuperior_iff_superior M.spec M.g M.goods_const, vSuperior_iff_sval]
    simp only [KR.sval_true, KR.sval_false]
    have e1 : ∀ φ : ℝ → ℝ, rv M.n M.Q M.A M.D M.d M.L φ = φ (-D) + 5 * φ 0 := by
      intro φ; simp [M, trolleyKR, rv, KR.n, KR.Q]
    have e2 : ∀ φ : ℝ → ℝ, bv M.n M.P M.D φ = 5 * φ (-D) + φ 0 := by
      intro φ; simp [M, trolleyKR, bv, KR.n, KR.P]
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · rw [e1, e2]
      have := hφ.1 (neg_le_neg (show (0 : ℝ) ≤ D by linarith))
      simp only [neg_zero] at this
      linarith
    · rw [e1, e2]; simp only [id]; linarith
  have hJ : {l | (contract M.spec).Justified l} = ({true} : Set Bool) :=
    General.Cascade.justified_eq_single (fun k _ => General.Cascade.bool_cover true k) (Set.mem_univ _) hs
  exact ⟨hs, hJ, Step1DefaultsB.cascade_of_single hJ, cascadeV_single _ t hJ⟩

theorem footbridge_oneoff (D g : ℝ) (hD : 1 < D) (hg : 0 ≤ g) (t : ℝ) :
    (contract (trolleyKR D g hD hg).spec).Superior true false ∧
      CascadeV (contract (trolleyKR D g hD hg).spec) (StepOrder.instOf (trolleyKR D g hD hg).spec) t = {true} :=
  let h := trolley D g hD hg (StepOrder.instOf _) t
  ⟨h.1, h.2.2.2⟩

theorem regime_verdict (M : KR) (hd : 0 < M.d) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - (M.D + M.d))
    (hS : (M.S : ℝ) < M.U + M.X + M.A + M.R) :
    ¬ (contract M.spec).Superior true false ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false} := by
  refine ⟨M.regime_not_superior hd, ?_⟩
  by_cases h : M.BanRegion
  · rw [(M.ban_region hd h (StepOrder.instOf M.spec) t).2.2]
    unfold step6
    exact StepOrder.filterOr_singleton _ _
  · exact (M.split_region hd h ht0 htx hS).2.2

theorem footbridge_regime (M : KR) (hd : 0 < M.d) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - (M.D + M.d))
    (hS : (M.S : ℝ) < M.U + M.X + M.A + M.R) :
    ¬ (contract M.spec).Superior true false ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false} :=
  regime_verdict M hd ht0 htx hS

theorem transplant (M : KR) (hd : 0 < M.d) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - (M.D + M.d))
    (hS : (M.S : ℝ) < M.U + M.X + M.A + M.R) :
    ((contract M.spec).Superior false true ↔ M.BanRegion) ∧ ¬ (contract M.spec).Superior true false ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false} :=
  ⟨M.ban_superior_iff hd, regime_verdict M hd ht0 htx hS⟩

end Lex.KillingRegime
