import Lex.HybridRisk

open Finset Filter

namespace Lex
namespace CompelledDonation

open Classical HybridRisk

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem pos_le_of_ex {b : W.Being} (hb : cap b) {φ : ℝ → ℝ} (hφ : Chooser φ) {w w' : C.State → W.Being → ℝ}
    (h : ex C w' b ≤ ex C w b) : pos C cap φ w' b ≤ pos C cap φ w b := by
  simp only [pos, hb, ite_true]; exact hφ.1 h

theorem prefersH_of_means (hcap : ∀ b, cap b) {w w' : C.State → W.Being → ℝ} (h : ∀ b, ex C w' b ≤ ex C w b) :
    PrefersH C cap w w' :=
  Filter.Eventually.of_forall fun _ _ hφ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (pos_le_of_ex (hcap b) hφ (h b)) (C.chance_pos b).le

theorem superiorH_of_means (hcap : ∀ b, cap b) {w w' : C.State → W.Being → ℝ} (h : ∀ b, ex C w' b ≤ ex C w b)
    (hs : ∃ b, ex C w' b < ex C w b) : SuperiorH C cap w w' := by
  refine ⟨prefersH_of_means hcap h, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  have e : ∀ (v : C.State → W.Being → ℝ) b, pos C cap id v b = ex C v b := fun v b => by
    simp only [pos, hcap b, ite_true, id]
  unfold valueH
  simp only [e]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩

theorem valueH_alike (hcap : ∀ b, cap b) {w : C.State → W.Being → ℝ} {m : ℝ} (hm : ∀ b, ex C w b = m) (T : ℕ)
    (φ : ℝ → ℝ) : valueH C cap T φ w = (∑ b ∈ W.upto T, C.chance b) * φ m := by
  unfold valueH
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp only [pos, hcap b, ite_true, hm b]

theorem chance_sum_pos {b₀ : W.Being} {T : ℕ} (hT : W.gen b₀ ≤ T) : 0 < ∑ b ∈ W.upto T, C.chance b :=
  Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b₀, W.mem_upto.2 hT⟩

theorem alike_iff (hcap : ∀ b, cap b) (b₀ : W.Being) {w w' : C.State → W.Being → ℝ} {m m' : ℝ}
    (hm : ∀ b, ex C w b = m) (hm' : ∀ b, ex C w' b = m') : PrefersH C cap w w' ↔ m' ≤ m := by
  constructor
  · intro H
    obtain ⟨T, hT⟩ := (H.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
    have h := hT.1 id chooser_id
    rw [valueH_alike hcap hm, valueH_alike hcap hm'] at h
    exact le_of_mul_le_mul_left h (chance_sum_pos (C := C) hT.2)
  · intro h
    exact prefersH_of_means hcap fun b => by rw [hm b, hm' b]; exact h

theorem alike_superior_iff (hcap : ∀ b, cap b) (b₀ : W.Being) {w w' : C.State → W.Being → ℝ} {m m' : ℝ}
    (hm : ∀ b, ex C w b = m) (hm' : ∀ b, ex C w' b = m') : SuperiorH C cap w w' ↔ m' < m := by
  constructor
  · rintro ⟨_, φ, hφ, H⟩
    obtain ⟨T, hT⟩ := (H.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
    have h := hT.1
    rw [valueH_alike hcap hm, valueH_alike hcap hm'] at h
    have h2 : φ m' < φ m := lt_of_mul_lt_mul_left h (chance_sum_pos (C := C) hT.2).le
    by_contra hle
    exact absurd (hφ.1 (not_lt.1 hle)) (not_le.2 h2)
  · intro h
    exact superiorH_of_means hcap (fun b => by rw [hm b, hm' b]; exact h.le) ⟨b₀, by rw [hm b₀, hm' b₀]; exact h⟩

structure Regime where
  q : ℝ
  g : ℝ
  c : ℝ
  b : ℝ
  v : ℝ
  h : ℝ
  d : ℝ
  a : ℝ

namespace Regime

def net (R : Regime) : ℝ := R.q * R.g - R.q * (1 + R.b) * R.c - R.v * R.g - R.h - R.d - R.a

def cost (R : Regime) : ℝ := R.v * R.g + R.h + R.d + R.a

def gross (R : Regime) : ℝ := R.q * (R.g - (1 + R.b) * R.c)

theorem net_eq (R : Regime) : R.net = R.gross - R.cost := by unfold net gross cost; ring

end Regime

theorem ban_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ} {m : ℝ}
    (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) :
    PrefersH C cap wV wC ↔ R.q * (R.g - (1 + R.b) * R.c) ≤ R.v * R.g + R.h + R.d + R.a := by
  rw [alike_iff hcap b₀ hV hC]
  have := R.net_eq; unfold Regime.gross Regime.cost at this
  constructor <;> intro h <;> linarith

theorem compel_superior_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ}
    {m : ℝ} (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) :
    SuperiorH C cap wC wV ↔ R.v * R.g + R.h + R.d + R.a < R.q * (R.g - (1 + R.b) * R.c) := by
  rw [alike_superior_iff hcap b₀ hC hV]
  have := R.net_eq; unfold Regime.gross Regime.cost at this
  constructor <;> intro h <;> linarith

theorem ban_superior_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ}
    {m : ℝ} (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) :
    SuperiorH C cap wV wC ↔ R.q * (R.g - (1 + R.b) * R.c) < R.v * R.g + R.h + R.d + R.a := by
  rw [alike_superior_iff hcap b₀ hV hC]
  have := R.net_eq; unfold Regime.gross Regime.cost at this
  constructor <;> intro h <;> linarith

theorem ban_iff_dread (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ} {m : ℝ}
    (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) :
    PrefersH C cap wV wC ↔ R.q * (R.g - (1 + R.b) * R.c) - (R.v * R.g + R.h + R.a) ≤ R.d := by
  rw [ban_iff hcap b₀ R hV hC]
  constructor <;> intro h <;> linarith

theorem ban_of_gross_nonpos (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ}
    {m : ℝ} (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) (hq : 0 ≤ R.q)
    (hgc : R.g ≤ (1 + R.b) * R.c) (hcost : 0 ≤ R.v * R.g + R.h + R.d + R.a) : PrefersH C cap wV wC := by
  rw [ban_iff hcap b₀ R hV hC]
  have : R.q * (R.g - (1 + R.b) * R.c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq (by linarith)
  linarith

theorem bare_case (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ} {m : ℝ}
    (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) (hb : R.b = 0) (hv : R.v = 0) (hh : R.h = 0)
    (hd : R.d = 0) (ha : R.a = 0) : SuperiorH C cap wC wV ↔ 0 < R.q * (R.g - R.c) := by
  rw [compel_superior_iff hcap b₀ R hV hC, hb, hv, hh, hd, ha]
  constructor <;> intro h <;> linarith

def altNet (R : Regime) (qA cA aA : ℝ) : ℝ := qA * (R.g - cA) - aA

theorem alt_dominates (R : Regime) {qA cA aA : ℝ} (hq : 0 ≤ R.q) (hv : 0 ≤ R.v) (hcA : 0 ≤ cA) (hcc : cA ≤ R.c)
    (hcg : cA ≤ R.g) (hsup : R.q - R.v ≤ qA) (hadm : aA ≤ R.a + R.h + R.d + R.q * R.b * R.c) :
    R.net ≤ altNet R qA cA aA := by
  unfold Regime.net altNet
  have h1 : (R.q - R.v) * (R.g - cA) ≤ qA * (R.g - cA) := mul_le_mul_of_nonneg_right hsup (by linarith)
  have h2 : 0 ≤ R.q * (R.c - cA) := mul_nonneg hq (by linarith)
  have h3 : 0 ≤ R.v * cA := mul_nonneg hv hcA
  nlinarith

theorem alt_dominates_strict (R : Regime) {qA cA aA : ℝ} (hq : 0 ≤ R.q) (hv : 0 ≤ R.v) (hcA : 0 ≤ cA)
    (hcc : cA ≤ R.c) (hcg : cA ≤ R.g) (hsup : R.q - R.v ≤ qA) (hadm : aA < R.a + R.h + R.d + R.q * R.b * R.c) :
    R.net < altNet R qA cA aA := by
  unfold Regime.net altNet
  have h1 : (R.q - R.v) * (R.g - cA) ≤ qA * (R.g - cA) := mul_le_mul_of_nonneg_right hsup (by linarith)
  have h2 : 0 ≤ R.q * (R.c - cA) := mul_nonneg hq (by linarith)
  have h3 : 0 ≤ R.v * cA := mul_nonneg hv hcA
  nlinarith

theorem alt_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {qA cA aA : ℝ} {wA wC : C.State → W.Being → ℝ}
    {m : ℝ} (hA : ∀ b, ex C wA b = m + altNet R qA cA aA) (hC : ∀ b, ex C wC b = m + R.net) :
    PrefersH C cap wA wC ↔ R.net ≤ altNet R qA cA aA := by
  rw [alike_iff hcap b₀ hA hC]; constructor <;> intro h <;> linarith

theorem alt_preferred (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {qA cA aA : ℝ}
    {wA wC : C.State → W.Being → ℝ} {m : ℝ} (hA : ∀ b, ex C wA b = m + altNet R qA cA aA)
    (hC : ∀ b, ex C wC b = m + R.net) (hq : 0 ≤ R.q) (hv : 0 ≤ R.v) (hcA : 0 ≤ cA) (hcc : cA ≤ R.c)
    (hcg : cA ≤ R.g) (hsup : R.q - R.v ≤ qA) (hadm : aA ≤ R.a + R.h + R.d + R.q * R.b * R.c) :
    PrefersH C cap wA wC :=
  (alt_iff hcap b₀ R hA hC).2 (alt_dominates R hq hv hcA hcc hcg hsup hadm)

theorem alt_superior (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {qA cA aA : ℝ}
    {wA wC : C.State → W.Being → ℝ} {m : ℝ} (hA : ∀ b, ex C wA b = m + altNet R qA cA aA)
    (hC : ∀ b, ex C wC b = m + R.net) (hq : 0 ≤ R.q) (hv : 0 ≤ R.v) (hcA : 0 ≤ cA) (hcc : cA ≤ R.c)
    (hcg : cA ≤ R.g) (hsup : R.q - R.v ≤ qA) (hadm : aA < R.a + R.h + R.d + R.q * R.b * R.c) :
    SuperiorH C cap wA wC := by
  rw [alike_superior_iff hcap b₀ hA hC]
  have := alt_dominates_strict R hq hv hcA hcc hcg hsup hadm
  linarith

theorem notices_dominated (R : Regime) {qA cA aN aE : ℝ} (ha : R.a = aN + aE) (haE : 0 ≤ aE) (hh : 0 ≤ R.h)
    (hd : 0 ≤ R.d) (hb : 0 ≤ R.b) (hq : 0 ≤ R.q) (hv : 0 ≤ R.v) (hcA : 0 ≤ cA) (hcc : cA ≤ R.c) (hcg : cA ≤ R.g)
    (hsup : R.q - R.v ≤ qA) : R.net ≤ altNet R qA cA aN ∧ (0 < R.d → R.net < altNet R qA cA aN) := by
  have hc0 : 0 ≤ R.c := hcA.trans hcc
  have hw : 0 ≤ R.q * R.b * R.c := mul_nonneg (mul_nonneg hq hb) hc0
  refine ⟨alt_dominates R hq hv hcA hcc hcg hsup (by linarith), fun hd' => ?_⟩
  exact alt_dominates_strict R hq hv hcA hcc hcg hsup (by linarith)

theorem fixed_split {cP cH mP mH gP lH : ℝ} (hcP : 0 < cP) (_hcH : 0 < cH) (hg : 0 < gP) (hl : 0 < lH)
    (hord : mP + gP < mH - lH) :
    cP * min mP (mP + gP) + cH * min mH (mP + gP) < cP * min (mP + gP) (mP + gP) + cH * min (mH - lH) (mP + gP) ∧
      (cP * (mP + gP) + cH * (mH - lH) ≤ cP * mP + cH * mH ↔ cP * gP ≤ cH * lH) := by
  refine ⟨?_, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  rw [min_eq_left (by linarith), min_eq_right (by linarith), min_self, min_eq_right (by linarith)]
  nlinarith

theorem blood_compelled (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ} {m : ℝ}
    (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) (hc : R.c = 0) (hv : R.v = 0) :
    SuperiorH C cap wC wV ↔ R.h + R.d + R.a < R.q * R.g := by
  rw [compel_superior_iff hcap b₀ R hV hC, hc, hv]
  constructor <;> intro h <;> linarith

theorem blood_compelled_noregime (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {wV wC : C.State → W.Being → ℝ}
    {m : ℝ} (hV : ∀ b, ex C wV b = m) (hC : ∀ b, ex C wC b = m + R.net) (hc : R.c = 0) (hv : R.v = 0)
    (hh : R.h = 0) (hd : R.d = 0) (ha : R.a = 0) (hq : 0 < R.q) (hg : 0 < R.g) : SuperiorH C cap wC wV := by
  rw [blood_compelled hcap b₀ R hV hC hc hv, hh, hd, ha]
  simpa using mul_pos hq hg

end CompelledDonation
end Lex
