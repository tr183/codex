import Lex.Lineages
import Lex.GeneralTheorems

open Finset

namespace Lex.Population

section Recount

structure Recount {W₁ W₂ : World} (C₁ : Contract W₁) (C₂ : Contract W₂) where
  law : C₁.Law ≃ C₂.Law
  feasible_iff : ∀ l, law l ∈ C₂.feasible ↔ l ∈ C₁.feasible
  state : C₁.State ≃ C₂.State
  prob_eq : ∀ s, C₂.prob (state s) = C₁.prob s
  lin : W₁.Lineage ≃ W₂.Lineage
  standing_eq : ∀ L, C₂.standing (lin L) = C₁.standing L
  horizon : ∀ T L, (∃ b, W₁.gen b ≤ T ∧ W₁.lineage b = L) ↔ ∃ b, W₂.gen b ≤ T ∧ W₂.lineage b = lin L
  gen₁ : Contract.CopiesShareGen W₁
  gen₂ : Contract.CopiesShareGen W₂
  u : C₁.Law → C₁.State → W₁.Lineage → ℝ
  uniform₁ : ∀ l s b, C₁.welfare l s b = u l s (W₁.lineage b)
  uniform₂ : ∀ l s b, C₂.welfare (law l) s b = u l (state.symm s) (lin.symm (W₂.lineage b))

variable {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂}

theorem Recount.value_eq (R : Recount C₁ C₂) (T : ℕ) (φ : ℝ → ℝ) (l : C₁.Law) :
    C₂.value T φ (R.law l) = C₁.value T φ l := by
  classical
  rw [Contract.value_uniform C₂ R.gen₂ T φ (R.law l) (fun s L => R.u l (R.state.symm s) (R.lin.symm L)) (R.uniform₂ l),
    Contract.value_uniform C₁ R.gen₁ T φ l (R.u l) (R.uniform₁ l)]
  have himg : (W₂.upto T).image W₂.lineage = ((W₁.upto T).image W₁.lineage).map R.lin.toEmbedding := by
    ext L₂
    rw [Finset.mem_map_equiv, Finset.mem_image, Finset.mem_image]
    have h := R.horizon T (R.lin.symm L₂)
    rw [Equiv.apply_symm_apply] at h
    simp only [World.mem_upto]
    exact h.symm
  rw [himg]
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  simp [R.standing_eq]

noncomputable def Recount.toLift (R : Recount C₁ C₂) : General.Lift C₁ C₂ :=
  General.Lift.ofValueEq R.law R.law.surjective R.feasible_iff R.value_eq

theorem Recount.prefers_iff (R : Recount C₁ C₂) (l l' : C₁.Law) :
    C₂.Prefers (R.law l) (R.law l') ↔ C₁.Prefers l l' :=
  R.toLift.prefers_iff l l'

theorem Recount.superior_iff (R : Recount C₁ C₂) (l l' : C₁.Law) :
    C₂.Superior (R.law l) (R.law l') ↔ C₁.Superior l l' :=
  R.toLift.superior_iff l l'

theorem Recount.justified_iff (R : Recount C₁ C₂) (l : C₁.Law) :
    C₂.Justified (R.law l) ↔ C₁.Justified l :=
  R.toLift.justified_iff l

end Recount

namespace RecountModel

open Lineages.M

def σ₁ (l : Bool) (_ : Fin 4) (b : B) : ℝ := if l = true ∧ linM b = 3 then 1 else 0

theorem σ₁_nonneg (l : Bool) (s : Fin 4) (b : B) : 0 ≤ σ₁ l s b := by
  unfold σ₁; split_ifs <;> norm_num

noncomputable abbrev C₁ : Contract world := con Bool σ₁ σ₁_nonneg fun _ _ => True

def σ₂ (l : Bool) (_ : Fin 4) (b : Fin 4) : ℝ := if l = true ∧ b = 3 then 1 else 0

theorem σ₂_nonneg (l : Bool) (s : Fin 4) (b : Fin 4) : 0 ≤ σ₂ l s b := by
  unfold σ₂; split_ifs <;> norm_num

noncomputable abbrev C₂ : Contract (Worlds.humans 4) :=
  Worlds.buildOneBad (n := 4) (by norm_num) Bool Unit σ₂ σ₂_nonneg (fun _ _ _ => ()) (fun l s b _ => -σ₂ l s b)
    (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

noncomputable def recount : Recount C₁ C₂ where
  law := Equiv.refl _
  feasible_iff _ := Iff.rfl
  state := Equiv.refl _
  prob_eq _ := rfl
  lin := Equiv.refl _
  standing_eq _ := rfl
  horizon T L := by
    constructor
    · intro _
      exact ⟨L, Nat.zero_le T, rfl⟩
    · intro _
      fin_cases L
      exacts [⟨0, Nat.zero_le T, rfl⟩, ⟨1, Nat.zero_le T, rfl⟩, ⟨2, Nat.zero_le T, rfl⟩, ⟨3, Nat.zero_le T, rfl⟩]
  gen₁ _ _ _ := rfl
  gen₂ _ _ _ := rfl
  u l _ L := -(if l = true ∧ L = 3 then 1 else 0)
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

theorem recount_copies : copies (W := world) (3 : B) = 2 ∧ copies (W := Worlds.humans 4) (3 : Fin 4) = 1 :=
  ⟨copies_ai, Contract.copies_of_single (fun _ h => h)⟩

theorem recount_verdicts : (C₁.Justified false ↔ C₂.Justified false) ∧ (C₁.Justified true ↔ C₂.Justified true) :=
  ⟨(recount.justified_iff false).symm, (recount.justified_iff true).symm⟩

end RecountModel

section Pop

variable {ι : Type*}

structure Prospect (ι : Type*) where
  ex : Finset ι
  k : ι → ℕ
  u : ι → ℕ → ℝ

variable (σ : ι → ℝ) (φ : ℝ → ℝ)

noncomputable def mean (P : Prospect ι) (i : ι) : ℝ := (∑ j ∈ range (P.k i), φ (P.u i j)) / P.k i

noncomputable def exMass (P : Prospect ι) : ℝ := ∑ i ∈ P.ex, σ i

noncomputable def total (P : Prospect ι) : ℝ := ∑ i ∈ P.ex, σ i * mean φ P i

noncomputable def cl (z : ℝ) (P : Prospect ι) : ℝ := ∑ i ∈ P.ex, σ i * (mean φ P i - φ z)

noncomputable def cand [Fintype ι] [DecidableEq ι] (z : ℝ) (P : Prospect ι) : ℝ := ∑ i, σ i * (if i ∈ P.ex then mean φ P i else φ z)

noncomputable def avg (P : Prospect ι) : ℝ := total σ φ P / exMass σ P

theorem cand_eq [Fintype ι] [DecidableEq ι] (z : ℝ) (P : Prospect ι) : cand σ φ z P = cl σ φ z P + (∑ i, σ i) * φ z := by
  have e : ∀ i, σ i * (if i ∈ P.ex then mean φ P i else φ z) =
      σ i * φ z + (if i ∈ P.ex then σ i * (mean φ P i - φ z) else 0) := by
    intro i; split_ifs <;> ring
  rw [cand, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem,
    Finset.univ_inter, cl]
  ring

theorem cl_eq_total (z : ℝ) (P : Prospect ι) : cl σ φ z P = total σ φ P - exMass σ P * φ z := by
  rw [cl, total, exMass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cl_le_iff_fixed {P Q : Prospect ι} (h : P.ex = Q.ex) (z : ℝ) :
    cl σ φ z P ≤ cl σ φ z Q ↔ total σ φ P ≤ total σ φ Q := by
  rw [cl_eq_total, cl_eq_total, exMass, exMass, h]
  constructor <;> intro <;> linarith

theorem avg_le_iff_fixed {P Q : Prospect ι} (h : P.ex = Q.ex) (hm : 0 < exMass σ P) :
    avg σ φ P ≤ avg σ φ Q ↔ total σ φ P ≤ total σ φ Q := by
  rw [avg, avg, show exMass σ Q = exMass σ P by rw [exMass, exMass, h]]
  exact div_le_div_iff_of_pos_right hm

theorem cand_le_iff_fixed [Fintype ι] [DecidableEq ι] {P Q : Prospect ι} (h : P.ex = Q.ex) (z : ℝ) :
    cand σ φ z P ≤ cand σ φ z Q ↔ total σ φ P ≤ total σ φ Q := by
  rw [cand_eq, cand_eq, ← cl_le_iff_fixed σ φ h z]
  constructor <;> intro <;> linarith

theorem mean_const {P : Prospect ι} {i : ι} {a : ℝ} (hk : 0 < P.k i) (h : ∀ j < P.k i, P.u i j = a) :
    mean φ P i = φ a := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)], Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp

theorem same_means [Fintype ι] [DecidableEq ι] {P Q : Prospect ι} (hex : P.ex = Q.ex) (hm : ∀ i ∈ P.ex, mean φ P i = mean φ Q i) :
    total σ φ P = total σ φ Q ∧ (∀ z, cl σ φ z P = cl σ φ z Q) ∧ (∀ z, cand σ φ z P = cand σ φ z Q) ∧
      avg σ φ P = avg σ φ Q := by
  have ht : total σ φ P = total σ φ Q := by
    rw [total, total, ← hex]; exact Finset.sum_congr rfl fun i hi => by rw [hm i hi]
  have hc : ∀ z, cl σ φ z P = cl σ φ z Q := fun z => by
    rw [cl_eq_total, cl_eq_total, ht, exMass, exMass, hex]
  refine ⟨ht, hc, fun z => by rw [cand_eq, cand_eq, hc z], ?_⟩
  rw [avg, avg, ht, exMass, exMass, hex]

theorem copies_invisible [Fintype ι] [DecidableEq ι] {P Q : Prospect ι} (hex : P.ex = Q.ex) (a : ι → ℝ)
    (hP : ∀ i ∈ P.ex, 0 < P.k i ∧ ∀ j < P.k i, P.u i j = a i)
    (hQ : ∀ i ∈ P.ex, 0 < Q.k i ∧ ∀ j < Q.k i, Q.u i j = a i) :
    total σ φ P = total σ φ Q ∧ (∀ z, cl σ φ z P = cl σ φ z Q) ∧ (∀ z, cand σ φ z P = cand σ φ z Q) ∧
      avg σ φ P = avg σ φ Q :=
  same_means σ φ hex fun i hi => by
    rw [mean_const φ (hP i hi).1 (hP i hi).2, mean_const φ (hQ i hi).1 (hQ i hi).2]

theorem unequal_fork_lowers (hφ : StrictMono φ) {a b : ℝ} (hab : b < a) : (φ a + φ b) / 2 < φ a := by
  have := hφ hab; linarith

structure Adds [DecidableEq ι] (P Q : Prospect ι) (j : ι) : Prop where
  fresh : j ∉ P.ex
  ex_eq : Q.ex = insert j P.ex
  same : ∀ i ∈ P.ex, mean φ Q i = mean φ P i

variable {σ φ}

theorem cl_adds [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) (z : ℝ) :
    cl σ φ z Q = cl σ φ z P + σ j * (mean φ Q j - φ z) := by
  rw [cl, h.ex_eq, Finset.sum_insert h.fresh, cl, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h.same i hi]

theorem total_adds [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) :
    total σ φ Q = total σ φ P + σ j * mean φ Q j := by
  rw [total, h.ex_eq, Finset.sum_insert h.fresh, total, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h.same i hi]

theorem exMass_adds [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) : exMass σ Q = exMass σ P + σ j := by
  rw [exMass, h.ex_eq, Finset.sum_insert h.fresh, exMass, add_comm]

theorem mean_le (hφ : Monotone φ) {P : Prospect ι} {i : ι} {t : ℝ} (hk : 0 < P.k i)
    (h : ∀ j < P.k i, P.u i j ≤ t) : mean φ P i ≤ φ t := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, div_le_iff₀ hk']
  calc ∑ j ∈ range (P.k i), φ (P.u i j) ≤ ∑ _j ∈ range (P.k i), φ t :=
        Finset.sum_le_sum fun j hj => hφ (h j (Finset.mem_range.1 hj))
    _ = φ t * P.k i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem mean_lt (hφ : StrictMono φ) {P : Prospect ι} {i : ι} {t : ℝ} (hk : 0 < P.k i)
    (h : ∀ j < P.k i, P.u i j < t) : mean φ P i < φ t := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, div_lt_iff₀ hk']
  calc ∑ j ∈ range (P.k i), φ (P.u i j) < ∑ _j ∈ range (P.k i), φ t :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hk.ne')
          fun j hj => hφ (h j (Finset.mem_range.1 hj))
    _ = φ t * P.k i := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem le_mean (hφ : Monotone φ) {P : Prospect ι} {i : ι} {t : ℝ} (hk : 0 < P.k i)
    (h : ∀ j < P.k i, t ≤ P.u i j) : φ t ≤ mean φ P i := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  rw [mean, le_div_iff₀ hk']
  calc φ t * P.k i = ∑ _j ∈ range (P.k i), φ t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ range (P.k i), φ (P.u i j) := Finset.sum_le_sum fun j hj => hφ (h j (Finset.mem_range.1 hj))

theorem no_creation_below_floor_cl [DecidableEq ι] (hφ : Monotone φ) {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j)
    (hσ : 0 ≤ σ j) (hk : 0 < Q.k j) {t z : ℝ} (hb : ∀ m < Q.k j, Q.u j m ≤ t) (hz : t ≤ z) :
    cl σ φ z Q ≤ cl σ φ z P := by
  rw [cl_adds h]
  have : mean φ Q j - φ z ≤ 0 := by linarith [mean_le hφ hk hb, hφ hz]
  nlinarith

theorem no_creation_below_floor_cl_strict [DecidableEq ι] (hφ : StrictMono φ) {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j)
    (hσ : 0 < σ j) (hk : 0 < Q.k j) {t z : ℝ} (hb : ∀ m < Q.k j, Q.u j m < t) (hz : t ≤ z) :
    cl σ φ z Q < cl σ φ z P := by
  rw [cl_adds h]
  have : mean φ Q j - φ z < 0 := by linarith [mean_lt hφ hk hb, hφ.monotone hz]
  nlinarith

theorem avg_adds_le [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) (hσ : 0 < σ j) (hW : 0 < exMass σ P)
    (hlow : mean φ Q j ≤ avg σ φ P) : avg σ φ Q ≤ avg σ φ P := by
  have hm : mean φ Q j * exMass σ P ≤ total σ φ P := by rw [avg, le_div_iff₀ hW] at hlow; exact hlow
  rw [avg, avg, total_adds h, exMass_adds h, div_le_div_iff₀ (by linarith) hW]
  nlinarith [mul_le_mul_of_nonneg_left hm hσ.le]

theorem avg_adds_lt [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) (hσ : 0 < σ j) (hW : 0 < exMass σ P)
    (hlow : mean φ Q j < avg σ φ P) : avg σ φ Q < avg σ φ P := by
  have hm : mean φ Q j * exMass σ P < total σ φ P := by rw [avg, lt_div_iff₀ hW] at hlow; exact hlow
  rw [avg, avg, total_adds h, exMass_adds h, div_lt_div_iff₀ (by linarith) hW]
  nlinarith [mul_lt_mul_of_pos_left hm hσ]

theorem le_avg {P : Prospect ι} (hσ : ∀ i, 0 < σ i) (hW : 0 < exMass σ P) {c : ℝ}
    (hf : ∀ i ∈ P.ex, c ≤ mean φ P i) : c ≤ avg σ φ P := by
  rw [avg, le_div_iff₀ hW, exMass, Finset.mul_sum, total]
  exact Finset.sum_le_sum fun i hi => by nlinarith [hf i hi, hσ i]

theorem no_creation_below_floor_avg [DecidableEq ι] (hφ : Monotone φ) (hσ : ∀ i, 0 < σ i) {P Q : Prospect ι} {j : ι}
    (h : Adds φ P Q j) (hW : 0 < exMass σ P) {t : ℝ} (hfl : ∀ i ∈ P.ex, φ t ≤ mean φ P i) (hk : 0 < Q.k j)
    (hb : ∀ m < Q.k j, Q.u j m ≤ t) : avg σ φ Q ≤ avg σ φ P :=
  avg_adds_le h (hσ j) hW ((mean_le hφ hk hb).trans (le_avg hσ hW hfl))

theorem no_creation_below_floor_avg_strict [DecidableEq ι] (hφ : StrictMono φ) (hσ : ∀ i, 0 < σ i) {P Q : Prospect ι} {j : ι}
    (h : Adds φ P Q j) (hW : 0 < exMass σ P) {t : ℝ} (hfl : ∀ i ∈ P.ex, φ t ≤ mean φ P i) (hk : 0 < Q.k j)
    (hb : ∀ m < Q.k j, Q.u j m < t) : avg σ φ Q < avg σ φ P :=
  avg_adds_lt h (hσ j) hW ((mean_lt hφ hk hb).trans_le (le_avg hσ hW hfl))

theorem copy_below_lowers {P Q : Prospect ι} {i : ι} (hk : 0 < P.k i) (hkQ : Q.k i = P.k i + 1)
    (hu : ∀ j < P.k i, Q.u i j = P.u i j) (hw : φ (Q.u i (P.k i)) ≤ mean φ P i) : mean φ Q i ≤ mean φ P i := by
  have hk' : (0 : ℝ) < P.k i := by exact_mod_cast hk
  have hS : ∑ j ∈ range (P.k i), φ (Q.u i j) = ∑ j ∈ range (P.k i), φ (P.u i j) :=
    Finset.sum_congr rfl fun j hj => by rw [hu j (Finset.mem_range.1 hj)]
  have hw' : φ (Q.u i (P.k i)) * P.k i ≤ ∑ j ∈ range (P.k i), φ (P.u i j) := by
    rw [mean, le_div_iff₀ hk'] at hw; exact hw
  rw [mean, mean, hkQ, Finset.sum_range_succ, hS, Nat.cast_succ, div_le_div_iff₀ (by linarith) hk']
  nlinarith

theorem cl_union_homog [DecidableEq ι] {P Q : Prospect ι} {N : Finset ι} (hd : Disjoint P.ex N) (hex : Q.ex = P.ex ∪ N)
    (hs : ∀ i ∈ P.ex, mean φ Q i = mean φ P i) {ω e : ℝ} (hσN : ∀ i ∈ N, σ i = ω)
    (hmN : ∀ i ∈ N, mean φ Q i = φ e) (z : ℝ) :
    cl σ φ z Q = cl σ φ z P + N.card * (ω * (φ e - φ z)) := by
  have hN : ∑ i ∈ N, σ i * (mean φ Q i - φ z) = ∑ _i ∈ N, ω * (φ e - φ z) :=
    Finset.sum_congr rfl fun i hi => by rw [hσN i hi, hmN i hi]
  have hP : ∑ i ∈ P.ex, σ i * (mean φ Q i - φ z) = ∑ i ∈ P.ex, σ i * (mean φ P i - φ z) :=
    Finset.sum_congr rfl fun i hi => by rw [hs i hi]
  rw [cl, hex, Finset.sum_union hd, cl, hN, hP, Finset.sum_const, nsmul_eq_mul]

theorem repugnant {ω e z : ℝ} (hω : 0 < ω) (he : φ z < φ e) (V : ℝ) :
    ∃ m : ℕ, V < m * (ω * (φ e - φ z)) := by
  have hp : 0 < ω * (φ e - φ z) := mul_pos hω (sub_pos.2 he)
  obtain ⟨m, hm⟩ := exists_nat_gt (V / (ω * (φ e - φ z)))
  exact ⟨m, by rwa [div_lt_iff₀ hp] at hm⟩

theorem no_repugnant {ω e z : ℝ} (hω : 0 ≤ ω) (he : φ e ≤ φ z) (m : ℕ) : (m : ℝ) * (ω * (φ e - φ z)) ≤ 0 :=
  mul_nonpos_iff.2 (Or.inl ⟨Nat.cast_nonneg m, mul_nonpos_iff.2 (Or.inl ⟨hω, by linarith⟩)⟩)

theorem sadistic {ω e z : ℝ} (hω : 0 < ω) (he : φ e < φ z) (d : ℝ) :
    ∃ m : ℕ, (m : ℝ) * (ω * (φ e - φ z)) < ω * (φ d - φ z) := by
  have hn : ω * (φ e - φ z) < 0 := mul_neg_of_pos_of_neg hω (sub_neg.2 he)
  obtain ⟨m, hm⟩ := exists_nat_gt ((ω * (φ d - φ z)) / (ω * (φ e - φ z)))
  exact ⟨m, by rwa [div_lt_iff_of_neg hn] at hm⟩

theorem repugnant_or_sadistic (hφ : StrictMono φ) {ω : ℝ} (hω : 0 < ω) (n₀ z : ℝ) :
    (∀ e, n₀ < e → ∀ V, ∃ m : ℕ, V < m * (ω * (φ e - φ z))) ∨
      (∃ e, n₀ < e ∧ ∀ d, ∃ m : ℕ, (m : ℝ) * (ω * (φ e - φ z)) < ω * (φ d - φ z)) := by
  rcases le_or_gt z n₀ with h | h
  · exact Or.inl fun e he V => repugnant hω (hφ (h.trans_lt he)) V
  · exact Or.inr ⟨(n₀ + z) / 2, by linarith, fun d => sadistic hω (hφ (by linarith)) d⟩

theorem avg_no_repugnant {M M' a e : ℝ} (hM : 0 < M) (hM' : 0 < M') (he : φ e < φ a) :
    (M * φ a + M' * φ e) / (M + M') < φ a := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

theorem avg_sadistic : ((10 : ℝ) + 4 * 1) / (1 + 4) < (10 + (-1)) / (1 + 1) := by norm_num

theorem avg_not_separable : ((10 : ℝ) + 4) / 2 < 10 ∧ (2 : ℝ) < (2 + 4) / 2 := by norm_num

def PABetter [DecidableEq ι] (φ : ℝ → ℝ) (Q P : Prospect ι) : Prop :=
  (∀ i ∈ P.ex ∩ Q.ex, mean φ P i ≤ mean φ Q i) ∧ ∃ i ∈ P.ex ∩ Q.ex, mean φ P i < mean φ Q i

theorem pa_silent_disjoint [DecidableEq ι] {P Q : Prospect ι} (h : Disjoint P.ex Q.ex) : ¬ PABetter φ Q P ∧ ¬ PABetter φ P Q := by
  rw [Finset.disjoint_iff_inter_eq_empty] at h
  refine ⟨fun ⟨_, i, hi, _⟩ => by simp [h] at hi, fun ⟨_, i, hi, _⟩ => ?_⟩
  rw [Finset.inter_comm, h] at hi
  simp at hi

theorem pa_silent_creation [DecidableEq ι] {P Q : Prospect ι} {j : ι} (h : Adds φ P Q j) : ¬ PABetter φ P Q := by
  rintro ⟨_, i, hi, hlt⟩
  have hiP : i ∈ P.ex := by
    rw [Finset.mem_inter] at hi
    rcases Finset.mem_insert.1 (h.ex_eq ▸ hi.1) with rfl | hP
    · exact absurd hi.2 h.fresh
    · exact hP
  rw [h.same i hiP] at hlt
  exact lt_irrefl _ hlt

theorem veil_decides_nonidentity {P Q : Prospect ι} {i j : ι} (hP : P.ex = {i}) (hQ : Q.ex = {j}) (hσ : σ i = σ j)
    (hpos : 0 < σ j) (hlt : mean φ P i < mean φ Q j) (z : ℝ) :
    cl σ φ z P < cl σ φ z Q ∧ avg σ φ P < avg σ φ Q := by
  have h1 : cl σ φ z P = σ j * (mean φ P i - φ z) := by rw [cl, hP, Finset.sum_singleton, hσ]
  have h2 : cl σ φ z Q = σ j * (mean φ Q j - φ z) := by rw [cl, hQ, Finset.sum_singleton]
  have h3 : avg σ φ P = mean φ P i := by
    rw [avg, total, exMass, hP, Finset.sum_singleton, Finset.sum_singleton, hσ]; field_simp
  have h4 : avg σ φ Q = mean φ Q j := by
    rw [avg, total, exMass, hQ, Finset.sum_singleton, Finset.sum_singleton]; field_simp
  refine ⟨?_, by rw [h3, h4]; exact hlt⟩
  rw [h1, h2]
  nlinarith

theorem cl_create_change [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex)
    (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i) (z : ℝ) :
    cl σ φ z Q = cl σ φ z P + σ x * (mean φ Q x - mean φ P x) + σ j * (mean φ Q j - φ z) := by
  have hQ : ∑ i ∈ P.ex, σ i * (mean φ Q i - φ z) =
      σ x * (mean φ Q x - φ z) + ∑ i ∈ P.ex.erase x, σ i * (mean φ P i - φ z) := by
    rw [← Finset.add_sum_erase _ _ hx]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hs i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)]
  have hP : cl σ φ z P = σ x * (mean φ P x - φ z) + ∑ i ∈ P.ex.erase x, σ i * (mean φ P i - φ z) := by
    rw [cl, ← Finset.add_sum_erase _ _ hx]
  rw [cl, hex, Finset.sum_insert hj, hQ, hP]
  ring

theorem liberty_to_create [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j) (hgain : mean φ P x ≤ mean φ Q x) {z : ℝ} (hab : φ z ≤ mean φ Q j) :
    cl σ φ z P ≤ cl σ φ z Q := by
  rw [cl_create_change hx hj hex hs z]
  nlinarith [mul_nonneg hσx (sub_nonneg.2 hgain), mul_nonneg hσj (sub_nonneg.2 hab)]

theorem support_allows_creation [DecidableEq ι] (hφ : Monotone φ) {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j) {a g s w z : ℝ} (hPx : mean φ P x = φ a) (hQx : mean φ Q x = φ (a + g - s))
    (hQj : mean φ Q j = φ (w + s)) (hgs : s ≤ g) (hz : z ≤ w + s) : cl σ φ z P ≤ cl σ φ z Q :=
  liberty_to_create hx hj hex hs hσx hσj (by rw [hPx, hQx]; exact hφ (by linarith)) (by rw [hQj]; exact hφ hz)

theorem mandate_weakly_preferred [DecidableEq ι] {φ : ℝ → ℝ} (hφ : Chooser φ) {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex)
    (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    {a c u z : ℝ} (hPx : mean φ P x = φ a) (hQx : mean φ Q x = φ (a - c)) (hQj : mean φ Q j = φ u)
    (hc : 0 ≤ c) (hza : z ≤ a - c) (hcu : z + c ≤ u) (hσx : 0 ≤ σ x) (hσxj : σ x ≤ σ j) :
    cl σ φ z P ≤ cl σ φ z Q := by
  rw [cl_create_change hx hj hex hs z, hPx, hQx, hQj]
  have h1 : φ a - φ (a - c) ≤ φ (z + c) - φ z :=
    Contract.chooser_incr hφ hza (by linarith) (by ring)
  have h2 : φ (z + c) ≤ φ u := hφ.1 hcu
  have h3 : 0 ≤ φ a - φ (a - c) := sub_nonneg.2 (hφ.1 (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans (sub_le_sub_right h2 _)) hσx,
    mul_le_mul_of_nonneg_right hσxj (h3.trans (h1.trans (sub_le_sub_right h2 _)))]

theorem mandate_rejected_compelled [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j) (hloss : mean φ Q x ≤ mean φ P x) {z : ℝ} (hcc : mean φ Q j ≤ φ z) :
    cl σ φ z Q ≤ cl σ φ z P := by
  rw [cl_create_change hx hj hex hs z]
  nlinarith [mul_nonneg hσx (sub_nonneg.2 hloss), mul_nonneg hσj (sub_nonneg.2 hcc)]

theorem mandate_rejected_compelled_strict [DecidableEq ι] {P Q : Prospect ι} {x j : ι} (hx : x ∈ P.ex) (hj : j ∉ P.ex)
    (hex : Q.ex = insert j P.ex) (hs : ∀ i ∈ P.ex, i ≠ x → mean φ Q i = mean φ P i)
    (hσx : 0 < σ x) (hσj : 0 ≤ σ j) (hloss : mean φ Q x < mean φ P x) {z : ℝ} (hcc : mean φ Q j ≤ φ z) :
    cl σ φ z Q < cl σ φ z P := by
  rw [cl_create_change hx hj hex hs z]
  nlinarith [mul_pos hσx (sub_pos.2 hloss), mul_nonneg hσj (sub_nonneg.2 hcc)]

theorem family_splits_on_liberty : (0 : ℝ) < 1 * (4 - 0) ∧ ((10 : ℝ) + 4) / 2 < 10 := by norm_num

theorem per_being_pool_dilutes {R : ℝ} (hR : 0 < R) (n : ℕ) {k k' : ℕ} (hn : 0 < n + k) (hk : k < k') :
    R / (n + k') < R / (n + k) := by
  have h1 : (0 : ℝ) < n + k := by exact_mod_cast hn
  have hk' : (k : ℝ) < k' := by exact_mod_cast hk
  exact div_lt_div_of_pos_left hR h1 (by linarith)

end Pop

section Core

variable {W : World} {C : Contract W}

structure NeverCreated (C : Contract W) (z : ℝ) where
  created : C.Law → W.Being → Prop
  absent : ∀ l s b, ¬ created l b → C.welfare l s b = z

open Classical in

theorem value_eq_cl {z : ℝ} (N : NeverCreated C z) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
        (if N.created l b then φ (C.welfare l s b) - φ z else 0)) +
      (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b) * φ z := by
  rw [Contract.value, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · ring
  · rw [N.absent l s b h]; ring

theorem creation_below_rejected {z : ℝ} (N : NeverCreated C z) {lC lN : C.Law} {b : W.Being}
    (hN : lN ∈ C.feasible) (hnot : ¬ N.created lN b) (hle : ∀ s, C.welfare lC s b ≤ z)
    (hlt : ∃ s, C.welfare lC s b < z) (hrest : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) :
    C.Superior lN lC ∧ ¬ C.Justified lC := by
  obtain ⟨s₁, hs⟩ := hlt
  have hp : C.ParetoBetter lN lC := Contract.paretoBetter_of_one hrest
    (fun s => by rw [N.absent lN s b hnot]; exact hle s) ⟨s₁, by rw [N.absent lN s₁ b hnot]; exact hs⟩
  exact ⟨Contract.superior_of_paretoBetter hp, fun h => h.2 lN hN (Contract.superior_of_paretoBetter hp)⟩

theorem creation_below_floor_rejected {z t : ℝ} (N : NeverCreated C z) (hzt : t ≤ z) {lC lN : C.Law}
    {b : W.Being} (hN : lN ∈ C.feasible) (hnot : ¬ N.created lN b) (hb : ∀ s, C.welfare lC s b < t)
    (hrest : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) (s₀ : C.State) : ¬ C.Justified lC := by
  exact (creation_below_rejected N hN hnot (fun s => ((hb s).trans_le hzt).le)
    ⟨s₀, (hb s₀).trans_le hzt⟩ hrest).2

end Core

namespace CoreModel

def σC (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l = true ∧ b = 2 then 1 else 0

theorem σC_nonneg (l : Bool) (s : Fin 3) (b : Fin 3) : 0 ≤ σC l s b := by
  unfold σC; split_ifs <;> norm_num

noncomputable abbrev CC : Contract (Worlds.humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Bool Unit σC σC_nonneg (fun _ _ _ => ()) (fun l s b _ => -σC l s b)
    (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

def nc : NeverCreated CC 0 where
  created l b := l = true ∨ b ≠ 2
  absent l s b h := by
    simp only [not_or, not_not] at h
    obtain ⟨hl, hb⟩ := h
    show -σC l s b = 0
    simp [σC, hl]

theorem model_creation_rejected : ¬ CC.Justified true :=
  (creation_below_rejected nc (lN := false) (b := 2) (Set.mem_univ _) (by simp [nc])
    (fun s => by show -σC true s 2 ≤ 0; simp [σC])
    ⟨0, by show -σC true 0 2 < 0; simp [σC]⟩
    (fun s c hc => by show -σC true s c ≤ -σC false s c; simp [σC, hc])).2

def σD (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if b = 2 then (if l = true then 1 else 2) else 0

theorem σD_nonneg (l : Bool) (s : Fin 3) (b : Fin 3) : 0 ≤ σD l s b := by
  unfold σD; split_ifs <;> norm_num

noncomputable abbrev CD : Contract (Worlds.humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Bool Unit σD σD_nonneg (fun _ _ _ => ()) (fun l s b _ => -σD l s b)
    (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ _ => le_rfl)

def ncD : NeverCreated CD (-2) where
  created l b := l = true ∨ b ≠ 2
  absent l s b h := by
    simp only [not_or, not_not] at h
    obtain ⟨hl, hb⟩ := h
    show -σD l s b = -2
    simp [σD, hl, hb]

theorem level_needed : CD.Justified true ∧ ¬ CD.Justified false := by
  have hle : ∀ s b, CD.welfare false s b ≤ CD.welfare true s b := fun s b => by
    show -σD false s b ≤ -σD true s b
    unfold σD; split_ifs <;> simp_all
  refine ⟨⟨Set.mem_univ _, fun l _ => ?_⟩, fun h => h.2 true (Set.mem_univ _)
    (Contract.superior_of_paretoBetter ⟨hle, 0, 2, by show -σD false 0 2 < -σD true 0 2; simp [σD]⟩)⟩
  cases l
  · exact Contract.not_superior_of_le hle
  · exact Contract.not_superior_of_le fun _ _ => le_rfl

end CoreModel

section Abortion

variable {W : World} {C : Contract W}

theorem ban_before_onset_rejected {lA lB : C.Law} {x : W.Being} (hA : lA ∈ C.feasible)
    (hx : ∀ s, C.welfare lB s x ≤ C.welfare lA s x) (hgain : ∃ s, C.welfare lB s x < C.welfare lA s x)
    (hrest : ∀ s b, b ≠ x → C.welfare lB s b ≤ C.welfare lA s b) : ¬ C.Justified lB := fun h =>
  h.2 lA hA (Contract.superior_of_paretoBetter
    ⟨fun s b => by_cases (fun hb : b = x => hb ▸ hx s) (fun hb => hrest s b hb), hgain.imp fun _s hs => ⟨x, hs⟩⟩)

theorem protect_after_onset {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d)
    (hlow : b - d ≤ a - c) : φ a + φ (b - d) ≤ φ (a - c) + φ b := by
  have h1 : φ a - φ (a - c) ≤ φ (b - d + c) - φ (b - d) :=
    Contract.chooser_incr hφ hlow (by linarith) (by ring)
  have h2 : φ (b - d + c) ≤ φ b := hφ.1 (by linarith)
  linarith

theorem permit_when_burden_exceeds {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c)
    (hlow : a - c ≤ b - d) : φ (a - c) + φ b ≤ φ a + φ (b - d) := by
  have := protect_after_onset hφ hd hdc hlow
  linarith

theorem abortion_split : (1 : ℝ) + 1 < 0 + 3 ∧ min (0 : ℝ) 1 + min 3 1 < min 1 1 + min 1 1 := by norm_num

end Abortion

@[deprecated (since := "2026-12-11")] alias copiesOf := Contract.copiesOf
@[deprecated (since := "2026-12-11")] alias mem_copiesOf := Contract.mem_copiesOf
@[deprecated (since := "2026-12-11")] alias copiesOf_nonempty := Contract.copiesOf_nonempty
@[deprecated (since := "2026-12-11")] alias chance_eq_div := Contract.chance_eq_div
@[deprecated (since := "2026-12-11")] alias lmean := Contract.lmean
@[deprecated (since := "2026-12-11")] alias lmean_of_const := Contract.lmean_of_const
@[deprecated (since := "2026-12-11")] alias sum_chance_lineage := Contract.sum_chance_lineage
@[deprecated (since := "2026-12-11")] alias CopiesShareGen := Contract.CopiesShareGen
@[deprecated (since := "2026-12-11")] alias upto_closed := Contract.upto_closed
@[deprecated (since := "2026-12-11")] alias value_lineage := Contract.value_lineage
@[deprecated (since := "2026-12-11")] alias value_uniform := Contract.value_uniform

end Lex.Population
