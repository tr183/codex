import Lex.ChoicesSettled
import Lex.StopLoss
import Lex.VeilAnimals
import Lex.CriminalGaps
import Lex.Sanctions
import Lex.Checks

namespace Lex
namespace DerivedRMXI

open Finset Filter

section Floor

variable {W : World} {C : Contract W}

theorem justified_of_floor_cover {l : C.Law} (hl : l ∈ C.feasible) {m : ℝ} (hfl : ∀ s b, m ≤ C.welfare l s b)
    (hcover : ∀ l' ∈ C.feasible,
      (∃ s b, C.welfare l' s b < m) ∨ ∀ s b, C.welfare l' s b ≤ C.welfare l s b) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  rcases hcover l' hl' with h | h
  · exact Contract.not_superior_of_floor hfl h hsup
  · exact Contract.not_superior_of_le h hsup

open Classical in

theorem exposed_exists (E : Concentration.Exposure C) (hp : 0 < E.p) : ∃ s b, E.exposed s b := by
  obtain ⟨s0⟩ := E.inhabited
  obtain ⟨b0, -⟩ := C.some_bad s0
  by_contra hno
  push Not at hno
  have h0 : ∑ s ∈ C.states.filter (fun s => E.exposed s b0), C.prob s = 0 := by
    rw [Finset.filter_false_of_mem fun s _ => hno s b0, Finset.sum_empty]
  have hu := E.uniform b0
  have hM : 0 < ∑ s ∈ C.states, C.prob s := E.mass_pos
  have := mul_pos hp hM
  linarith

theorem riskier_below (E : Concentration.Exposure C) (hp : 0 < E.p) {lX : C.Law} {gX wX wY : ℝ}
    (hX : E.Gives lX gX wX) (hw : wX < wY) : ∃ s b, C.welfare lX s b < wY := by
  obtain ⟨s, b, h⟩ := exposed_exists E hp
  exact ⟨s, b, by rw [hX s b]; simpa [h] using hw⟩

theorem cautious_end_of_menu (E : Concentration.Exposure C) (hp : 0 < E.p) {lY : C.Law} {gY wY : ℝ}
    (hY : E.Gives lY gY wY) (hYf : lY ∈ C.feasible) (hYY : wY ≤ gY)
    (hmenu : ∀ l ∈ C.feasible, (∃ g w, E.Gives l g w ∧ w < wY) ∨ ∀ s b, C.welfare l s b ≤ C.welfare lY s b) :
    C.Justified lY := by
  refine justified_of_floor_cover hYf (m := wY) (fun s b => ?_) fun l hl => ?_
  · rw [hY s b]
    split_ifs <;> linarith
  · rcases hmenu l hl with ⟨g, w, hg, hw⟩ | h
    · exact Or.inl (riskier_below E hp hg hw)
    · exact Or.inr h

theorem control_justified_wide (E : Concentration.Exposure C) (hp : 0 < E.p) {lX : C.Law} {v c : ℝ}
    (hX : E.Gives lX (v - c) (v - c)) (hXf : lX ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, (∃ g w, E.Gives l g w ∧ w < v - c) ∨ ∀ s b, C.welfare l s b ≤ C.welfare lX s b) :
    C.Justified lX :=
  cautious_end_of_menu E hp hX hXf le_rfl hmenu

theorem liability_below_control {v c H : ℝ} (h : c < H) : v - H < v - c := by linarith

theorem prohibition_justified_wide (E : Concentration.Exposure C) (hp : 0 < E.p) {lP : C.Law} {v V : ℝ}
    (hP : E.Gives lP (v - V) (v - V)) (hPf : lP ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, (∃ g w, E.Gives l g w ∧ w < v - V) ∨ ∀ s b, C.welfare l s b ≤ C.welfare lP s b) :
    C.Justified lP :=
  cautious_end_of_menu E hp hP hPf le_rfl hmenu

theorem split_market_justified_wide (E : Concentration.Exposure C) (hp : 0 < E.p) {lN : C.Law} {Bm Dm : ℝ}
    (hN : E.Gives lN Bm (Bm - Dm)) (hNf : lN ∈ C.feasible) (hDm : 0 ≤ Dm)
    (hmenu : ∀ l ∈ C.feasible, (∃ g w, E.Gives l g w ∧ w < Bm - Dm) ∨ ∀ s b, C.welfare l s b ≤ C.welfare lN s b) :
    C.Justified lN :=
  cautious_end_of_menu E hp hN hNf (by linarith) hmenu

theorem monopoly_below_split {B₁ r Bm D₁ Dm : ℝ} (h : B₁ - r - Bm < D₁ - Dm) : B₁ - r - D₁ < Bm - Dm := by linarith

theorem split_control_justified_wide (E : Concentration.Exposure C) (hp : 0 < E.p) {lS : C.Law} {G κ Ds : ℝ}
    (hS : E.Gives lS (G - κ) (G - κ - Ds)) (hSf : lS ∈ C.feasible) (hDs : 0 ≤ Ds)
    (hmenu : ∀ l ∈ C.feasible,
      (∃ g w, E.Gives l g w ∧ w < G - κ - Ds) ∨ ∀ s b, C.welfare l s b ≤ C.welfare lS s b) :
    C.Justified lS :=
  cautious_end_of_menu E hp hS hSf (by linarith) hmenu

theorem concentrated_below_split {G κ D Ds : ℝ} (h : κ < D - Ds) : G - D < G - κ - Ds := by linarith

end Floor

section Util

variable {W : World} {C : Contract W}

theorem utilitarian_end_of_menu (E : Concentration.Exposure C) {lX : C.Law} {gX wX : ℝ} (hX : E.Gives lX gX wX)
    (hXf : lX ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l ≠ lX → ∃ g w, E.Gives l g w ∧ Concentration.lv id E.p g w <
      Concentration.lv id E.p gX wX) :
    C.Justified lX := by
  refine Checks.justified_of_util_best hXf fun l hl hne => ?_
  obtain ⟨g, w, hg, hlt⟩ := hmenu l hl hne
  exact (E.strict_iff hX hg id).2 hlt

end Util

section Vetting

theorem vetting_removal_iff {ι : Type*} (s : Finset ι) {w L : ℝ} (π H : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (hL : 0 ≤ L) (hH : ∀ i ∈ s, L ≤ H i) (hpos : ∀ i ∈ s, 0 < H i) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ w + ∑ i ∈ s, (π i * φ (w - H i) + (1 - π i) * φ w) ≤
      φ (w - L) + ∑ _i ∈ s, φ w) ↔ L ≤ ∑ i ∈ s, π i * H i :=
  ChoicesSettled.confinement_many s π H hπ hL hH hpos

theorem vetting_ends {ι : Type*} (s : Finset ι) {w L : ℝ} (H : ι → ℝ) (hL : 0 ≤ L) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (w - L) + ∑ _i ∈ s, φ w ≤ φ w + ∑ i ∈ s, ((0 : ℝ) * φ (w - H i) + (1 - 0) * φ w) := by
  have h1 : φ (w - L) ≤ φ w := hφ.1 (by linarith)
  have h2 : ∑ i ∈ s, ((0 : ℝ) * φ (w - H i) + (1 - 0) * φ w) = ∑ _i ∈ s, φ w :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem vetting_ends_strict {ι : Type*} (s : Finset ι) {w L : ℝ} (H : ι → ℝ) (hL : 0 < L) :
    id (w - L) + ∑ _i ∈ s, id w < id w + ∑ i ∈ s, ((0 : ℝ) * id (w - H i) + (1 - 0) * id w) := by
  have h2 : ∑ i ∈ s, ((0 : ℝ) * id (w - H i) + (1 - 0) * id w) = ∑ _i ∈ s, id w :=
    Finset.sum_congr rfl fun i _ => by ring
  simp only [id] at h2 ⊢
  linarith

theorem vetting_review_prefers {ι : Type*} (s : Finset ι) (a w h k : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {φ : ℝ → ℝ}
    (hφ : Chooser φ) :
    (∑ i ∈ s, a i * φ (w i) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0)) ∧
      ∑ i ∈ s, a i * φ (w i + (h i - k i)) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0) :=
  ChoicesSettled.request_prefers s a w h k ha hφ

end Vetting

section Proceeds

theorem proceeds_many_iff {ι : Type*} (S : Finset ι) (a : ι → ℝ) (X Y : ι → ℝ) :
    (∀ φ, Chooser φ → ∑ i ∈ S, a i * φ (Y i) ≤ ∑ i ∈ S, a i * φ (X i)) ↔
      ∀ t ∈ S.image X ∪ S.image Y, ∑ i ∈ S, a i * min (Y i) t ≤ ∑ i ∈ S, a i * min (X i) t :=
  StopLoss.chooser_le_iff_stopLoss_of_breakpoints S a X Y

theorem others_cancel {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (X Y : ι → ℝ) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ S) (hij : i ≠ j) (hrest : ∀ k ∈ S, k ≠ i → k ≠ j → X k = Y k) (φ : ℝ → ℝ) :
    ∑ k ∈ S, a k * φ (Y k) ≤ ∑ k ∈ S, a k * φ (X k) ↔
      a i * φ (Y i) + a j * φ (Y j) ≤ a i * φ (X i) + a j * φ (X j) := by
  have hj' : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have split : ∀ Z : ι → ℝ, ∑ k ∈ S, a k * φ (Z k) =
      a i * φ (Z i) + a j * φ (Z j) + ∑ k ∈ (S.erase i).erase j, a k * φ (Z k) := fun Z => by
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase (S.erase i) _ hj']
    ring
  have hr : ∑ k ∈ (S.erase i).erase j, a k * φ (X k) = ∑ k ∈ (S.erase i).erase j, a k * φ (Y k) :=
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hkj, hk'⟩ := Finset.mem_erase.1 hk
      obtain ⟨hki, hkS⟩ := Finset.mem_erase.1 hk'
      rw [hrest k hkS hki hkj]
  rw [split X, split Y, hr]
  constructor <;> intro h <;> linarith

theorem proceeds_many_equal {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) (X Y : ι → ℝ) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hrest : ∀ k ∈ S, k ≠ i → k ≠ j → X k = Y k) {c : ℝ} (hc : 0 < c)
    (hai : a i = c) (haj : a j = c) :
    (∀ φ, Chooser φ → ∑ k ∈ S, a k * φ (Y k) ≤ ∑ k ∈ S, a k * φ (X k)) ↔
      min (Y i) (Y j) ≤ min (X i) (X j) ∧ Y i + Y j ≤ X i + X j := by
  have key : (∀ φ : ℝ → ℝ, Chooser φ → ∑ k ∈ S, a k * φ (Y k) ≤ ∑ k ∈ S, a k * φ (X k)) ↔
      ∀ φ : ℝ → ℝ, Chooser φ → φ ((![Y i, Y j] : Fin 2 → ℝ) 0) + φ ((![Y i, Y j] : Fin 2 → ℝ) 1) ≤
        φ ((![X i, X j] : Fin 2 → ℝ) 0) + φ ((![X i, X j] : Fin 2 → ℝ) 1) := by
    refine forall_congr' fun φ => imp_congr_right fun _ => ?_
    rw [others_cancel S a X Y hi hj hij hrest φ, hai, haj]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h
      have : c * (φ (Y i) + φ (Y j)) ≤ c * (φ (X i) + φ (X j)) := by linarith
      exact le_of_mul_le_mul_left this hc
    · intro h
      nlinarith
  rw [key, VeilAnimals.two_point_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

end Proceeds

section Payers

variable {W : World} {C : Contract W} (P : CriminalGaps.FundN C)

open Classical in

theorem raise_prefers_iff_unequal {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hguilty : ∀ s, P.convicted F s → P.commits F s) (hsome : ∃ s, P.convicted F s) {q : W.Being → ℝ}
    (hq : ∀ j ∈ P.payers, P.wP j - P.share j * (P.harm - F) = q j) :
    C.Prefers (P.law F') (P.law F) ↔ ∀ φ, Chooser φ →
      φ (P.wO - F) + ∑ j ∈ P.payers, φ (q j) ≤
        φ (P.wO - F') + ∑ j ∈ P.payers, φ (q j + P.share j * (F' - F)) := by
  set D : (ℝ → ℝ) → ℝ := fun φ => (φ (P.wO - F') - φ (P.wO - F)) +
    ∑ j ∈ P.payers, (φ (q j + P.share j * (F' - F)) - φ (q j)) with hD
  set m := ∑ s ∈ C.states.filter (P.convicted F), C.prob s with hm
  have hstate : ∀ φ : ℝ → ℝ, ∀ s, C.prob s * ((φ (P.off F' s) - φ (P.off F s)) +
      ∑ j ∈ P.payers, (φ (P.pay F' s j) - φ (P.pay F s j))) =
      if P.convicted F s then C.prob s * D φ else 0 := by
    intro φ s
    by_cases h : P.convicted F s
    · simp only [h, ↓reduceIte, hD]
      have e1 : P.off F' s = P.wO - F' := by simp [CriminalGaps.FundN.off, (hv s).2 h]
      have e2 : P.off F s = P.wO - F := by simp [CriminalGaps.FundN.off, h]
      have e3 : ∀ j ∈ P.payers, P.pay F s j = q j := fun j hj => by
        rw [← hq j hj]; simp [CriminalGaps.FundN.pay, h, hguilty s h]
      have e4 : ∀ j ∈ P.payers, P.pay F' s j = q j + P.share j * (F' - F) := fun j hj => by
        rw [← hq j hj]
        simp only [CriminalGaps.FundN.pay, (hv s).2 h, (hc s).2 (hguilty s h), ↓reduceIte]
        ring
      rw [e1, e2, Finset.sum_congr rfl fun j hj => by rw [e3 j hj, e4 j hj]]
    · simp only [h, ↓reduceIte]
      have h' : ¬ P.convicted F' s := fun h' => h ((hv s).1 h')
      have e1 : P.off F' s = P.off F s := by simp [CriminalGaps.FundN.off, h, h']
      have e2 : ∀ j ∈ P.payers, P.pay F' s j = P.pay F s j := fun j _ => by
        simp [CriminalGaps.FundN.pay, h, h', hc s]
      rw [e1, Finset.sum_congr rfl fun j hj => by rw [e2 j hj]]
      simp
  have hdelta : ∀ φ, Contract.delta C (insert P.offender P.payers) φ (P.law F') (P.law F) =
      C.chance P.offender * (m * D φ) := by
    intro φ
    rw [P.delta_eq hF hF' φ, Finset.sum_congr rfl fun s _ => hstate φ s, ← Finset.sum_filter, hm,
      Finset.sum_mul]
  have hm0 : 0 < m := by
    obtain ⟨s0, h0⟩ := hsome
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s0, Finset.mem_filter.2 ⟨C.mem_states s0, h0⟩⟩
  have hpos : 0 < C.chance P.offender * m := mul_pos (C.chance_pos _) hm0
  rw [BurdensFunds.prefers_iff_delta _ (P.outside hF hF')]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  rw [hdelta φ, ← mul_assoc]
  have hsplit : D φ = (φ (P.wO - F') + ∑ j ∈ P.payers, φ (q j + P.share j * (F' - F))) -
      (φ (P.wO - F) + ∑ j ∈ P.payers, φ (q j)) := by
    rw [hD]
    dsimp only
    rw [Finset.sum_sub_distrib]
    ring
  constructor
  · intro h
    have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ C.chance P.offender * m * D φ) hpos
    rw [hsplit] at this
    linarith
  · intro h
    refine mul_nonneg hpos.le ?_
    rw [hsplit]
    linarith

open Classical in

theorem raise_prefers_iff_cutoffs {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines)
    (hc : ∀ s, P.commits F' s ↔ P.commits F s) (hv : ∀ s, P.convicted F' s ↔ P.convicted F s)
    (hguilty : ∀ s, P.convicted F s → P.commits F s) (hsome : ∃ s, P.convicted F s) {q : W.Being → ℝ}
    (hq : ∀ j ∈ P.payers, P.wP j - P.share j * (P.harm - F) = q j) :
    C.Prefers (P.law F') (P.law F) ↔
      ∀ t ∈ (insert P.offender P.payers).image
          (fun b => if b = P.offender then P.wO - F' else q b + P.share b * (F' - F)) ∪
        (insert P.offender P.payers).image (fun b => if b = P.offender then P.wO - F else q b),
        ∑ b ∈ insert P.offender P.payers, 1 * min (if b = P.offender then P.wO - F else q b) t ≤
          ∑ b ∈ insert P.offender P.payers,
            1 * min (if b = P.offender then P.wO - F' else q b + P.share b * (F' - F)) t := by
  rw [raise_prefers_iff_unequal P hF hF' hc hv hguilty hsome hq,
    ← StopLoss.chooser_le_iff_stopLoss_of_breakpoints]
  have hne : ∀ j ∈ P.payers, j ≠ P.offender := fun j hj h => P.off_not_mem (h ▸ hj)
  have e : ∀ (f : ℝ → ℝ) (x : ℝ) (y : W.Being → ℝ),
      ∑ b ∈ insert P.offender P.payers, 1 * f (if b = P.offender then x else y b) =
        f x + ∑ j ∈ P.payers, f (y j) := fun f x y => by
    rw [Finset.sum_insert P.off_not_mem]
    simp only [↓reduceIte, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp only [hne j hj, ↓reduceIte]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  rw [e φ, e φ]

end Payers

section Terms

variable {W : World} {C : Contract W}

theorem deters_same_above_max {ι : Type*} (cls : Finset ι) (g : ι → ℝ) {gmax p v t t' : ℝ} (hpv : 0 < p * v)
    (hmax : ∀ i ∈ cls, g i ≤ gmax) (ht : gmax / (p * v) ≤ t) (htt : t ≤ t') :
    ∀ i ∈ cls, (g i ≤ p * (v * t) ↔ g i ≤ p * (v * t')) := by
  have h1 : gmax ≤ p * (v * t) := (Sanctions.term_deters_iff hpv).2 ht
  have h2 : p * (v * t) ≤ p * (v * t') := by
    have : (p * v) * t ≤ (p * v) * t' := mul_le_mul_of_nonneg_left htt hpv.le
    simpa [mul_assoc] using this
  intro i hi
  exact ⟨fun _ => (hmax i hi).trans (h1.trans h2), fun _ => (hmax i hi).trans h1⟩

theorem term_above_class_max_not_justified {ι : Type*} (L : Contract.Ledger C) {lS lL : C.Law} (hl : lS ∈ C.feasible)
    (cls : Finset ι) (g : ι → ℝ) {gmax p v t t' : ℝ} (hpv : 0 < p * v) (hv : 0 < v)
    (hmax : ∀ i ∈ cls, g i ≤ gmax) (ht : gmax / (p * v) ≤ t) (htt : t < t')
    (hconduct : (∀ i ∈ cls, (g i ≤ p * (v * t) ↔ g i ≤ p * (v * t'))) → C.act lS = C.act lL)
    (hr : ∀ s b, L.receipt lS s b = L.receipt lL s b) {conv : C.State → W.Being → Prop}
    (hS : ∀ s b, conv s b → L.burden lS s b = v * t) (hL : ∀ s b, conv s b → L.burden lL s b = v * t')
    (hN : ∀ s b, ¬ conv s b → L.burden lL s b = L.burden lS s b) (hex : ∃ s b, conv s b) :
    ¬ C.Justified lL :=
  Sanctions.longer_term_not_justified L hl (hconduct (deters_same_above_max cls g hpv hmax ht htt.le)) hr hv htt
    hS hL hN hex

theorem longer_deters_more_below_max {gmax p v t : ℝ} (hpv : 0 < p * v) (ht : t < gmax / (p * v)) :
    ¬ gmax ≤ p * (v * t) ∧ gmax ≤ p * (v * (gmax / (p * v))) := by
  constructor
  · rw [Sanctions.term_deters_iff hpv]
    exact not_le.2 ht
  · exact (Sanctions.term_deters_iff hpv).2 le_rfl

end Terms

section Status

theorem status_targeting_iff {ι : Type*} (s : Finset ι) {w L : ℝ} (π H : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (hL : 0 ≤ L) (hH : ∀ i ∈ s, L ≤ H i) (hpos : ∀ i ∈ s, 0 < H i) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ w + ∑ i ∈ s, (π i * φ (w - H i) + (1 - π i) * φ w) ≤
      φ (w - L) + ∑ _i ∈ s, φ w) ↔ L ≤ ∑ i ∈ s, π i * H i :=
  ChoicesSettled.confinement_many s π H hπ hL hH hpos

theorem status_targeting_util_lt {ι : Type*} (s : Finset ι) {w L : ℝ} (π H : ι → ℝ)
    (h : ∑ i ∈ s, π i * H i < L) :
    id (w - L) + ∑ _i ∈ s, id w < id w + ∑ i ∈ s, (π i * id (w - H i) + (1 - π i) * id w) := by
  simp only [id]
  have e : ∑ i ∈ s, (π i * (w - H i) + (1 - π i) * w) = ∑ _i ∈ s, w - ∑ i ∈ s, π i * H i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linarith

end Status

end DerivedRMXI
end Lex
