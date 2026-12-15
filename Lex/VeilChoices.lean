import Lex.Catastrophe
import Lex.CriminalGaps

open Finset Filter

namespace VeilChoices

open Lex

section Dignity

variable {ι : Type*} [Fintype ι]

def V (φ : ℝ → ℝ) (w : ι → ℝ) : ℝ := ∑ i, φ (w i)

def Rejects (w w' : ι → ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → V φ w ≤ V φ w') ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ V φ w < V φ w'

structure Degradation (ι : Type*) where
  base : ι → ℝ
  gain : ι → ℝ
  loss : ι → ℝ
  concern : ι → ℝ
  gain_nonneg : ∀ i, 0 ≤ gain i
  concern_nonneg : ∀ i, 0 ≤ concern i

namespace Degradation

variable (D : Degradation ι)

def net (i : ι) : ℝ := D.gain i - D.loss i - D.concern i

def ban : ι → ℝ := D.base

def permit (i : ι) : ℝ := D.base i + D.net i

theorem sum_net : ∑ i, D.net i = ∑ i, D.gain i - ∑ i, (D.loss i + D.concern i) := by
  simp only [net, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end Degradation

theorem exists_gain_slope {φ : ℝ → ℝ} (hφ : Chooser φ) (b d : ι → ℝ) (hg : ∃ i, 0 < d i) :
    ∃ i0, 0 < d i0 ∧ ∃ s, s = (φ (b i0 + d i0) - φ (b i0)) / d i0 ∧ 0 ≤ s ∧
      ∀ i, 0 < d i → φ (b i + d i) - φ (b i) ≤ s * d i := by
  classical
  set P := univ.filter fun i => 0 < d i with hP
  have hPne : P.Nonempty := by
    obtain ⟨i, hi⟩ := hg
    exact ⟨i, by simp [hP, hi]⟩
  obtain ⟨i0, hi0P, hs⟩ := Finset.exists_mem_eq_sup' hPne (fun i => (φ (b i + d i) - φ (b i)) / d i)
  have hd0 : 0 < d i0 := by simpa [hP] using hi0P
  refine ⟨i0, hd0, _, hs, ?_, fun i hi => ?_⟩
  · rw [hs]
    exact div_nonneg (sub_nonneg.2 (hφ.1 (by linarith))) hd0.le
  · have hle : (φ (b i + d i) - φ (b i)) / d i ≤ P.sup' hPne (fun i => (φ (b i + d i) - φ (b i)) / d i) :=
      Finset.le_sup' (f := fun i => (φ (b i + d i) - φ (b i)) / d i) (by simp [hP, hi])
    calc φ (b i + d i) - φ (b i) = (φ (b i + d i) - φ (b i)) / d i * d i := (div_mul_cancel₀ _ hi.ne').symm
      _ ≤ _ * d i := mul_le_mul_of_nonneg_right hle hi.le

theorem sum_le_of_separated {φ : ℝ → ℝ} (hφ : Chooser φ) (b d : ι → ℝ)
    (hsep : ∀ i j, 0 < d i → d j < 0 → b j ≤ b i) (hsum : ∑ i, d i ≤ 0) :
    ∑ i, φ (b i + d i) ≤ ∑ i, φ (b i) := by
  have := Chooser.sum_chooser_le_of_noCross (S := Finset.univ) (w := fun _ => (1 : ℝ)) (x := b)
    (y := fun i => b i + d i) (fun _ _ => zero_le_one) (fun i _ j _ hi hj => hsep i j (by linarith) (by linarith))
    (by simp only [one_mul, Finset.sum_add_distrib]; linarith) hφ
  simpa only [one_mul] using this

theorem strictMono_of_strictConcave {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictConcaveOn ℝ Set.univ φ) {x y : ℝ}
    (hxy : x < y) : φ x < φ y := by
  rcases (hφ.1 hxy.le).lt_or_eq with h | h
  · exact h
  · exfalso
    have hc := hs.2 (Set.mem_univ x) (Set.mem_univ y) hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have hm : φ (1 / 2 * x + 1 / 2 * y) ≤ φ y := hφ.1 (by linarith)
    rw [h] at hc
    linarith

theorem exists_loser (d : ι → ℝ) (hsum : ∑ i, d i ≤ 0) (hne : ∃ i, d i ≠ 0) : ∃ j, d j < 0 := by
  by_contra h
  push Not at h
  have h0 : ∑ i, d i = 0 := le_antisymm hsum (Finset.sum_nonneg fun i _ => h i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i] at h0
  obtain ⟨i, hi⟩ := hne
  exact hi (h0 i (mem_univ i))

theorem sum_lt_of_equal_base {φ : ℝ → ℝ} (hφ : Chooser φ) (hsc : StrictConcaveOn ℝ Set.univ φ) (β : ℝ)
    (d : ι → ℝ) (hsum : ∑ i, d i ≤ 0) (hne : ∃ i, d i ≠ 0) :
    ∑ i, φ (β + d i) < ∑ _i : ι, φ β := by
  obtain ⟨j, hj⟩ := exists_loser d hsum hne
  by_cases hg : ∃ i, 0 < d i
  · obtain ⟨i0, hd0, s, hs, hs0, hgain⟩ := exists_gain_slope hφ (fun _ => β) d hg
    have hle : ∀ i, φ (β + d i) - φ β ≤ s * d i := by
      intro i
      rcases lt_trichotomy (d i) 0 with hneg | hz | hpos
      · have hsl := Lex.Catastrophe.slope_le hφ.2 (show β + d i < β by linarith) le_rfl
          (show β ≤ β + d i0 by linarith)
        have e : φ (β + d i0) - φ β = s * d i0 := by rw [hs]; exact (div_mul_cancel₀ _ hd0.ne').symm
        rw [e] at hsl
        have h1 : d i0 * (s * -d i) ≤ d i0 * (φ β - φ (β + d i)) := by nlinarith [hsl]
        have := le_of_mul_le_mul_left h1 hd0
        linarith
      · rw [hz]; simp
      · exact hgain i hpos
    have hlt : φ (β + d j) - φ β < s * d j := by
      have hsl := hsc.slope_anti_adjacent (Set.mem_univ (β + d j)) (Set.mem_univ (β + d i0))
        (show β + d j < β by linarith) (show β < β + d i0 by linarith)
      have e1 : β + d i0 - β = d i0 := by ring
      have e2 : β - (β + d j) = -d j := by ring
      rw [e1, e2, ← hs, lt_div_iff₀ (by linarith)] at hsl
      linarith
    have h1 := Finset.sum_lt_sum (fun i (_ : i ∈ (univ : Finset ι)) => hle i) ⟨j, mem_univ j, hlt⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have h2 : s * ∑ i, d i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hsum
    linarith
  · push Not at hg
    exact Finset.sum_lt_sum (fun i _ => hφ.1 (by linarith [hg i]))
      ⟨j, mem_univ j, strictMono_of_strictConcave hφ hsc (by linarith)⟩

theorem ban_every_chooser_of_losers_lower (D : Degradation ι)
    (hsep : ∀ i j, 0 < D.net i → D.net j < 0 → D.base j ≤ D.base i)
    (htot : ∑ i, D.gain i ≤ ∑ i, (D.loss i + D.concern i)) :
    ∀ φ : ℝ → ℝ, Chooser φ → V φ D.permit ≤ V φ D.ban := by
  intro φ hφ
  have hsum : ∑ i, D.net i ≤ 0 := by rw [D.sum_net]; linarith
  exact sum_le_of_separated hφ D.base D.net hsep hsum

theorem ban_every_chooser (D : Degradation ι) {β : ℝ} (hb : ∀ i, D.base i = β)
    (htot : ∑ i, D.gain i ≤ ∑ i, (D.loss i + D.concern i)) :
    (∀ φ : ℝ → ℝ, Chooser φ → V φ D.permit ≤ V φ D.ban) ∧
      ((∃ i, D.net i ≠ 0) →
        (∀ φ : ℝ → ℝ, Chooser φ → StrictConcaveOn ℝ Set.univ φ → V φ D.permit < V φ D.ban) ∧
          Rejects D.permit D.ban) := by
  have hweak := ban_every_chooser_of_losers_lower D (fun i j _ _ => by rw [hb i, hb j]) htot
  have hsum : ∑ i, D.net i ≤ 0 := by rw [D.sum_net]; linarith
  have hp : ∀ i, D.permit i = β + D.net i := fun i => by simp [Degradation.permit, hb i]
  have hban : ∀ i, D.ban i = β := hb
  refine ⟨hweak, fun hne => ⟨fun φ hφ hsc => ?_, hweak, fun x => min x β, chooser_min β, ?_⟩⟩
  · simp only [V, hp, hban]
    exact sum_lt_of_equal_base hφ hsc β D.net hsum hne
  · obtain ⟨j, hj⟩ := exists_loser D.net hsum hne
    simp only [V, hp, hban]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · rw [min_self]; exact min_le_right _ _
    · rw [min_self, min_eq_left (by linarith)]; linarith

theorem losers_higher_counterexample :
    ∃ D : Degradation (Fin 2), ∑ i, D.gain i ≤ ∑ i, (D.loss i + D.concern i) ∧ D.base 0 < D.base 1 ∧
      0 < D.net 0 ∧ D.net 1 < 0 ∧ V (fun x => min x 1) D.ban < V (fun x => min x 1) D.permit := by
  refine ⟨⟨![0, 10], ![1, 0], ![0, 1], fun _ => 0, fun i => by fin_cases i <;> simp, fun _ => le_rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Degradation.net, Degradation.ban, Degradation.permit, V, Fin.sum_univ_two]

theorem ban_split_when_gain_exceeds (D : Degradation ι) {β : ℝ} (hb : ∀ i, D.base i = β)
    (htot : ∑ i, (D.loss i + D.concern i) < ∑ i, D.gain i) (hlose : ∃ j, D.net j < 0) :
    V id D.ban < V id D.permit ∧ V (fun x => min x β) D.permit < V (fun x => min x β) D.ban ∧
      ¬ Rejects D.ban D.permit ∧ ¬ Rejects D.permit D.ban := by
  have hsum : 0 < ∑ i, D.net i := by rw [D.sum_net]; linarith
  have hp : ∀ i, D.permit i = β + D.net i := fun i => by simp [Degradation.permit, hb i]
  have hban : ∀ i, D.ban i = β := hb
  have hu : V id D.ban < V id D.permit := by
    simp only [V, hp, hban, id, Finset.sum_add_distrib]
    linarith
  have hm : V (fun x => min x β) D.permit < V (fun x => min x β) D.ban := by
    obtain ⟨j, hj⟩ := hlose
    simp only [V, hp, hban]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ j, ?_⟩
    · rw [min_self]; exact min_le_right _ _
    · rw [min_self, min_eq_left (by linarith)]; linarith
  refine ⟨hu, hm, fun h => ?_, fun h => ?_⟩
  · have := h.1 _ (chooser_min β)
    linarith
  · have := h.1 id chooser_id
    linarith

theorem consented_ban_rejected (D : Degradation ι) (hcons : ∀ i, D.loss i ≤ 0) (hnc : ∀ i, D.concern i = 0)
    (hg : ∃ i, 0 < D.gain i) :
    (∀ i, D.ban i ≤ D.permit i) ∧ (∀ φ : ℝ → ℝ, StrictMono φ → V φ D.ban < V φ D.permit) ∧
      Rejects D.ban D.permit := by
  have hle : ∀ i, D.ban i ≤ D.permit i := fun i => by
    simp only [Degradation.ban, Degradation.permit, Degradation.net, hnc i]
    linarith [D.gain_nonneg i, hcons i]
  obtain ⟨j, hj⟩ := hg
  have hlt : D.ban j < D.permit j := by
    simp only [Degradation.ban, Degradation.permit, Degradation.net, hnc j]
    linarith [hcons j]
  have hstrict : ∀ φ : ℝ → ℝ, StrictMono φ → V φ D.ban < V φ D.permit := fun φ hφ =>
    Finset.sum_lt_sum (fun i _ => hφ.monotone (hle i)) ⟨j, mem_univ j, hφ hlt⟩
  exact ⟨hle, hstrict, fun φ hφ => Finset.sum_le_sum fun i _ => hφ.1 (hle i), id, chooser_id,
    hstrict id strictMono_id⟩

def welfareOf {Act Bel : Type*} (u : ι → Act → ℝ) (o : ι → Act × Bel) : ι → ℝ := fun i => u i (o i).1

theorem secret_counts {Act Bel : Type*} (u : ι → Act → ℝ) (o o' : ι → Act × Bel)
    (hact : ∀ i, (o i).1 = (o' i).1) :
    welfareOf u o = welfareOf u o' ∧ (∀ φ : ℝ → ℝ, V φ (welfareOf u o) = V φ (welfareOf u o')) ∧
      ∀ w : ι → ℝ, (Rejects (welfareOf u o) w ↔ Rejects (welfareOf u o') w) ∧
        (Rejects w (welfareOf u o) ↔ Rejects w (welfareOf u o')) := by
  have he : welfareOf u o = welfareOf u o' := funext fun i => by simp only [welfareOf, hact i]
  exact ⟨he, fun φ => by rw [he], fun w => by rw [he]; exact ⟨Iff.rfl, Iff.rfl⟩⟩

def uM : Fin 2 → Bool → ℝ := fun i a => if a then (if i = 0 then 1 else -2) else 0

def uHedonic : Fin 2 → Bool × Bool → ℝ := fun i s => if s.1 then (if i = 0 then 1 else if s.2 then -2 else 0) else 0

theorem secret_counts_model :
    let secret : Fin 2 → Bool × Bool := fun _ => (true, false)
    let known : Fin 2 → Bool × Bool := fun _ => (true, true)
    let none : Fin 2 → Bool × Bool := fun _ => (false, false)
    secret ≠ known ∧ welfareOf uM secret = welfareOf uM known ∧ Rejects (welfareOf uM secret) (welfareOf uM none) ∧
      Rejects (welfareOf uM known) (welfareOf uM none) ∧
      Rejects (fun i => uHedonic i (none i)) (fun i => uHedonic i (secret i)) := by
  intro secret known none
  have hs : welfareOf uM secret = ![1, -2] := by
    funext i; fin_cases i <;> simp [welfareOf, uM, secret]
  have hk : welfareOf uM known = ![1, -2] := by
    funext i; fin_cases i <;> simp [welfareOf, uM, known]
  have hn : welfareOf uM none = ![0, 0] := by
    funext i; fin_cases i <;> simp [welfareOf, uM, none]
  have hrej : Rejects (![1, -2] : Fin 2 → ℝ) ![0, 0] := by
    let D : Degradation (Fin 2) := ⟨fun _ => 0, ![1, 0], ![0, 2], fun _ => 0,
      fun i => by fin_cases i <;> simp, fun _ => le_rfl⟩
    have h := ban_every_chooser D (β := 0) (fun _ => rfl) (by norm_num [D, Fin.sum_univ_two])
    have hne : ∃ i, D.net i ≠ 0 := ⟨1, by simp [D, Degradation.net]⟩
    have hp : D.permit = ![1, -2] := by
      funext i; fin_cases i <;> simp [D, Degradation.permit, Degradation.net]
    have hb : D.ban = ![0, 0] := by
      funext i; fin_cases i <;> simp [D, Degradation.ban]
    have := (h.2 hne).2
    rwa [hp, hb] at this
  refine ⟨fun h => ?_, hs.trans hk.symm, ?_, ?_, ?_⟩
  · have := congrFun h 0
    simp [secret, known] at this
  · rw [hs, hn]; exact hrej
  · rw [hk, hn]; exact hrej
  · refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · simp only [V, Fin.sum_univ_two, uHedonic, none, secret]
      norm_num
      exact hφ.1 (by norm_num)
    · simp only [V, Fin.sum_univ_two, uHedonic, none, secret, id]
      norm_num

end Dignity

section Retroactivity

open Lex.Catastrophe

def desValue (φ : ℝ → ℝ) (c q : ℕ → ℝ) (β h H : ℝ) (T : ℕ) : ℝ :=
  ∑ n ∈ range (T + 1), c n * lv φ (q n) (β + h) (β + h - H)

def annValue (φ : ℝ → ℝ) (c : ℕ → ℝ) (β : ℝ) (T : ℕ) : ℝ := ∑ n ∈ range (T + 1), c n * φ β

theorem entrenching_abuse_announced {c q : ℕ → ℝ} {p β h H : ℝ} (hc : ∀ n, 0 ≤ c n)
    (hW : Tendsto (mass c) atTop atTop) (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : ∀ n, q n ≤ 1)
    (hr : ∀ n, 1 - q n ≤ (1 - p) ^ (n + 1)) (hH : 0 ≤ H) (hhH : h < H) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∀ᶠ T in atTop, desValue φ c q β h H T ≤ annValue φ c β T) ∧
      (∀ φ : ℝ → ℝ, Monotone φ → φ (β + h - H) < φ β →
        ∀ᶠ T in atTop, desValue φ c q β h H T < annValue φ c β T) ∧
      ∀ᶠ T in atTop, desValue id c q β h H T < annValue id c β T := by
  have hann : ∀ φ T, annValue φ c β T = mass c T * φ β + 0 * φ β := fun φ T => by
    simp [annValue, mass, Finset.sum_mul]
  have hstrict : ∀ φ : ℝ → ℝ, Monotone φ → φ (β + h - H) < φ β →
      ∀ᶠ T in atTop, desValue φ c q β h H T < annValue φ c β T := by
    intro φ hφ hδ
    filter_upwards [eventually_strict hφ (Rx := safe c q) (Ex := exposed c q) (Ry := mass c) (Ey := fun _ => 0)
      (safe_add_exposed c q) (fun T => by simp) (mass_nonneg hc) (fun ε hε => safe_small hc hW hp hp1 hr hε)
      (hW.eventually_gt_atTop 0) (show β + h - H ≤ β + h by linarith) le_rfl hδ] with T hT
    rw [hann, desValue, sum_lv]
    exact hT
  refine ⟨fun φ hφ => ?_, hstrict, hstrict id monotone_id (by simp only [id]; linarith)⟩
  filter_upwards [longrun_shares hφ (qy := fun _ => 0) hc hW hp hp1 hq1 hr (fun _ => zero_le_one)
    (show β + h - H ≤ β + h by linarith) (le_refl β) (show β + h - H < β by linarith)] with T hT
  simpa [desValue, annValue, lv] using hT

structure Admitted where
  W : World
  C : Contract W
  lDes : C.Law
  lAnn : C.Law
  o : W.Being
  G : Finset W.Being
  A : ℝ
  hon : C.State → ℝ
  lo : ℝ
  hi : ℝ
  exc : Contract.Exception C lDes lAnn o G A hon
  banded : Contract.Banded C lDes lAnn lo hi
  lo_lt_hi : lo < hi
  deep : CriminalGaps.DeepLoss C lDes lAnn lo
  abuse_pos : 0 < A

namespace Admitted

def AtOrAboveBound (M : Admitted) : Prop := Contract.honestTotal M.C M.o M.hon ≤ Contract.pBad M.C M.o * M.A

theorem atOrAbove_of_share (M : Admitted) {h : ℝ} (hc : ∀ s, ¬ M.C.bad s M.o → M.hon s = h) (hhA : 0 < h + M.A)
    (hp : h / (h + M.A) ≤ Contract.pBad M.C M.o / Contract.mass M.C) : M.AtOrAboveBound := by
  have hM := Contract.mass_pos_of_actor (C := M.C) M.exc.official
  unfold AtOrAboveBound
  rw [CriminalGaps.honestTotal_const hc]
  rw [div_le_div_iff₀ hhA hM] at hp
  nlinarith

end Admitted

theorem announced_robust (S : Set Admitted) (hS : ∃ M ∈ S, M.AtOrAboveBound) :
    (∀ M ∈ S, ¬ M.C.Superior M.lDes M.lAnn) ∧ ∃ M ∈ S, M.C.Superior M.lAnn M.lDes := by
  refine ⟨fun M _ => CriminalGaps.announced_never_rejected M.exc
    (CriminalGaps.gainsFrom_of_banded M.banded) M.deep M.abuse_pos, ?_⟩
  obtain ⟨M, hM, hb⟩ := hS
  exact ⟨M, hM, (CriminalGaps.announced_superior_iff M.exc M.banded M.lo_lt_hi M.deep M.abuse_pos).2 hb⟩

theorem announced_robust_menu (S : Set Admitted) (hS : ∃ M ∈ S, M.AtOrAboveBound)
    (hmenu : ∀ M ∈ S, M.C.feasible = {M.lDes, M.lAnn}) :
    (∀ M ∈ S, M.C.Justified M.lAnn) ∧ ∃ M ∈ S, ¬ M.C.Justified M.lDes := by
  obtain ⟨hnr, M, hM, hsup⟩ := announced_robust S hS
  refine ⟨fun M' hM' => CriminalGaps.justified_of_pair (l' := M'.lDes) ?_ (hnr M' hM'), M, hM, fun hJ => ?_⟩
  · rw [hmenu M' hM', Set.pair_comm]
  · exact hJ.2 M.lAnn (by rw [hmenu M hM]; exact Set.mem_insert_of_mem _ rfl) hsup

end Retroactivity

end VeilChoices
