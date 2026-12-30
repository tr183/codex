import Lex.BareAnyTwo
import Lex.GeneralTheorems
import Lex.Majority
import Lex.PureMathII
import Lex.SmallTable

namespace Lex.BareBallots

open Finset Contract Filter

noncomputable def onLead : List ℝ → (ℤ → ℝ) → ℤ → ℝ
  | [], f, x => f x
  | p :: ps, f, x => p * onLead ps f (x + 1) + (1 - p) * onLead ps f (x - 1)

noncomputable def side (x : ℤ) : ℝ := if 0 < x then 1 else if x = 0 then 1 / 2 else 0

noncomputable def accuracy (ps : List ℝ) : ℝ := onLead ps side 0

theorem onLead_append (F A : List ℝ) (f : ℤ → ℝ) : ∀ x, onLead (F ++ A) f x = onLead F (onLead A f) x := by
  induction F with
  | nil => intro x; rfl
  | cons p ps ih => intro x; simp only [List.cons_append, onLead, ih]

theorem onLead_mono {ps : List ℝ} (h : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) {f g : ℤ → ℝ} (hfg : ∀ k, f k ≤ g k) :
    ∀ x, onLead ps f x ≤ onLead ps g x := by
  induction ps with
  | nil => exact hfg
  | cons p ps ih =>
    intro x
    have hp := h p List.mem_cons_self
    have ih' := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h1 := mul_le_mul_of_nonneg_left (ih' (x + 1)) hp.1
    have h2 := mul_le_mul_of_nonneg_left (ih' (x - 1)) (sub_nonneg.2 hp.2)
    simp only [onLead]
    linarith

theorem onLead_congr {ps : List ℝ} {f g : ℤ → ℝ} : ∀ x, (∀ k : ℤ, |k - x| ≤ (ps.length : ℤ) → f k = g k) →
    onLead ps f x = onLead ps g x := by
  induction ps with
  | nil => intro x h; exact h x (by simp)
  | cons p ps ih =>
    intro x h
    simp only [onLead]
    rw [ih (x + 1) fun k hk => h k ?_, ih (x - 1) fun k hk => h k ?_] <;> rw [abs_le] at hk ⊢ <;>
      rw [List.length_cons] <;> push_cast <;> constructor <;> linarith [hk.1, hk.2]

theorem onLead_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → ℤ → ℝ) {ps : List ℝ} :
    ∀ x, onLead ps (fun k => ∑ i ∈ s, c i * g i k) x = ∑ i ∈ s, c i * onLead ps (g i) x := by
  induction ps with
  | nil => intro x; rfl
  | cons p ps ih =>
    intro x
    simp only [onLead, ih, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

theorem onLead_sub {f g : ℤ → ℝ} {ps : List ℝ} :
    ∀ x, onLead ps (fun k => f k - g k) x = onLead ps f x - onLead ps g x := by
  induction ps with
  | nil => intro x; rfl
  | cons p ps ih => intro x; simp only [onLead, ih]; ring

theorem onLead_shift {f : ℤ → ℝ} (c : ℤ) {ps : List ℝ} :
    ∀ x, onLead ps f (x + c) = onLead ps (fun k => f (k + c)) x := by
  induction ps with
  | nil => intro x; rfl
  | cons p ps ih =>
    intro x
    simp only [onLead, ← ih]
    rw [show x + c + 1 = x + 1 + c by ring, show x + c - 1 = x - 1 + c by ring]

noncomputable def leads (ps : List ℝ) (j : ℤ) : ℝ := onLead ps (fun k => if k = j then 1 else 0) 0

theorem leads_nil (j : ℤ) : leads [] j = if 0 = j then 1 else 0 := rfl

theorem leads_cons (p : ℝ) (ps : List ℝ) (j : ℤ) :
    leads (p :: ps) j = p * leads ps (j - 1) + (1 - p) * leads ps (j + 1) := by
  unfold leads
  have h1 := onLead_shift (f := fun k => if k = j then (1 : ℝ) else 0) 1 (ps := ps) 0
  have h2 := onLead_shift (f := fun k => if k = j then (1 : ℝ) else 0) (-1) (ps := ps) 0
  simp only [onLead]
  rw [h1, show (0 : ℤ) - 1 = 0 + -1 by ring, h2]
  congr 3 <;> funext k <;> congr 1 <;> exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem leads_ge {ps : List ℝ} (h : ∀ p ∈ ps, 1 / 2 ≤ p ∧ p ≤ 1) :
    ∀ i j : ℤ, -i ≤ j → j ≤ i → (2 : ℤ) ∣ i - j → leads ps (-i) ≤ leads ps j := by
  induction ps with
  | nil =>
    intro i j h1 h2 _
    simp only [leads_nil]
    split_ifs with a b
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  | cons p ps ih =>
    intro i j h1 h2 h3
    have hp := h p List.mem_cons_self
    have ih' := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [leads_cons, leads_cons]
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rcases eq_or_lt_of_le (show (0 : ℤ) ≤ j by omega) with rfl | hj
      · simp
      · have a1 := ih' (j + 1) (j - 1) (by omega) (by omega) ⟨1, by ring⟩
        have a2 := ih' (j - 1) (j - 1) (by omega) le_rfl ⟨0, by ring⟩
        have a3 := ih' (j + 1) (j + 1) (by omega) le_rfl ⟨0, by ring⟩
        rw [show -(j + 1) = -j - 1 by ring] at a1 a3
        rw [show -(j - 1) = -j + 1 by ring] at a2
        nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith) (sub_nonneg.2 a1),
          mul_nonneg (sub_nonneg.2 hp.2) (add_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 a3))]
    · have a1 := ih' (i + 1) (j - 1) (by omega) (by omega) (by omega)
      have a2 := ih' (i - 1) (j + 1) (by omega) (by omega) (by omega)
      rw [show -(i + 1) = -i - 1 by ring] at a1
      rw [show -(i - 1) = -i + 1 by ring] at a2
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ p by linarith)
      have b2 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hp.2)
      linarith

theorem leads_gt {ps : List ℝ} (h : ∀ p ∈ ps, 1 / 2 < p ∧ p < 1) :
    (Odd ps.length → leads ps (-1) < leads ps 1) ∧ (Even ps.length → ps ≠ [] → leads ps (-2) < leads ps 2) := by
  induction ps with
  | nil => exact ⟨fun h => by simp at h, fun _ h => absurd rfl h⟩
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hw : ∀ q ∈ ps, 1 / 2 ≤ q ∧ q ≤ 1 := fun q hq =>
      ⟨(h q (List.mem_cons_of_mem _ hq)).1.le, (h q (List.mem_cons_of_mem _ hq)).2.le⟩
    have ih' := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have g := leads_ge hw
    rw [List.length_cons]
    constructor
    · intro ho
      have he : Even ps.length := by rcases Nat.even_or_odd ps.length with h | h; exacts [h, absurd (h.add_one) (Nat.not_even_iff_odd.2 ho)]
      rw [leads_cons, leads_cons]
      by_cases hn : ps = []
      · subst hn
        norm_num [leads_nil]
        linarith
      · have a1 := g 2 0 (by omega) (by omega) ⟨1, by ring⟩
        have a2 := ih'.2 he hn
        norm_num
        nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith) (sub_nonneg.2 a1),
          mul_pos (sub_pos.2 hp.2) (sub_pos.2 a2)]
    · intro he _
      have ho : Odd ps.length := by rcases Nat.even_or_odd ps.length with h | h; exacts [absurd he (Nat.not_even_iff_odd.2 h.add_one), h]
      rw [leads_cons, leads_cons]
      have a1 := g 3 1 (by omega) (by omega) ⟨1, by ring⟩
      have a2 := ih'.1 ho
      have a3 := g 3 3 (by omega) (by omega) ⟨0, by ring⟩
      norm_num
      nlinarith [mul_nonneg (show 0 ≤ 2 * p - 1 by linarith) (sub_nonneg.2 a1),
        mul_pos (sub_pos.2 hp.2) (sub_pos.2 a2), mul_nonneg (sub_nonneg.2 hp.2.le) (sub_nonneg.2 a3)]

theorem onLead_odd {ps : List ℝ} {f : ℤ → ℝ} (hf : ∀ k, f (-k) = -f k) : onLead ps f 0 =
    ∑ i ∈ range ps.length, f ((i : ℤ) + 1) * (leads ps ((i : ℤ) + 1) - leads ps (-((i : ℤ) + 1))) := by
  have h0 : f 0 = 0 := by have := hf 0; rw [neg_zero] at this; linarith
  have e : ∀ k : ℤ, |k - 0| ≤ (ps.length : ℤ) → f k = ∑ i ∈ range ps.length, f ((i : ℤ) + 1) *
      ((if k = (i : ℤ) + 1 then 1 else 0) - if k = -((i : ℤ) + 1) then 1 else 0) := fun k hk => by
    rw [sub_zero, abs_le] at hk
    rcases lt_trichotomy k 0 with h | h | h
    · rw [sum_eq_single_of_mem (-k - 1).toNat (mem_range.2 (by omega)) fun i _ hi => ?_]
      · have : (((-k - 1).toNat : ℕ) : ℤ) = -k - 1 := by omega
        rw [this, ite_eq_right (by omega), ite_eq_left (by omega), show -k - 1 + 1 = -k by ring, hf]
        ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · subst h
      rw [h0]
      exact (sum_eq_zero fun i _ => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring).symm
    · rw [sum_eq_single_of_mem (k - 1).toNat (mem_range.2 (by omega)) fun i _ hi => ?_]
      · have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := by omega
        rw [this, ite_eq_left (by omega), ite_eq_right (by omega), show k - 1 + 1 = k by ring]
        ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  rw [onLead_congr 0 e, onLead_sum]
  exact sum_congr rfl fun i _ => by rw [onLead_sub]; rfl

noncomputable def coins (m : ℕ) : List ℝ := List.replicate m (1 / 2)

theorem side_mono : Monotone side := fun x y h => by
  unfold side
  split_ifs <;> first | omega | norm_num

theorem coins_mono (m : ℕ) : Monotone (onLead (coins m) side) := by
  induction m with
  | zero => exact side_mono
  | succ m ih =>
    intro x y h
    show 1 / 2 * _ + _ ≤ 1 / 2 * _ + _
    have h1 := ih (show x + 1 ≤ y + 1 by omega)
    have h2 := ih (show x - 1 ≤ y - 1 by omega)
    simp only [coins] at h1 h2 ⊢
    linarith

theorem coins_symm (m : ℕ) : ∀ x, onLead (coins m) side (-x) = 1 - onLead (coins m) side x := by
  induction m with
  | zero =>
    intro x
    show side (-x) = 1 - side x
    unfold side
    split_ifs <;> first | omega | norm_num
  | succ m ih =>
    intro x
    show 1 / 2 * onLead (coins m) side (-x + 1) + (1 - 1 / 2) * onLead (coins m) side (-x - 1) =
      1 - (1 / 2 * onLead (coins m) side (x + 1) + (1 - 1 / 2) * onLead (coins m) side (x - 1))
    rw [show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring, ih, ih]
    ring

theorem coins_le_one (m : ℕ) : ∀ x, onLead (coins m) side x ≤ 1 := by
  induction m with
  | zero =>
    intro x
    show side x ≤ 1
    unfold side
    split_ifs <;> norm_num
  | succ m ih =>
    intro x
    show 1 / 2 * onLead (coins m) side (x + 1) + (1 - 1 / 2) * onLead (coins m) side (x - 1) ≤ 1
    linarith [ih (x + 1), ih (x - 1)]

theorem coins_lt_one (m : ℕ) : ∀ x : ℤ, x ≤ m → onLead (coins m) side x < 1 := by
  induction m with
  | zero =>
    intro x hx
    show side x < 1
    unfold side
    split_ifs with h1 h2
    · simp at hx; omega
    · norm_num
    · norm_num
  | succ m ih =>
    intro x hx
    show 1 / 2 * onLead (coins m) side (x + 1) + (1 - 1 / 2) * onLead (coins m) side (x - 1) < 1
    linarith [coins_le_one m (x + 1), ih (x - 1) (by push_cast at hx; omega)]

theorem joined_le_coins {A : List ℝ} (hA : ∀ r ∈ A, 0 ≤ r ∧ r ≤ 1 / 2) :
    ∀ x, onLead A side x ≤ onLead (coins A.length) side x := by
  induction A with
  | nil => intro x; exact le_rfl
  | cons r A ih =>
    intro x
    have hr := hA r List.mem_cons_self
    have ih' := ih fun q hq => hA q (List.mem_cons_of_mem _ hq)
    show r * onLead A side (x + 1) + (1 - r) * onLead A side (x - 1) ≤
      1 / 2 * onLead (coins A.length) side (x + 1) + (1 - 1 / 2) * onLead (coins A.length) side (x - 1)
    have h1 := mul_le_mul_of_nonneg_left (ih' (x + 1)) hr.1
    have h2 := mul_le_mul_of_nonneg_left (ih' (x - 1)) (show 0 ≤ 1 - r by linarith)
    have h3 := mul_nonneg (show 0 ≤ 1 / 2 - r by linarith)
      (sub_nonneg.2 (coins_mono A.length (show x - 1 ≤ x + 1 by omega)))
    nlinarith

theorem lost_eq (F : List ℝ) (m : ℕ) : accuracy F - onLead F (onLead (coins m) side) 0 =
    ∑ i ∈ range F.length, (1 - onLead (coins m) side ((i : ℤ) + 1)) * (leads F ((i : ℤ) + 1) - leads F (-((i : ℤ) + 1))) := by
  rw [accuracy, ← onLead_sub, onLead_odd fun k => ?_]
  · refine sum_congr rfl fun i _ => ?_
    rw [show side ((i : ℤ) + 1) = 1 from ite_eq_left (by omega)]
  · rw [coins_symm]
    unfold side
    split_ifs <;> first | omega | ring

theorem joined_le {F A : List ℝ} (hF : ∀ p ∈ F, 1 / 2 ≤ p ∧ p ≤ 1) (hA : ∀ r ∈ A, 0 ≤ r ∧ r ≤ 1 / 2) :
    accuracy (F ++ A) ≤ accuracy F := by
  have h1 : accuracy (F ++ A) ≤ onLead F (onLead (coins A.length) side) 0 := by
    rw [accuracy, onLead_append]
    exact onLead_mono (fun p hp => ⟨by linarith [(hF p hp).1], (hF p hp).2⟩) (joined_le_coins hA) 0
  have h2 := lost_eq F A.length
  have h3 : 0 ≤ ∑ i ∈ range F.length, (1 - onLead (coins A.length) side ((i : ℤ) + 1)) *
      (leads F ((i : ℤ) + 1) - leads F (-((i : ℤ) + 1))) := sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.2 (coins_le_one _ _)) (sub_nonneg.2 (leads_ge hF _ _ (by omega) le_rfl ⟨0, by ring⟩))
  linarith

theorem joined_lt {F A : List ℝ} (hF : ∀ p ∈ F, 1 / 2 < p ∧ p < 1) (hA : ∀ r ∈ A, 0 ≤ r ∧ r ≤ 1 / 2) (hn : F ≠ [])
    (hm : A ≠ []) (h : Odd F.length ∨ 2 ≤ A.length) : accuracy (F ++ A) < accuracy F := by
  have hF' : ∀ p ∈ F, 1 / 2 ≤ p ∧ p ≤ 1 := fun p hp => ⟨(hF p hp).1.le, (hF p hp).2.le⟩
  have h1 : accuracy (F ++ A) ≤ onLead F (onLead (coins A.length) side) 0 := by
    rw [accuracy, onLead_append]
    exact onLead_mono (fun p hp => ⟨by linarith [(hF p hp).1], (hF p hp).2.le⟩) (joined_le_coins hA) 0
  have h2 := lost_eq F A.length
  have hA1 : 1 ≤ A.length := List.length_pos_iff.2 hm
  have hF1 : 1 ≤ F.length := List.length_pos_iff.2 hn
  have h3 : 0 < ∑ i ∈ range F.length, (1 - onLead (coins A.length) side ((i : ℤ) + 1)) *
      (leads F ((i : ℤ) + 1) - leads F (-((i : ℤ) + 1))) := by
    refine sum_pos' (fun i _ => mul_nonneg (sub_nonneg.2 (coins_le_one _ _))
      (sub_nonneg.2 (leads_ge hF' _ _ (by omega) le_rfl ⟨0, by ring⟩))) ?_
    rcases Nat.even_or_odd F.length with he | ho
    · have h4 : 2 ≤ A.length := h.resolve_left (Nat.not_odd_iff_even.2 he)
      have h5 : 2 ≤ F.length := by obtain ⟨r, hr⟩ := he; omega
      refine ⟨1, mem_range.2 (by omega), mul_pos (sub_pos.2 (coins_lt_one _ _ (by push_cast; omega))) (sub_pos.2 ?_)⟩
      exact (leads_gt hF).2 he hn
    · refine ⟨0, mem_range.2 (by omega), mul_pos (sub_pos.2 (coins_lt_one _ _ (by push_cast; omega))) (sub_pos.2 ?_)⟩
      exact (leads_gt hF).1 ho
  linarith

theorem onLead_const (c : ℝ) {ps : List ℝ} : ∀ x, onLead ps (fun _ => c) x = c := by
  induction ps with
  | nil => intro x; rfl
  | cons p ps ih => intro x; simp only [onLead, ih]; ring

theorem accuracy_eq_jury (p : ℝ) (m : ℕ) : accuracy (List.replicate (2 * m + 1) p) = Majority.jury p m := by
  have key : ∀ (N j : ℕ) (x : ℤ), x = N + 1 - 2 * j → onLead (List.replicate N p) side x = Majority.tail p N j := by
    intro N
    induction N with
    | zero =>
      intro j x hx
      rcases j with _ | j
      · show side x = _
        rw [Majority.tail, side, ite_eq_left (by push_cast at hx; omega)]
      · show side x = _
        rw [Majority.tail, side, ite_eq_right (by push_cast at hx; omega), ite_eq_right (by push_cast at hx; omega)]
    | succ N ih =>
      intro j x hx
      rcases j with _ | j
      · have : onLead (List.replicate (N + 1) p) side x = onLead (List.replicate (N + 1) p) (fun _ => 1) x :=
          onLead_congr x fun k hk => by
            rw [List.length_replicate, abs_le] at hk
            exact ite_eq_left (by push_cast at hx hk; omega)
        rw [this, onLead_const, Majority.tail]
      · show p * onLead (List.replicate N p) side (x + 1) + (1 - p) * onLead (List.replicate N p) side (x - 1) = _
        rw [ih j (x + 1) (by push_cast at hx; omega), ih (j + 1) (x - 1) (by push_cast at hx ⊢; omega), Majority.tail]
  exact key _ _ 0 (by push_cast; ring)

section Laws

variable {W : World} {C : Contract W}

open Classical in

theorem voluntary_superior {lV lF : C.Law} {V F : C.State → Prop} {free made : List ℝ} {w L : W.Being → ℝ}
    {c : C.State → W.Being → ℝ} (hs : Nonempty C.State) (hc : ∀ s b, 0 ≤ c s b) (hL : ∀ b, 0 ≤ L b) (hL0 : ∃ b, 0 < L b)
    (hV : ∀ s b, C.welfare lV s b = w b - if V s then 0 else L b)
    (hF : ∀ s b, C.welfare lF s b = w b - (if F s then 0 else L b) - c s b)
    (pV : ∑ s ∈ C.states, C.prob s * (if V s then 1 else 0) = accuracy free * ∑ s ∈ C.states, C.prob s)
    (pF : ∑ s ∈ C.states, C.prob s * (if F s then 1 else 0) = accuracy (free ++ made) * ∑ s ∈ C.states, C.prob s)
    (hfree : ∀ p ∈ free, 1 / 2 < p ∧ p < 1) (hmade : ∀ r ∈ made, 0 ≤ r ∧ r ≤ 1 / 2) (hn : free ≠ []) (hm : made ≠ [])
    (h : Odd free.length ∨ 2 ≤ made.length) : C.Superior lV lF := by
  have hlt := joined_lt hfree hmade hn hm h
  have htot : 0 < ∑ s ∈ C.states, C.prob s :=
    sum_pos (fun s _ => C.prob_pos s) ⟨hs.some, C.mem_states _⟩
  have hmass : ∑ s ∈ C.states, C.prob s * (if F s then (1 : ℝ) else 0) <
      ∑ s ∈ C.states, C.prob s * (if V s then 1 else 0) := by
    rw [pV, pF]; exact mul_lt_mul_of_pos_right hlt htot
  have e : ∀ (φ : ℝ → ℝ) (b : W.Being) (R : C.State → Prop), ∑ s ∈ C.states, C.prob s * φ (w b - if R s then 0 else L b) =
      φ (w b - L b) * ∑ s ∈ C.states, C.prob s +
        (φ (w b) - φ (w b - L b)) * ∑ s ∈ C.states, C.prob s * (if R s then 1 else 0) := fun φ b R => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by split_ifs <;> simp <;> ring
  have ve : ∀ (T : ℕ) (φ : ℝ → ℝ) (l : C.Law), C.value T φ l =
      ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := fun T φ l => by
    unfold Contract.value
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hle : ∀ φ, Chooser φ → ∀ b, ∑ s ∈ C.states, C.prob s * φ (C.welfare lF s b) ≤
      ∑ s ∈ C.states, C.prob s * φ (w b - if F s then 0 else L b) := fun φ hφ b =>
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (by rw [hF]; linarith [hc s b])) (C.prob_pos s).le
  have hle2 : ∀ φ, Chooser φ → ∀ b, ∑ s ∈ C.states, C.prob s * φ (w b - if F s then 0 else L b) ≤
      ∑ s ∈ C.states, C.prob s * φ (C.welfare lV s b) := fun φ hφ b => by
    simp only [hV]
    rw [e, e]
    have := mul_le_mul_of_nonneg_left hmass.le (sub_nonneg.2 (hφ.1 (show w b - L b ≤ w b by linarith [hL b])))
    linarith
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [ve, ve]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ((hle φ hφ b).trans (hle2 φ hφ b)) (C.chance_pos b).le
  · obtain ⟨b₀, hb₀⟩ := hL0
    filter_upwards [eventually_ge_atTop (W.gen b₀)] with T hT
    rw [ve, ve]
    refine sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ((hle id chooser_id b).trans (hle2 id chooser_id b))
      (C.chance_pos b).le) ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ((hle id chooser_id b₀).trans_lt ?_) (C.chance_pos b₀)⟩
    simp only [hV]
    rw [e, e]
    have := mul_lt_mul_of_pos_left hmass (show 0 < id (w b₀) - id (w b₀ - L b₀) by simpa using hb₀)
    linarith

end Laws

section Ages

variable {W : World} {C : Contract W} {G : Finset W.Being} {age : W.Being → ℕ} {able : C.State → W.Being → Prop}
  {cut : ℕ → C.Law} {n a : ℕ} {w Lin Lout : ℝ}

open Classical in

noncomputable def ofAge (C : Contract W) (G : Finset W.Being) (age : W.Being → ℕ) (P : C.State → W.Being → Prop)
    (x : ℕ) : ℝ := ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * if age b = x ∧ P s b then 1 else 0

noncomputable def share (C : Contract W) (G : Finset W.Being) (age : W.Being → ℕ) (able : C.State → W.Being → Prop)
    (x : ℕ) : ℝ := ofAge C G age able x / (ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x)

open Classical in

def Cutoffs (C : Contract W) (G : Finset W.Being) (age : W.Being → ℕ) (able : C.State → W.Being → Prop)
    (cut : ℕ → C.Law) (w Lin Lout : ℝ) : Prop :=
  (∀ a s, ∀ b ∈ G, C.welfare (cut a) s b =
    w - if a ≤ age b then (if able s b then 0 else Lin) else if able s b then Lout else 0) ∧
  ∀ a a' s b, b ∉ G → C.welfare (cut a) s b = C.welfare (cut a') s b

theorem ofAge_nonneg {P : C.State → W.Being → Prop} (x : ℕ) : 0 ≤ ofAge C G age P x := by
  classical
  exact sum_nonneg fun s _ => sum_nonneg fun b _ => mul_nonneg (C.weight_pos s b).le (by split_ifs <;> norm_num)

theorem ofAge_pos {x : ℕ} [Nonempty C.State] (h : ∃ b ∈ G, age b = x) :
    0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x := by
  classical
  obtain ⟨b₀, hb₀, hx⟩ := h
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  unfold ofAge
  simp only [← sum_add_distrib, ← mul_add]
  have hnn : ∀ s, ∀ b ∈ G, 0 ≤ C.prob s * C.chance b * ((if age b = x ∧ able s b then (1 : ℝ) else 0) +
      if age b = x ∧ ¬ able s b then 1 else 0) := fun s b _ =>
    mul_nonneg (C.weight_pos s b).le (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
  have hp : 0 < C.prob s₀ * C.chance b₀ * ((if age b₀ = x ∧ able s₀ b₀ then (1 : ℝ) else 0) +
      if age b₀ = x ∧ ¬ able s₀ b₀ then 1 else 0) :=
    mul_pos (C.weight_pos s₀ b₀) (by by_cases h2 : able s₀ b₀ <;> simp [hx, h2])
  convert sum_pos' (fun s _ => sum_nonneg (hnn s)) ⟨s₀, C.mem_states _, sum_pos' (hnn s₀) ⟨b₀, hb₀, hp⟩⟩

theorem delta_cut (h : Cutoffs C G age able cut w Lin Lout) {a b : ℕ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    Contract.delta C G φ (cut b) (cut a) = ∑ x ∈ Ico a b, (ofAge C G age (fun s b => ¬ able s b) x * (φ w - φ (w - Lin)) -
      ofAge C G age able x * (φ w - φ (w - Lout))) := by
  classical
  have e : ∀ s, ∀ z ∈ G, C.prob s * C.chance z * (φ (C.welfare (cut b) s z) - φ (C.welfare (cut a) s z)) =
      ∑ x ∈ Ico a b, (C.prob s * C.chance z * (if age z = x ∧ ¬ able s z then 1 else 0) * (φ w - φ (w - Lin)) -
        C.prob s * C.chance z * (if age z = x ∧ able s z then 1 else 0) * (φ w - φ (w - Lout))) := fun s z hz => by
    rw [h.1 b s z hz, h.1 a s z hz]
    by_cases h1 : a ≤ age z
    · by_cases h2 : b ≤ age z
      · rw [ite_eq_left h1, ite_eq_left h2, sub_self, mul_zero]
        exact (sum_eq_zero fun x hx => by
          have := (mem_Ico.1 hx).2
          rw [ite_eq_right fun hh => by omega, ite_eq_right fun hh => by omega]; ring).symm
      · rw [ite_eq_left h1, ite_eq_right h2, sum_eq_single_of_mem (age z) (mem_Ico.2 ⟨h1, not_le.1 h2⟩) fun x _ hx => by
          rw [ite_eq_right fun hh => hx hh.1.symm, ite_eq_right fun hh => hx hh.1.symm]; ring]
        by_cases h3 : able s z <;> simp [h3] <;> ring
    · rw [ite_eq_right h1, ite_eq_right (by omega), sub_self, mul_zero]
      exact (sum_eq_zero fun x hx => by
        have := (mem_Ico.1 hx).1
        rw [ite_eq_right fun hh => by omega, ite_eq_right fun hh => by omega]; ring).symm
  unfold Contract.delta ofAge
  rw [sum_congr rfl fun s _ => sum_congr rfl (e s)]
  simp only [sum_mul]
  rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_sub_distrib]
  congr!

theorem delta_swap (φ : ℝ → ℝ) (l l' : C.Law) : Contract.delta C G φ l l' = -Contract.delta C G φ l' l := by
  unfold Contract.delta
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by ring

theorem share_lt_iff {x : ℕ} (hp : 0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x)
    (hL : 0 < Lin + Lout) : Lin / (Lin + Lout) < share C G age able x ↔
      ofAge C G age (fun s b => ¬ able s b) x * Lin < ofAge C G age able x * Lout := by
  unfold share
  rw [div_lt_div_iff₀ hL hp]
  constructor <;> intro h <;> nlinarith

theorem share_le_iff {x : ℕ} (hp : 0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x)
    (hL : 0 < Lin + Lout) : share C G age able x < Lin / (Lin + Lout) ↔
      ofAge C G age able x * Lout < ofAge C G age (fun s b => ¬ able s b) x * Lin := by
  unfold share
  rw [div_lt_div_iff₀ hp hL]
  constructor <;> intro h <;> nlinarith

theorem share_lt_one_iff {x : ℕ} (hp : 0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x) :
    share C G age able x < 1 ↔ 0 < ofAge C G age (fun s b => ¬ able s b) x := by
  unfold share
  rw [div_lt_one hp]
  constructor <;> intro h <;> linarith

theorem share_pos_iff {x : ℕ} (hp : 0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x) :
    0 < share C G age able x ↔ 0 < ofAge C G age able x := by
  unfold share
  constructor
  · intro h
    by_contra hn
    exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hp.le))
  · exact fun h => div_pos h hp

theorem larger_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y * (φ w - φ (w - x)) ≤ x * (φ w - φ (w - y)) := by
  have hy : 0 < y := hx.trans_le hxy
  have h := hφ.2.2 (Set.mem_univ (w - y)) (Set.mem_univ w) (show 0 ≤ x / y by positivity)
    (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy]; exact hxy) (by ring)
  simp only [smul_eq_mul] at h
  rw [show x / y * (w - y) + (1 - x / y) * w = w - x by field_simp; ring] at h
  have h2 := mul_le_mul_of_nonneg_left h hy.le
  have e : y * (x / y * φ (w - y) + (1 - x / y) * φ w) = x * φ (w - y) + (y - x) * φ w := by field_simp
  rw [e] at h2
  linarith

theorem cutoff_unbeaten_iff_in [Nonempty C.State] (h : Cutoffs C G age able cut w Lin Lout) (h0 : 0 < Lout) (hl : Lout < Lin)
    (hin : ∀ x < n, ∃ b ∈ G, age b = x) (hmono : ∀ x y, x ≤ y → y < n → share C G age able x ≤ share C G age able y)
    (ha : a ≤ n) : (∀ a' ≤ n, ¬ C.Superior (cut a') (cut a)) ↔
      (a < n → Lin / (Lin + Lout) < share C G age able a) ∧ ∀ x, x + 1 = a → share C G age able x < 1 := by
  have hS : 0 < Lin + Lout := by linarith
  have hw : ∀ x < n, 0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x := fun x hx => ofAge_pos (hin x hx)
  have ho : ∀ a b, ∀ s z, z ∉ G → C.welfare (cut b) s z = C.welfare (cut a) s z := fun a b s z hz => h.2 b a s z hz
  have hcap : min w (w - Lout) - min (w - Lin) (w - Lout) = Lin - Lout := by
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]; ring
  have hcap' : min w (w - Lout) - min (w - Lout) (w - Lout) = 0 := by rw [min_eq_right (by linarith), min_self, sub_self]
  constructor
  · refine fun hu => ⟨fun han => ?_, fun x hx => ?_⟩
    · by_contra hn
      have hn' : ofAge C G age able a * Lout ≤ ofAge C G age (fun s b => ¬ able s b) a * Lin := by
        rw [share_lt_iff (hw a han) hS] at hn; exact not_lt.1 hn
      refine hu (a + 1) han ((General.superior_iff_delta G (ho a (a + 1))).2 ⟨fun φ hφ => ?_, fun z => min z (w - Lout),
        chooser_min _, ?_⟩)
      · rw [delta_cut h (Nat.le_succ a), Nat.Ico_succ_singleton, sum_singleton, sub_nonneg]
        have hB : 0 ≤ φ w - φ (w - Lout) := sub_nonneg.2 (hφ.1 (by linarith))
        refine le_of_mul_le_mul_right ?_ h0
        calc ofAge C G age able a * (φ w - φ (w - Lout)) * Lout = ofAge C G age able a * Lout * (φ w - φ (w - Lout)) := by ring
          _ ≤ ofAge C G age (fun s b => ¬ able s b) a * Lin * (φ w - φ (w - Lout)) := mul_le_mul_of_nonneg_right hn' hB
          _ = ofAge C G age (fun s b => ¬ able s b) a * (Lin * (φ w - φ (w - Lout))) := by ring
          _ ≤ ofAge C G age (fun s b => ¬ able s b) a * (Lout * (φ w - φ (w - Lin))) :=
            mul_le_mul_of_nonneg_left (larger_loss hφ h0 hl.le) (ofAge_nonneg a)
          _ = _ := by ring
      · rw [delta_cut h (Nat.le_succ a), Nat.Ico_succ_singleton, sum_singleton, hcap, hcap', mul_zero, sub_zero]
        refine mul_pos (lt_of_le_of_ne (ofAge_nonneg a) fun he => ?_) (sub_pos.2 hl)
        rw [← he, zero_mul] at hn'
        have := hw a han
        rw [← he, add_zero] at this
        nlinarith
    · by_contra hn
      have hx' : x < n := by omega
      have hz : ofAge C G age (fun s b => ¬ able s b) x = 0 := by
        rw [share_lt_one_iff (hw x hx')] at hn; exact le_antisymm (not_lt.1 hn) (ofAge_nonneg x)
      have hv : 0 < ofAge C G age able x := by have := hw x hx'; rwa [hz, add_zero] at this
      subst hx
      have key : ∀ φ : ℝ → ℝ, Contract.delta C G φ (cut x) (cut (x + 1)) = ofAge C G age able x * (φ w - φ (w - Lout)) :=
        fun φ => by rw [delta_swap, delta_cut h (Nat.le_succ x), Nat.Ico_succ_singleton, sum_singleton, hz]; ring
      refine hu x hx'.le ((General.superior_iff_delta G (ho (x + 1) x)).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
      · rw [key]; exact mul_nonneg hv.le (sub_nonneg.2 (hφ.1 (by linarith)))
      · rw [key]; exact mul_pos hv (by simpa using h0)
  · rintro ⟨h1, h2⟩ a' ha' hs
    have hp := (General.prefers_iff_delta G (ho a a')).1 hs.1
    rcases lt_trichotomy a' a with hlt | rfl | hgt
    · obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      have h3 := hp _ (chooser_min (w - Lout))
      rw [delta_swap, delta_cut h hlt.le] at h3
      simp only [hcap, hcap', mul_zero, sub_zero] at h3
      have h4 : 0 < ∑ y ∈ Ico a' (x + 1), ofAge C G age (fun s b => ¬ able s b) y * (Lin - Lout) :=
        sum_pos' (fun y _ => mul_nonneg (ofAge_nonneg y) (by linarith)) ⟨x, mem_Ico.2 ⟨by omega, by omega⟩,
          mul_pos ((share_lt_one_iff (hw x (by omega))).1 (h2 x rfl)) (by linarith)⟩
      linarith
    · obtain ⟨φ, -, h4⟩ := (((General.superior_iff_delta G (ho a' a')).1 hs).2)
      unfold Contract.delta at h4
      simp at h4
    · have h3 := hp id chooser_id
      rw [delta_cut h hgt.le] at h3
      have h4 : ∑ x ∈ Ico a a', (ofAge C G age (fun s b => ¬ able s b) x * (id w - id (w - Lin)) -
          ofAge C G age able x * (id w - id (w - Lout))) < 0 :=
        sum_neg (fun x hx => by
          obtain ⟨hx1, hx2⟩ := mem_Ico.1 hx
          have := (share_lt_iff (hw x (by omega)) hS).1 ((h1 (by omega)).trans_le (hmono a x hx1 (by omega)))
          simp only [id_eq, sub_sub_cancel]
          linarith) ⟨a, mem_Ico.2 ⟨le_rfl, hgt⟩⟩
      linarith

theorem cutoff_unbeaten_iff_out [Nonempty C.State] (h : Cutoffs C G age able cut w Lin Lout) (h0 : 0 < Lin) (hl : Lin < Lout)
    (hin : ∀ x < n, ∃ b ∈ G, age b = x) (hmono : ∀ x y, x ≤ y → y < n → share C G age able x ≤ share C G age able y)
    (ha : a ≤ n) : (∀ a' ≤ n, ¬ C.Superior (cut a') (cut a)) ↔
      (a < n → 0 < share C G age able a) ∧ ∀ x, x + 1 = a → share C G age able x < Lin / (Lin + Lout) := by
  have hS : 0 < Lin + Lout := by linarith
  have hw : ∀ x < n, 0 < ofAge C G age able x + ofAge C G age (fun s b => ¬ able s b) x := fun x hx => ofAge_pos (hin x hx)
  have ho : ∀ a b, ∀ s z, z ∉ G → C.welfare (cut b) s z = C.welfare (cut a) s z := fun a b s z hz => h.2 b a s z hz
  have hcap : min w (w - Lin) - min (w - Lout) (w - Lin) = Lout - Lin := by
    rw [min_eq_right (by linarith), min_eq_left (by linarith)]; ring
  have hcap' : min w (w - Lin) - min (w - Lin) (w - Lin) = 0 := by rw [min_eq_right (by linarith), min_self, sub_self]
  constructor
  · refine fun hu => ⟨fun han => ?_, fun x hx => ?_⟩
    · by_contra hn
      have hz : ofAge C G age able a = 0 := by
        rw [share_pos_iff (hw a han)] at hn; exact le_antisymm (not_lt.1 hn) (ofAge_nonneg a)
      have hv : 0 < ofAge C G age (fun s b => ¬ able s b) a := by have := hw a han; rwa [hz, zero_add] at this
      have key : ∀ φ : ℝ → ℝ, Contract.delta C G φ (cut (a + 1)) (cut a) =
          ofAge C G age (fun s b => ¬ able s b) a * (φ w - φ (w - Lin)) :=
        fun φ => by rw [delta_cut h (Nat.le_succ a), Nat.Ico_succ_singleton, sum_singleton, hz]; ring
      refine hu (a + 1) han ((General.superior_iff_delta G (ho a (a + 1))).2 ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩)
      · rw [key]; exact mul_nonneg hv.le (sub_nonneg.2 (hφ.1 (by linarith)))
      · rw [key]; exact mul_pos hv (by simpa using h0)
    · by_contra hn
      have hx' : x < n := by omega
      have hn' : ofAge C G age (fun s b => ¬ able s b) x * Lin ≤ ofAge C G age able x * Lout := by
        rw [share_le_iff (hw x hx') hS] at hn; exact not_lt.1 hn
      subst hx
      refine hu x hx'.le ((General.superior_iff_delta G (ho (x + 1) x)).2 ⟨fun φ hφ => ?_, fun z => min z (w - Lin),
        chooser_min _, ?_⟩)
      · rw [delta_swap, delta_cut h (Nat.le_succ x), Nat.Ico_succ_singleton, sum_singleton, neg_sub, sub_nonneg]
        have hB : 0 ≤ φ w - φ (w - Lin) := sub_nonneg.2 (hφ.1 (by linarith))
        refine le_of_mul_le_mul_right ?_ h0
        calc ofAge C G age (fun s b => ¬ able s b) x * (φ w - φ (w - Lin)) * Lin =
              ofAge C G age (fun s b => ¬ able s b) x * Lin * (φ w - φ (w - Lin)) := by ring
          _ ≤ ofAge C G age able x * Lout * (φ w - φ (w - Lin)) := mul_le_mul_of_nonneg_right hn' hB
          _ = ofAge C G age able x * (Lout * (φ w - φ (w - Lin))) := by ring
          _ ≤ ofAge C G age able x * (Lin * (φ w - φ (w - Lout))) :=
            mul_le_mul_of_nonneg_left (larger_loss hφ h0 hl.le) (ofAge_nonneg x)
          _ = _ := by ring
      · rw [delta_swap, delta_cut h (Nat.le_succ x), Nat.Ico_succ_singleton, sum_singleton, hcap, hcap', mul_zero, zero_sub,
          neg_neg]
        refine mul_pos (lt_of_le_of_ne (ofAge_nonneg x) fun he => ?_) (sub_pos.2 hl)
        rw [← he, zero_mul] at hn'
        have := hw x hx'
        rw [← he, zero_add] at this
        nlinarith
  · rintro ⟨h1, h2⟩ a' ha' hs
    have hp := (General.prefers_iff_delta G (ho a a')).1 hs.1
    rcases lt_trichotomy a' a with hlt | rfl | hgt
    · obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
      have h3 := hp id chooser_id
      rw [delta_swap, delta_cut h hlt.le] at h3
      have h4 : 0 < ∑ y ∈ Ico a' (x + 1), (ofAge C G age (fun s b => ¬ able s b) y * (id w - id (w - Lin)) -
          ofAge C G age able y * (id w - id (w - Lout))) :=
        sum_pos (fun y hy => by
          obtain ⟨hy1, hy2⟩ := mem_Ico.1 hy
          have := (share_le_iff (hw y (by omega)) hS).1 ((hmono y x (by omega) (by omega)).trans_lt (h2 x rfl))
          simp only [id_eq, sub_sub_cancel]
          linarith) ⟨x, mem_Ico.2 ⟨by omega, by omega⟩⟩
      linarith
    · obtain ⟨φ, -, h4⟩ := (((General.superior_iff_delta G (ho a' a')).1 hs).2)
      unfold Contract.delta at h4
      simp at h4
    · have h3 := hp _ (chooser_min (w - Lin))
      rw [delta_cut h hgt.le] at h3
      simp only [hcap, hcap', mul_zero, zero_sub] at h3
      have h4 : 0 < ∑ y ∈ Ico a a', ofAge C G age able y * (Lout - Lin) :=
        sum_pos' (fun y _ => mul_nonneg (ofAge_nonneg y) (by linarith)) ⟨a, mem_Ico.2 ⟨le_rfl, hgt⟩,
          mul_pos ((share_pos_iff (hw a (by omega))).1 (h1 (by omega))) (by linarith)⟩
      rw [sum_neg_distrib] at h3
      linarith

end Ages

theorem quorum_share {ι : Type*} [DecidableEq ι] {X B P : Finset ι} {w : ι → ℝ} {a : ℝ} (hB : B ⊆ X) (ha : 0 < a) (ha1 : a < 1)
    (hw : ∀ i ∈ X, 0 ≤ w i) (hP : a * ∑ i ∈ X \ B, w i ≤ ∑ i ∈ P, w i) (hout : ∑ i ∈ P, w i < ∑ i ∈ B, w i) :
    2 * a / (1 + a) * ∑ i ∈ X, w i < ∑ i ∈ B, w i + ∑ i ∈ P, w i := by
  have e := sum_sdiff (f := w) hB
  have h0 : 0 ≤ ∑ i ∈ X \ B, w i := sum_nonneg fun i hi => hw i (mem_sdiff.1 hi).1
  rw [← e, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hout), mul_nonneg (sub_nonneg.2 ha1.le) (sub_nonneg.2 hP),
    mul_nonneg ha.le (sub_nonneg.2 hP), mul_nonneg ha.le (sub_nonneg.2 hout.le)]

theorem quorum_all {ι : Type*} [DecidableEq ι] {X B P : Finset ι} {w : ι → ℝ} (hB : B ⊆ X)
    (hP : ∑ i ∈ X \ B, w i ≤ ∑ i ∈ P, w i) : ∑ i ∈ X, w i ≤ ∑ i ∈ B, w i + ∑ i ∈ P, w i := by
  have e := sum_sdiff (f := w) hB
  linarith

theorem drawn_median_sincere {ι : Type*} [Fintype ι] [DecidableEq ι] {v x : ι → ℝ} {i : ι} {q s : ℝ} (hv : ∀ j, 0 ≤ v j)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) {u : ℝ → ℝ} (hu : PureMathII.SinglePeaked u (x i)) {a a' b b' : ℝ}
    (ha : PureMathII.IsLo v x a) (ha' : PureMathII.IsLo v (Function.update x i q) a') (hb : PureMathII.IsHi v x b)
    (hb' : PureMathII.IsHi v (Function.update x i q) b') : (1 - s) * u a' + s * u b' ≤ (1 - s) * u a + s * u b :=
  add_le_add (mul_le_mul_of_nonneg_left (PureMathII.lo_sincere hv hu ha ha') (by linarith))
    (mul_le_mul_of_nonneg_left (PureMathII.hi_sincere hv hu hb hb') h0)

namespace Example

open Lex.Checks.TwoOffices (world)

def ageE : Fin 5 → ℕ := ![0, 0, 1, 1, 2]

def ableE (s : Fin 3) (b : Fin 5) : Prop := b = 2 ∨ (b = 3 ∧ s ≠ 0) ∨ b = 4

instance (s : Fin 3) (b : Fin 5) : Decidable (ableE s b) := by unfold ableE; infer_instance

noncomputable def ages (a : ℕ) (s : Fin 3) (b : Fin 5) : ℝ :=
  5 - if a ≤ ageE b then (if ableE s b then 0 else 2) else if ableE s b then 1 else 0

noncomputable abbrev cA : Contract world := SmallTable.mk ages

theorem cutoffs : Cutoffs cA (univ : Finset (Fin 5)) ageE ableE (fun a => a) 5 2 1 := by
  classical
  refine ⟨fun a s b _ => ?_, fun a a' s b hb => absurd (mem_univ (α := Fin 5) b) hb⟩
  show ages a s b = _
  unfold ages
  congr!

theorem weights : (∀ x, ofAge cA (univ : Finset (Fin 5)) ageE ableE x = if x = 0 then 0 else if x = 1 then 5 else if x = 2 then 3 else 0) ∧
    ∀ x, ofAge cA (univ : Finset (Fin 5)) ageE (fun s b => ¬ ableE s b) x = if x = 0 then 6 else if x = 1 then 1 else 0 := by
  classical
  constructor <;> intro x
  · trans ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (if ageE b = x ∧ ableE s b then 1 else 0)
    · exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by show (1 : ℝ) * 1 * _ = _; congr!
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    rcases x with _ | _ | _ | x <;> simp [ageE, ableE] <;> norm_num
  · trans ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (if ageE b = x ∧ ¬ ableE s b then 1 else 0)
    · exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by show (1 : ℝ) * 1 * _ = _; congr!
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    rcases x with _ | _ | _ | x <;> simp [ageE, ableE] <;> norm_num

theorem two_ages {a : ℕ} (ha : a ≤ 3) :
    (∀ a' ≤ 3, ¬ cA.Superior (a' : ℕ) (a : ℕ)) ↔ a = 1 ∨ a = 2 := by
  have : Nonempty cA.State := ⟨(0 : Fin 3)⟩
  have hsh : ∀ x, share cA (univ : Finset (Fin 5)) ageE ableE x =
      if x = 0 then 0 else if x = 1 then 5 / 6 else if x = 2 then 1 else 0 := fun x => by
    unfold share
    rw [weights.1, weights.2]
    rcases x with _ | _ | _ | x <;> norm_num
  rw [cutoff_unbeaten_iff_in (n := 3) cutoffs (by norm_num) (by norm_num) (fun x hx => ?_) (fun x y hxy hy => ?_) ha]
  · simp only [hsh]
    interval_cases a <;> norm_num
  · interval_cases x
    exacts [⟨(0 : Fin 5), mem_univ _, rfl⟩, ⟨(2 : Fin 5), mem_univ _, rfl⟩, ⟨(4 : Fin 5), mem_univ _, rfl⟩]
  · rw [hsh, hsh]
    interval_cases y <;> interval_cases x <;> norm_num

noncomputable def votes (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  1 - if l then (if s ≠ 0 then 0 else 1) else if s = 1 then 0 else 1

noncomputable abbrev cV : Contract world := SmallTable.mk votes

theorem voluntary : cV.Superior true false := by
  classical
  refine voluntary_superior (C := cV) (V := fun s : Fin 3 => s ≠ 0) (F := fun s : Fin 3 => s = 1) (free := [2 / 3])
    (made := [0]) (w := fun _ => 1) (L := fun _ => 1) (c := fun _ _ => 0) ⟨(0 : Fin 3)⟩ (fun _ _ => le_rfl)
    (fun _ => zero_le_one) ⟨(0 : Fin 5), one_pos⟩ (fun s b => ?_) (fun s b => ?_) ?_ ?_ ?_ ?_ (by simp) (by simp)
    (Or.inl ⟨0, rfl⟩)
  · show votes true s b = _
    simp [votes]
  · show votes false s b = _
    simp [votes]
  · trans ∑ s : Fin 3, (1 : ℝ) * (if s ≠ 0 then 1 else 0)
    · exact sum_congr rfl fun s _ => by show (1 : ℝ) * _ = _; congr!
    show _ = accuracy [2 / 3] * ∑ _s : Fin 3, (1 : ℝ)
    simp [Fin.sum_univ_succ, accuracy, onLead, side]
  · trans ∑ s : Fin 3, (1 : ℝ) * (if s = 1 then 1 else 0)
    · exact sum_congr rfl fun s _ => by show (1 : ℝ) * _ = _; congr!
    show _ = accuracy ([2 / 3] ++ [0]) * ∑ _s : Fin 3, (1 : ℝ)
    simp [Fin.sum_univ_succ, accuracy, onLead, side]
    norm_num
  · intro p hp; rw [List.mem_singleton] at hp; subst hp; norm_num
  · intro r hr; rw [List.mem_singleton] at hr; subst hr; norm_num

theorem three_and_a_coin : accuracy [3 / 4, 3 / 4, 3 / 4] = 27 / 32 ∧ accuracy ([3 / 4, 3 / 4, 3 / 4] ++ [1 / 2]) = 99 / 128 := by
  constructor <;> simp [accuracy, onLead, side] <;> norm_num

end Example

end Lex.BareBallots
