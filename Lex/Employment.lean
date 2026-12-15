import Lex.Insurance
import Lex.Contracts
import Lex.SharesGain

open Finset

namespace Lex.Employment

section HoldUp

def nashWage (β w0 S M : ℝ) : ℝ := w0 + S + β * (M - w0)

def nashProfit (β w0 S M : ℝ) : ℝ := -S + (1 - β) * (M - w0)

theorem nash_split (β w0 S M : ℝ) : nashWage β w0 S M + nashProfit β w0 S M = M := by
  unfold nashWage nashProfit
  ring

theorem private_return (β w0 v g S : ℝ) :
    nashWage β w0 S (v + g) - nashWage β w0 0 v = S + β * g := by
  unfold nashWage
  ring

theorem holdup {β w0 v g k : ℝ} (h : β * g < k) :
    nashWage β w0 0 (v + g) - k < nashWage β w0 0 v := by
  unfold nashWage
  linarith

theorem severance_aligns (β w0 v g k : ℝ) :
    nashWage β w0 ((1 - β) * g) (v + g) - k - nashWage β w0 0 v = g - k := by
  unfold nashWage
  ring

theorem severance_restores {β w0 v g k S : ℝ} (hS : k - β * g ≤ S) :
    nashWage β w0 0 v ≤ nashWage β w0 S (v + g) - k := by
  unfold nashWage
  linarith

theorem employer_participates {β w0 v g : ℝ} (hβ : β ≤ 1) (hv : w0 ≤ v) :
    0 ≤ nashProfit β w0 ((1 - β) * g) (v + g) := by
  have e : nashProfit β w0 ((1 - β) * g) (v + g) = (1 - β) * (v - w0) := by
    unfold nashProfit
    ring
  rw [e]
  exact mul_nonneg (by linarith) (by linarith)

noncomputable def gainAt (β g k S : ℝ) : ℝ := if k ≤ S + β * g then g - k else 0

theorem protection_better_iff {β g k D : ℝ} (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D) :
    gainAt β g k 0 < gainAt β g k ((1 - β) * g) - D ↔ β * g < k ∧ D < g - k := by
  have hβg : β * g ≤ g := by nlinarith
  unfold gainAt
  have e : (1 - β) * g + β * g = g := by ring
  rw [e, zero_add]
  constructor
  · intro h
    by_cases h1 : k ≤ β * g
    · rw [ite_eq_left h1, ite_eq_left (h1.trans hβg)] at h
      linarith
    · rw [ite_eq_right h1] at h
      by_cases h2 : k ≤ g
      · rw [ite_eq_left h2] at h
        exact ⟨not_le.1 h1, by linarith⟩
      · rw [ite_eq_right h2] at h
        linarith
  · rintro ⟨h1, h2⟩
    rw [ite_eq_right (not_le.2 h1), ite_eq_left (by linarith : k ≤ g)]
    linarith

theorem protection_worse {β g k D : ℝ} (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : gainAt β g k ((1 - β) * g) - D < gainAt β g k 0 := by
  have hβg : β * g ≤ g := by nlinarith
  unfold gainAt
  have e : (1 - β) * g + β * g = g := by ring
  rw [e, zero_add]
  rcases hno with h | h
  · rw [ite_eq_left h, ite_eq_left (h.trans hβg)]
    linarith
  · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (lt_of_le_of_lt hβg h))]
    linarith

theorem holdup_example :
    (1 / 2 : ℝ) * 4 < 3 ∧ gainAt (1 / 2) 4 3 0 = 0 ∧ gainAt (1 / 2) 4 3 ((1 - 1 / 2) * 4) - 1 / 2 = 1 / 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold gainAt
    rw [ite_eq_right (by norm_num)]
  · unfold gainAt
    rw [ite_eq_left (by norm_num)]
    norm_num

end HoldUp

section Training

def trainingGain (a t D : ℝ) : ℝ := a - (a - D) - t

theorem trainingGain_eq (a t D : ℝ) : trainingGain a t D = D - t := by
  unfold trainingGain
  ring

theorem no_training {a t : ℝ} (ht : 0 < t) : trainingGain a t 0 < 0 := by
  rw [trainingGain_eq]
  linarith

theorem repayment_restores {a t D : ℝ} (hD : t ≤ D) : 0 ≤ trainingGain a t D ∧ a - D + trainingGain a t D = a - t := by
  rw [trainingGain_eq]
  exact ⟨by linarith, by ring⟩

theorem restraint_enforced {V r : ℝ} :
    (0 ≤ V - r ↔ r ≤ V) ∧ (0 ≤ V → V < r → 0 ≤ V - 0 ∧ V < r) :=
  ⟨sub_nonneg, fun h h' => ⟨by linarith, h'⟩⟩

end Training

section Monopsony

theorem monopsony {a b p LM LC : ℝ} (hb : 0 < b) (hap : a < p) (hLM : 2 * b * LM = p - a)
    (hLC : b * LC = p - a) :
    (∀ L, (p - (a + b * L)) * L ≤ (p - (a + b * LM)) * LM) ∧
    (∀ L, (p - a) * L - b * L ^ 2 / 2 ≤ (p - a) * LC - b * LC ^ 2 / 2) ∧ LM < LC ∧ a + b * LM < p ∧
    ((p - a) * LC - b * LC ^ 2 / 2) - ((p - a) * LM - b * LM ^ 2 / 2) = (p - a) ^ 2 / (8 * b) ∧
    0 < (p - a) ^ 2 / (8 * b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := MarketFailures.linear_monopoly (a := p) (b := b) (c := a) hb hap hLM hLC
  refine ⟨fun L => ?_, h2, h3, by linarith, by rw [h4, h5], h6⟩
  have e1 : (p - (a + b * L)) * L = (p - b * L - a) * L := by ring
  have e2 : (p - (a + b * LM)) * LM = (p - b * LM - a) * LM := by ring
  rw [e1, e2]
  exact h1 L

theorem minimum_wage {a b p m Lm : ℝ} (hb : 0 < b) (hmp : m ≤ p) (hmM : a + p ≤ 2 * m)
    (hLm : b * Lm = m - a) :
    ∀ L, 0 ≤ L → (p - max (a + b * L) m) * L ≤ (p - max (a + b * Lm) m) * Lm := by
  intro L hL
  have hm' : a + b * Lm = m := by linarith
  rw [hm', max_self]
  rcases le_total (a + b * L) m with h | h
  · rw [max_eq_right h]
    have : L ≤ Lm := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  · rw [max_eq_left h]
    have hL' : Lm ≤ L := by nlinarith
    have h2 : (0 : ℝ) ≤ b * (L + Lm) - (p - a) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hL') h2]

theorem minimum_wage_surplus {a b p m Lm LM : ℝ} (hb : 0 < b) (hmp : m ≤ p) (hmM : a + p ≤ 2 * m)
    (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) :
    LM ≤ Lm ∧ a + b * LM ≤ m ∧ (p - a) * LM - b * LM ^ 2 / 2 ≤ (p - a) * Lm - b * Lm ^ 2 / 2 ∧
    (a + p < 2 * m → (p - a) * LM - b * LM ^ 2 / 2 < (p - a) * Lm - b * Lm ^ 2 / 2) := by
  have h1 : LM ≤ Lm := by nlinarith
  have h2 : Lm ≤ 2 * LM := by nlinarith
  refine ⟨h1, by linarith, ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  · have h1' : LM < Lm := by nlinarith
    have hLMpos : 0 < LM := by nlinarith
    have h3 : 0 < 3 * LM - Lm := by linarith
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h1') h3)]

theorem minimum_wage_above {a b p m L : ℝ} (hpm : p < m) (hL : 0 < L) : (p - max (a + b * L) m) * L < 0 := by
  have : p - max (a + b * L) m < 0 := by
    have := le_max_right (a + b * L) m
    linarith
  exact mul_neg_of_neg_of_pos this hL

theorem competitive_minimum_wage {a b c p Ls Ld m : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) :
    Ld < Ls ∧ (p - a) * Ld - (b + c) * Ld ^ 2 / 2 < (p - a) * Ls - (b + c) * Ls ^ 2 / 2 := by
  have h1 : Ld < Ls := by nlinarith
  refine ⟨h1, ?_⟩
  have hp : p = a + (b + c) * Ls := by linarith
  subst hp
  nlinarith [mul_pos (add_pos hb hc) (mul_pos (sub_pos.2 h1) (sub_pos.2 h1))]

theorem monopsony_example :
    (4 - 0) * 2 - 1 * (2 : ℝ) ^ 2 / 2 = 6 ∧ (4 - 0) * 3 - 1 * (3 : ℝ) ^ 2 / 2 = 15 / 2 ∧
    (∀ L, 0 ≤ L → (4 - max (0 + 1 * L) 3) * L ≤ (4 - max (0 + 1 * 3) (3 : ℝ)) * 3) := by
  refine ⟨by norm_num, by norm_num, minimum_wage (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Monopsony

section Unions

theorem union_cartel {a c p LU Lstar : ℝ} (hc : 0 < c) (hap : a < p) (hLU : 2 * c * LU = p - a)
    (hL : c * Lstar = p - a) :
    (∀ L, (p - c * L - a) * L ≤ (p - c * LU - a) * LU) ∧
    (∀ L, (p - a) * L - c * L ^ 2 / 2 ≤ (p - a) * Lstar - c * Lstar ^ 2 / 2) ∧ LU < Lstar ∧
    ((p - a) * Lstar - c * Lstar ^ 2 / 2) - ((p - a) * LU - c * LU ^ 2 / 2) = c * LU ^ 2 / 2 ∧
    c * LU ^ 2 / 2 = (p - a) ^ 2 / (8 * c) ∧ 0 < (p - a) ^ 2 / (8 * c) :=
  MarketFailures.linear_monopoly hc hap hLU hL

theorem union_bilateral {a b p w Lw : ℝ} (hb : 0 < b) (hwp : w ≤ p) (hwM : a + p ≤ 2 * w)
    (hLw : b * Lw = w - a) :
    ∀ L, 0 ≤ L → (p - max (a + b * L) w) * L ≤ (p - max (a + b * Lw) w) * Lw :=
  minimum_wage hb hwp hwM hLw

end Unions

section Safety

def safetyCost {X : Type*} (κ prem : X → ℝ) (x : X) : ℝ := κ x + prem x

theorem rosen {X : Type*} {κ π : X → ℝ} {H : ℝ} {x : X}
    (hx : ∀ y, safetyCost κ (fun z => π z * H) x ≤ safetyCost κ (fun z => π z * H) y) :
    ∀ y, κ x + π x * H ≤ κ y + π y * H :=
  hx

theorem uninformed_choice {X : Type*} {κ : X → ℝ} {P : ℝ} {x : X} :
    (∀ y, safetyCost κ (fun _ => P) x ≤ safetyCost κ (fun _ => P) y) ↔ ∀ y, κ x ≤ κ y := by
  unfold safetyCost
  exact forall_congr' fun y => by constructor <;> intro h <;> linarith

theorem uninformed_underinvests {X : Type*} {κ π : X → ℝ} {H : ℝ} {x xs : X}
    (heff : κ xs + π xs * H < κ x + π x * H) : 0 < (κ x + π x * H) - (κ xs + π xs * H) := by
  linarith

end Safety

section Discrimination

theorem becker_cost {y wX wY L : ℝ} (hw : wX < wY) (hL : 0 < L) : (y - wY) * L < (y - wX) * L := by
  nlinarith

def CLEq (F : ℝ → ℝ) (ω πs share : ℝ) (assign : Bool) : Prop :=
  share = (if assign = true then F ω else F 0) ∧ (assign = true ↔ πs ≤ share)

theorem coate_loury {F : ℝ → ℝ} {ω πs : ℝ} (hF0 : F 0 = 0) (hπ : 0 < πs) (hF : πs ≤ F ω) :
    CLEq F ω πs (F ω) true ∧ CLEq F ω πs 0 false := by
  refine ⟨⟨by simp, by simp [hF]⟩, ⟨by simp [hF0], ?_⟩⟩
  simp only [Bool.false_eq_true, false_iff, not_le]
  exact hπ

theorem oneStandard_equal {F : ℝ → ℝ} {ω πs s1 s2 : ℝ} {a : Bool} (h1 : CLEq F ω πs s1 a)
    (h2 : CLEq F ω πs s2 a) : s1 = s2 := by
  rw [h1.1, h2.1]

end Discrimination

section Hours

noncomputable def racePay (P c : ℝ) (mine other : Bool) : ℝ :=
  (if mine = other then P / 2 else if mine = true then P else 0) - (if mine = true then c else 0)

theorem rat_race {P c : ℝ} (hc : 0 < c) (hcP : 2 * c < P) :
    (∀ o, racePay P c false o < racePay P c true o) ∧ racePay P c true true < racePay P c false false := by
  refine ⟨fun o => ?_, ?_⟩
  · cases o
    · show P / 2 - 0 < P - c
      linarith
    · show 0 - 0 < P / 2 - c
      linarith
  · show P / 2 - c < P / 2 - 0
    linarith

end Hours

section Veil

variable {W : World} {C : Contract W}

theorem atWill_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lA lP : C.Law} {β g k D x0 : ℝ} (hS : Contract.SharesGain C G lA lP)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0))
    (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D)
    (hheld : β * g < k) (hgain : D < g - k) : ¬ C.Justified lA :=
  hS.not_justified_of_surplus hA hP hout (by
    have := (protection_better_iff hβ1 hg hD).2 ⟨hheld, hgain⟩
    linarith)

theorem atWill_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lP : C.Law}
    {β g k D x0 : ℝ} (hT : Contract.Transfers C G) (hlP : lP ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D)
    (hheld : β * g < k) (hgain : D < g - k) : ¬ C.Justified lA :=
  atWill_not_justified_of_sharesGain (hS := hT.sharesGain hlP (Contract.Surplus.toWaste hA hP hout (by
    have := (protection_better_iff hβ1 hg hD).2 ⟨hheld, hgain⟩
    linarith)).le) hA hP hout hβ1 hg hD hheld hgain

theorem protection_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lA lP : C.Law} {β g k D x0 : ℝ} (hS : Contract.SharesGain C G lP lA)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0))
    (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : ¬ C.Justified lP :=
  hS.not_justified_of_surplus hP hA hout (by
    have := protection_worse hβ1 hg hD hno
    linarith)

theorem protection_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lP : C.Law}
    {β g k D x0 : ℝ} (hT : Contract.Transfers C G) (hlA : lA ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0)) (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : ¬ C.Justified lP :=
  protection_not_justified_of_sharesGain (hS := hT.sharesGain hlA (Contract.Surplus.toWaste hP hA hout (by
    have := protection_worse hβ1 hg hD hno
    linarith)).le) hA hP hout hβ1 hg hD hno

theorem noRepayment_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lR : C.Law} {a t x0 : ℝ} (hS : Contract.SharesGain C G lN lR) (hN : Contract.Surplus C G k0 lN x0)
    (hR : Contract.Surplus C G k0 lR (x0 + (a - t))) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b)
    (hat : t < a) : ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hR hout (by linarith)

theorem noRepayment_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lR : C.Law}
    {a t x0 : ℝ} (hT : Contract.Transfers C G) (hlR : lR ∈ C.feasible) (hN : Contract.Surplus C G k0 lN x0)
    (hR : Contract.Surplus C G k0 lR (x0 + (a - t))) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b)
    (hat : t < a) : ¬ C.Justified lN :=
  noRepayment_not_justified_of_sharesGain (hS := hT.sharesGain hlR (Contract.Surplus.toWaste hN hR hout (by
    linarith)).le) hN hR hout hat

theorem noncompete_compelled_not_justified {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty}
    {lS lD : C.Law} (h : Contracts.Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hx : W.actor x)
    (habuse : ∀ s, C.bad s x → v < cost s) (hlD : lD ∈ C.feasible) : ¬ C.Justified lS :=
  h.not_justified hxy hx habuse hlD

theorem noncompete_irreversible_breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) (hby : bySurrender lS y z) (hirr : irreversible lS y z) :
    ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS :=
  h.breaks_rule hby hirr

theorem noncompete_buyout_ok {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w)
    (hby : bySurrender lS y z) (hirr : irreversible lS y z) (hj : C.Justified lD) :
    Contract.NoSurrenderEnforced C bySurrender irreversible lD ∧
      ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS ∧
      C.JustifiedWithin {l | Contract.NoSurrenderEnforced C bySurrender irreversible l} lD :=
  ⟨(h.reversible_ok hrev hby hirr).1, (h.reversible_ok hrev hby hirr).2,
    Contracts.Surrender.exit_justifiedWithin hrev hj⟩

theorem disapproval_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  Contract.not_justified_of_unharmed hF (fun s c hc => D.welfare_le_of_only honly s c hc) hb hgain

theorem offDuty_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  disapproval_not_justified D hF honly hb hgain

theorem exclusion_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being} (hF : lF ∈ C.feasible)
    (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  disapproval_not_justified D hF honly hb hgain

theorem groupRule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lG lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool}
    (hS : Contract.SharesGain C G lG lI) (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  hS.not_justified_of_surplus hG hI hout (by
    have := Lex.individual_beats_group_strict hi₀ herr
    linarith)

theorem groupRule_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (hT : Contract.Transfers C G)
    (hlI : lI ∈ C.feasible) (hG : Contract.Surplus C G k0 lG (x0 + matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  groupRule_not_justified_of_sharesGain (hS := hT.sharesGain hlI (Contract.Surplus.toWaste hG hI hout (by
    have := individual_beats_group_strict hi₀ herr
    linarith)).le) hG hI hout hi₀ herr

theorem kindWage_not_justified [Nonempty C.State] {G : Finset W.Being} {lK lB : C.Law} {a q : ℝ}
    (ρ : Kind → ℝ) (hK : ∀ s, ∀ b ∈ G, C.welfare lK s b = a - ρ (W.kind b))
    (hB : ∀ s, ∀ b ∈ G, C.welfare lB s b = a - q)
    (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b = C.welfare lB s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (W.kind b₀)) (hf : lB ∈ C.feasible) : C.Superior lB lK ∧ ¬ C.Justified lK :=
  Insurance.kindRating_not_justified ρ hK hB hbud hout hb₀ hdiff hf

theorem kindPay_not_justified {l : C.Law} {b b' : W.Being} (hp : EqualRights.Interchangeable C b b')
    (hne : C.expWelfare l b ≠ C.expWelfare l b') : ¬ C.Justified l :=
  Insurance.kindPremium_not_justified hp hne

theorem paid_superior {o a : W.Being} {lU lP : C.Law} (hne : o ≠ a) (hch : C.chance o = C.chance a)
    (hlow : ∀ s, C.welfare lU s a ≤ C.welfare lP s o ∧ C.welfare lU s a ≤ C.welfare lP s a)
    (htot : ∀ s, C.welfare lU s o + C.welfare lU s a ≤ C.welfare lP s o + C.welfare lP s a)
    (hrest : ∀ s b, b ≠ o → b ≠ a → C.welfare lU s b ≤ C.welfare lP s b)
    (hlt : ∃ s, C.welfare lU s o + C.welfare lU s a < C.welfare lP s o + C.welfare lP s a) :
    C.Superior lP lU :=
  Contract.superior_of_pair hne hch (fun s => Or.inr ⟨Or.inl (hlow s), htot s⟩) hrest hlt

open Classical in

theorem unpaid_not_justified_of_sharesGain [Nonempty C.State] {o a : W.Being} {k0 : C.State → ℝ} {lU lP : C.Law}
    {x y : ℝ} (hS : Contract.SharesGain C {o, a} lU lP) (hU : Contract.Surplus C {o, a} k0 lU x)
    (hP : Contract.Surplus C {o, a} k0 lP y)
    (hout : ∀ s b, b ∉ ({o, a} : Finset W.Being) → C.welfare lU s b ≤ C.welfare lP s b) (hxy : x < y) :
    ¬ C.Justified lU :=
  hS.not_justified_of_surplus hU hP hout hxy

open Classical in

theorem unpaid_not_justified [Nonempty C.State] {o a : W.Being} {k0 : C.State → ℝ} {lU lP : C.Law} {x y : ℝ}
    (hT : Contract.Transfers C {o, a}) (hlP : lP ∈ C.feasible) (hU : Contract.Surplus C {o, a} k0 lU x)
    (hP : Contract.Surplus C {o, a} k0 lP y) (hout : ∀ s b, b ∉ ({o, a} : Finset W.Being) → C.welfare lU s b ≤ C.welfare lP s b)
    (hxy : x < y) : ¬ C.Justified lU :=
  unpaid_not_justified_of_sharesGain (hS := hT.sharesGain hlP (Contract.Surplus.toWaste hU hP hout hxy).le) hU hP
    hout hxy

theorem monopsony_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lM lW : C.Law} {a b p m Lm LM : ℝ} (hS : Contract.SharesGain C G lM lW)
    (hM : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2))
    (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lW s x) (hb : 0 < b) (hmp : m ≤ p)
    (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lM :=
  hS.not_justified_of_surplus hM hW hout ((minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM)

theorem monopsony_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lM lW : C.Law}
    {a b p m Lm LM : ℝ} (hT : Contract.Transfers C G) (hlW : lW ∈ C.feasible)
    (hM : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2)) (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lW s x) (hb : 0 < b) (hmp : m ≤ p)
    (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lM :=
  monopsony_not_justified_of_sharesGain (hS := hT.sharesGain hlW (Contract.Surplus.toWaste hM hW hout
    ((minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM)).le) hM hW hout hb hmp hmM hLm hLM

theorem minimumWage_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lW : C.Law} {a b c p Ls Ld m : ℝ} (hS : Contract.SharesGain C G lW lF)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) : ¬ C.Justified lW :=
  hS.not_justified_of_surplus hW hF hout (competitive_minimum_wage hb hc hs hm hd).2

theorem minimumWage_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lF lW : C.Law}
    {a b c p Ls Ld m : ℝ} (hT : Contract.Transfers C G) (hlF : lF ∈ C.feasible)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) : ¬ C.Justified lW :=
  minimumWage_not_justified_of_sharesGain (hS := hT.sharesGain hlF (Contract.Surplus.toWaste hW hF hout
    (competitive_minimum_wage hb hc hs hm hd).2).le) hW hF hout hb hc hs hm hd

theorem cartel_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lB : C.Law} {a c p LU Lstar : ℝ} (hS : Contract.SharesGain C G lU lB)
    (hU : Contract.Surplus C G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : Contract.Surplus C G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lU s x ≤ C.welfare lB s x) (hc : 0 < c) (hap : a < p)
    (hLU : 2 * c * LU = p - a) (hL : c * Lstar = p - a) : ¬ C.Justified lU := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := union_cartel hc hap hLU hL
  exact hS.not_justified_of_surplus hU hB hout (by linarith)

theorem cartel_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lU lB : C.Law}
    {a c p LU Lstar : ℝ} (hT : Contract.Transfers C G) (hlB : lB ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : Contract.Surplus C G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lU s x ≤ C.welfare lB s x) (hc : 0 < c) (hap : a < p)
    (hLU : 2 * c * LU = p - a) (hL : c * Lstar = p - a) : ¬ C.Justified lU := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := union_cartel hc hap hLU hL
  exact cartel_not_justified_of_sharesGain
    (hT.sharesGain hlB (Contract.Surplus.toWaste hU hB hout (by linarith)).le) hU hB hout hc hap hLU hL

theorem unionBan_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lB lU : C.Law} {a b p w Lw LM : ℝ} (hS : Contract.SharesGain C G lB lU)
    (hB : Contract.Surplus C G k0 lB ((p - a) * LM - b * LM ^ 2 / 2))
    (hU : Contract.Surplus C G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lU s x) (hb : 0 < b) (hwp : w ≤ p)
    (hwM : a + p < 2 * w) (hLw : b * Lw = w - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lB :=
  monopsony_not_justified_of_sharesGain hS hB hU hout hb hwp hwM hLw hLM

theorem unionBan_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lB lU : C.Law}
    {a b p w Lw LM : ℝ} (hT : Contract.Transfers C G) (hlU : lU ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lB ((p - a) * LM - b * LM ^ 2 / 2)) (hU : Contract.Surplus C G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lU s x) (hb : 0 < b) (hwp : w ≤ p)
    (hwM : a + p < 2 * w) (hLw : b * Lw = w - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lB :=
  unionBan_not_justified_of_sharesGain (hT.sharesGain hlU (Contract.Surplus.toWaste hB hU hout
    ((minimum_wage_surplus hb hwp hwM.le hLw hLM).2.2.2 hwM)).le) hB hU hout hb hwp hwM hLw hLM

theorem membership_not_justified {lM lF : C.Law} {u : W.Being} (hF : lF ∈ C.feasible)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lF s b) (hlt : ∃ s, C.welfare lM s u < C.welfare lF s u) :
    ¬ C.Justified lM := by
  obtain ⟨s, hs⟩ := hlt
  exact Contract.not_justified_of_better hF hle ⟨s, u, hs⟩

theorem strikeBan_not_justified {e u : W.Being} {lB lM : C.Law} (hne : e ≠ u) (hch : C.chance e = C.chance u)
    (hlow : ∀ s, C.welfare lB s u ≤ C.welfare lM s e ∧ C.welfare lB s u ≤ C.welfare lM s u)
    (htot : ∀ s, C.welfare lB s e + C.welfare lB s u ≤ C.welfare lM s e + C.welfare lM s u)
    (hrest : ∀ s b, b ≠ e → b ≠ u → C.welfare lB s b ≤ C.welfare lM s b)
    (hlt : ∃ s, C.welfare lB s e + C.welfare lB s u < C.welfare lM s e + C.welfare lM s u)
    (hM : lM ∈ C.feasible) : C.Superior lM lB ∧ ¬ C.Justified lB := by
  have h := paid_superior hne hch hlow htot hrest hlt
  exact ⟨h, Contract.not_justified_of_superior hM h⟩

theorem unlimitedStrike_not_superior {lU lM : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lM s b)
    (hlow : ∃ s b, C.welfare lU s b < t) : ¬ C.Superior lU lM :=
  Contract.not_superior_of_floor hfl hlow

theorem nondisclosure_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lD : C.Law} {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X} (hS : Contract.SharesGain C G lN lD)
    (hN : Contract.Surplus C G k0 lN (x0 - (cs x + π x * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (heff : cs xs + π xs * H < cs x + π x * H) :
    ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hDs hout (by linarith)

theorem nondisclosure_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 - (cs x + π x * H))) (hDs : Contract.Surplus C G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (heff : cs xs + π xs * H < cs x + π x * H) :
    ¬ C.Justified lN :=
  nondisclosure_not_justified_of_sharesGain (hS := hT.sharesGain hlD (Contract.Surplus.toWaste hN hDs hout (by
    linarith)).le) hN hDs hout heff

theorem standard_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lD : C.Law} {X ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X}
    (hS : Contract.SharesGain C G lS lD)
    (hSs : Contract.Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b)
    (heff : ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H) < ∑ i ∈ E, (cs i xbar + π i xbar * H)) :
    ¬ C.Justified lS :=
  hS.not_justified_of_surplus hSs hDs hout (by linarith)

theorem standard_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lD : C.Law}
    {X ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X}
    (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hS : Contract.Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b)
    (heff : ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H) < ∑ i ∈ E, (cs i xbar + π i xbar * H)) :
    ¬ C.Justified lS :=
  standard_not_justified_of_sharesGain (hS := hT.sharesGain hlD (Contract.Surplus.toWaste hS hDs hout (by
    linarith)).le) hS hDs hout heff

theorem hoursCap_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) :=
  Contract.mandate_stands hfl hlow

theorem race_not_justified {lR lC : C.Law} {u : W.Being} (hC : lC ∈ C.feasible)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lC s b) (hlt : ∃ s, C.welfare lR s u < C.welfare lC s u) :
    ¬ C.Justified lR :=
  membership_not_justified hC hle hlt

end Veil

namespace Models

open Classical
open Worlds.Kinds (worldK mkF mkF_badMinority mkF_value not_superior_mkF Tr mkT mkT_transfers)

theorem le_of_three {f : Fin 3 → ℝ} {t : ℝ} (hge : ∀ b, t ≤ f b) (hsum : f 0 + f 1 + f 2 ≤ 3 * t) (b : Fin 3) :
    f b ≤ t := by
  have h0 := hge 0
  have h1 := hge 1
  have h2 := hge 2
  fin_cases b
  · show f 0 ≤ t
    linarith
  · show f 1 ≤ t
    linarith
  · show f 2 ≤ t
    linarith

inductive LM

  | free

  | minWage
  deriving DecidableEq

noncomputable def wM : LM → Fin 3 → Fin 3 → ℝ
  | .free, _, b => if b = 0 then 2 else 1
  | .minWage, _, b => if b = 0 then 1 / 2 else if b = 1 then 5 / 2 else 0

noncomputable abbrev cT : Contract worldK := mkT LM Set.univ wM

instance : Nonempty cT.State := ⟨(0 : Fin 3)⟩

theorem cT_surplus (l : LM) (τ : Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cT Finset.univ (fun _ => 0) (l, τ) (∑ b, wM l 0 b) := by
  intro s
  show ∑ b ∈ Finset.univ, (wM l s b + τ s b) = 0 + ∑ b, wM l 0 b
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wM, Fin.sum_univ_three]

noncomputable def eqT : Tr := fun s b => 4 / 3 - wM .free s b

theorem cT_results :
    Contract.Transfers cT Finset.univ ∧
    ((4 : ℝ) - 1 * 2 = 0 + 1 * 2 ∧ (0 : ℝ) + 1 * 2 < 3 ∧ (4 : ℝ) - 1 * 1 = 3 ∧
      (4 - 0) * 1 - (1 + 1) * (1 : ℝ) ^ 2 / 2 = 3 ∧ (4 - 0) * 2 - (1 + 1) * (2 : ℝ) ^ 2 / 2 = 4) ∧
    (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cT.Justified (LM.minWage, τ)) ∧
    cT.Justified (LM.free, eqT) ∧ BadMinority cT := by
  have hfree : ((LM.free, (0 : Tr)) : cT.Law) ∈ cT.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, by norm_num, fun τ hτ => ?_, ?_, mkF_badMinority⟩
  · refine Contract.Transfers.not_justified_of_surplus mkT_transfers hfree (cT_surplus .minWage τ hτ)
      (cT_surplus .free 0 (fun s => by simp)) (fun s b hb => absurd (Finset.mem_univ b) hb) ?_
    norm_num [wM, Fin.sum_univ_three]
  · have hsure : ∀ s b, cT.welfare (LM.free, eqT) s b = 4 / 3 := fun s b => by
      show wM .free s b + (4 / 3 - wM .free s b) = 4 / 3
      ring
    have hfeq : ((LM.free, eqT) : cT.Law) ∈ cT.feasible := ⟨Set.mem_univ _, fun s => by
      show ∑ b, (4 / 3 - wM .free s b) = 0
      norm_num [wM, Fin.sum_univ_three]⟩

    refine Contract.justified_of_equal hfeq hsure ?_
    rintro ⟨l, τ⟩ ⟨-, hτ⟩ hge s b
    refine le_antisymm ?_ (hge s b)
    have hsum : cT.welfare (l, τ) s 0 + cT.welfare (l, τ) s 1 + cT.welfare (l, τ) s 2 ≤ 3 * (4 / 3) := by
      have h := hτ s
      simp only [Fin.sum_univ_three] at h
      show (wM l s 0 + τ s 0) + (wM l s 1 + τ s 1) + (wM l s 2 + τ s 2) ≤ 3 * (4 / 3)
      cases l <;> norm_num [wM] <;> linarith
    exact le_of_three (f := fun b => cT.welfare (l, τ) s b) (hge s) hsum b

noncomputable def wN : LM → Fin 3 → Fin 3 → ℝ
  | .free, _, b => if b = 0 then 3 else 1
  | .minWage, _, b => if b = 0 then 1 else 3 / 2

noncomputable abbrev cN : Contract worldK := mkF LM Set.univ wN (fun _ _ _ => True)

theorem cN_results :
    Contract.Surplus cN Finset.univ (fun _ => 0) LM.minWage 4 ∧ Contract.Surplus cN Finset.univ (fun _ => 0) LM.free 5 ∧
    cN.Justified LM.minWage ∧ cN.Justified LM.free ∧ BadMinority cN := by
  refine ⟨fun s => ?_, fun s => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  · show ∑ b ∈ Finset.univ, wN .minWage s b = 0 + 4
    norm_num [wN, Fin.sum_univ_three]
  · show ∑ b ∈ Finset.univ, wN .free s b = 0 + 5
    norm_num [wN, Fin.sum_univ_three]
  · cases l'
    · exact not_superior_mkF (chooser_min (3 / 2)) (by norm_num [wN, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wN, Fin.sum_univ_three])

inductive LS

  | compel

  | buyout

  | void
  deriving DecidableEq

noncomputable def sCost (s : Fin 3) : ℝ := if s = 0 then 9 / 2 else 1

noncomputable def wS : LS → Fin 3 → Fin 3 → ℝ
  | .compel, s, b => if b = 0 then 4 - 3 else if b = 1 then 3 - sCost s else 0
  | .buyout, s, b => if b = 0 then Contracts.buyerPay 4 3 4 true (decide (sCost s ≤ 4))
      else if b = 1 then Contracts.sellerWelfare 3 (sCost s) 4 true (decide (sCost s ≤ 4)) else 0
  | .void, _, _ => 0

def frS : LS → Fin 3 → Unit → Prop
  | .compel, b, _ => b ≠ 1
  | _, _, _ => True

def byS (l : LS) (b : Fin 3) (_ : Unit) : Prop := l = .compel ∧ b = 1

noncomputable abbrev cS : Contract worldK := mkF LS Set.univ wS frS

theorem cS_premise : Contracts.Surrender cS 0 1 4 3 sCost () .compel .buyout := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b h0 h1 => ?_, ?_, trivial,
    fun b w _ => trivial⟩
  · show wS .compel s 1 = 3 - sCost s
    simp [wS]
  · show wS .compel s 0 = 4 - 3
    simp [wS]
  · show wS .buyout s 1 = _
    simp [wS]
  · show wS .buyout s 0 = _
    simp [wS]
  · show wS .compel s b ≤ wS .buyout s b
    fin_cases b
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [wS]
  · show ¬ ((1 : Fin 3) ≠ 1)
    simp

theorem cS_results : ¬ cS.Justified .compel ∧ cS.Justified .buyout ∧
    cS.JustifiedWithin {l | Contract.NoSurrenderEnforced cS byS byS l} .buyout ∧
    ¬ Contract.NoSurrenderEnforced cS byS byS .compel ∧ BadMinority cS := by
  have hP := cS_premise
  have hbad : ∀ s, cS.bad s 0 → 4 < sCost s := fun s hs => by
    have : s = 0 := hs
    subst this
    norm_num [sCost]
  have hPar := hP.paretoBetter (by decide) ⟨0, hbad 0 rfl⟩
  have hB : cS.Justified .buyout := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.not_superior_of_le hPar.1
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by
        norm_num [wS, sCost, Fin.sum_univ_three, Contracts.buyerPay, Contracts.sellerWelfare])
  have hrev : ∀ b w, byS .buyout b w → ¬ byS .buyout b w := fun _ _ h => absurd h.1 (by decide)
  obtain ⟨-, h2, h3⟩ := noncompete_buyout_ok hP hrev ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hB
  exact ⟨noncompete_compelled_not_justified hP (by decide) trivial hbad (Set.mem_univ _), hB, h3, h2,
    mkF_badMinority⟩

inductive LD

  | excl

  | ban
  deriving DecidableEq

noncomputable def wD : LD → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 0 then 5 / 2 else if b = 1 then 0 else 2
  | .ban, _, b => if b = 0 then 3 else if b = 1 then 1 else 2

noncomputable abbrev cD : Contract worldK := mkF LD Set.univ wD (fun _ _ _ => True)

noncomputable def dD : Disapproval cD where
  felt l s c := wD l s c - (if l = .ban ∧ c = 0 then 1 else 0)
  disapproval l _ c := if l = .ban ∧ c = 0 then 1 else 0
  disapproval_nonneg l _ c := by
    split_ifs
    · norm_num
    · exact le_rfl
  welfare_eq l s c := by
    show wD l s c = (wD l s c - (if l = .ban ∧ c = 0 then 1 else 0)) + (if l = .ban ∧ c = 0 then 1 else 0)
    ring

theorem cD_only : dD.Only .excl .ban 1 := by
  intro s c hc
  show (wD .excl s c - (if LD.excl = .ban ∧ c = 0 then 1 else 0)) -
      (wD .ban s c - (if LD.ban = .ban ∧ c = 0 then 1 else 0)) ≤
    (if LD.ban = .ban ∧ c = 0 then 1 else 0) - (if LD.excl = .ban ∧ c = 0 then 1 else 0)
  fin_cases c
  · norm_num [wD]
  · exact absurd rfl hc
  · norm_num [wD]

theorem cD_results : ¬ cD.Justified .excl ∧ cD.Justified .ban ∧ BadMinority cD := by
  have hle : ∀ s b, wD .excl s b ≤ wD .ban s b := fun s b => by
    fin_cases b <;> norm_num [wD]
  refine ⟨exclusion_not_justified dD (Set.mem_univ _) cD_only (fun s => hle s 1)
    ⟨0, by show wD .excl 0 1 < wD .ban 0 1; norm_num [wD]⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _

noncomputable def wD2 : LD → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 0 then 3 else if b = 1 then 0 else 2
  | .ban, _, b => if b = 0 then 1 else if b = 1 then 1 else 2

noncomputable abbrev cD2 : Contract worldK := mkF LD Set.univ wD2 (fun _ _ _ => True)

theorem cD2_results : cD2.Justified .excl ∧ cD2.Justified .ban ∧ BadMinority cD2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wD2, Fin.sum_univ_three])
  · cases l'
    · exact not_superior_mkF (chooser_min 1) (by norm_num [wD2, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _

inductive LK

  | ban

  | minService

  | unlimited
  deriving DecidableEq

noncomputable def wK : LK → Fin 3 → Fin 3 → ℝ
  | .ban, _, b => if b = 0 then 4 else if b = 1 then 1 else 2
  | .minService, _, b => if b = 0 then 3 else if b = 1 then 5 / 2 else 2
  | .unlimited, _, b => if b = 0 then 5 / 2 else if b = 1 then 3 else -1

noncomputable abbrev cK : Contract worldK := mkF LK Set.univ wK (fun _ _ _ => True)

theorem cK_results : (cK.Superior .minService .ban ∧ ¬ cK.Justified .ban) ∧
    ¬ cK.Superior .unlimited .minService ∧ cK.Superior .minService .unlimited ∧ ¬ cK.Justified .unlimited ∧
    cK.Justified .minService ∧ BadMinority cK := by
  have hban := strikeBan_not_justified (C := cK) (e := 0) (u := 1) (lB := .ban) (lM := .minService)
    (by decide) rfl (fun s => by norm_num [wK]) (fun s => by norm_num [wK])
    (fun s b h0 h1 => by
      show wK .ban s b ≤ wK .minService s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wK])
    ⟨0, by norm_num [wK]⟩ (Set.mem_univ _)
  have hfl : ∀ s b, (2 : ℝ) ≤ cK.welfare .minService s b := fun s b => by
    show (2 : ℝ) ≤ wK .minService s b
    fin_cases b <;> norm_num [wK]
  have hunl := unlimitedStrike_not_superior (C := cK) (lU := .unlimited) hfl
    ⟨0, 2, by show wK .unlimited 0 2 < 2; norm_num [wK]⟩
  have hsup : cK.Superior .minService .unlimited := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mkF_value, mkF_value]
      have h := hφ.1 (show (-1 : ℝ) ≤ 2 by norm_num)
      simp only [Fin.sum_univ_three, wK]
      norm_num
      linarith
    · rw [mkF_value, mkF_value]
      norm_num [Fin.sum_univ_three, wK]
  refine ⟨hban, hunl, hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.superior_asymm hban.1
  · exact Contract.superior_irrefl _
  · exact hunl

inductive LP

  | unpaid

  | paid

  | member

  | fee
  deriving DecidableEq

noncomputable def wP : LP → Fin 3 → Fin 3 → ℝ
  | .unpaid, _, b => if b = 0 then 4 else if b = 1 then 0 else 1
  | .paid, _, b => if b = 0 then 3 else if b = 1 then 2 else 1
  | .member, _, b => if b = 0 then 3 else if b = 1 then 1 else 2
  | .fee, _, b => if b = 0 then 3 else if b = 1 then 3 / 2 else 2

noncomputable abbrev cP : Contract worldK := mkF LP Set.univ wP (fun _ _ _ => True)

theorem cP_results : cP.Superior .paid .unpaid ∧ ¬ cP.Justified .unpaid ∧ ¬ cP.Justified .member ∧
    BadMinority cP := by
  have h := paid_superior (C := cP) (o := 0) (a := 1) (lU := .unpaid) (lP := .paid) (by decide) rfl
    (fun s => by norm_num [wP]) (fun s => by norm_num [wP])
    (fun s b h0 h1 => by
      show wP .unpaid s b ≤ wP .paid s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wP])
    ⟨0, by norm_num [wP]⟩
  refine ⟨h, Contract.not_justified_of_superior (Set.mem_univ _) h,
    membership_not_justified (C := cP) (lM := .member) (lF := .fee) (u := 1) (Set.mem_univ _)
      (fun s b => by
        show wP .member s b ≤ wP .fee s b
        fin_cases b <;> norm_num [wP])
      ⟨0, by show wP .member 0 1 < wP .fee 0 1; norm_num [wP]⟩, mkF_badMinority⟩

inductive LH

  | race

  | cap

  | lift
  deriving DecidableEq

noncomputable def wH : LH → Fin 3 → Fin 3 → ℝ
  | .race, _, b => if b = 0 then 3 else 1
  | .cap, _, b => if b = 0 then 3 else 2
  | .lift, _, b => if b = 0 then 3 else if b = 1 then 3 else 0

noncomputable abbrev cH : Contract worldK := mkF LH Set.univ wH (fun _ _ _ => True)

theorem cH_results (compt : cH.State → worldK.Being → Prop) :
    ((∀ o, racePay 4 1 false o < racePay 4 1 true o) ∧ racePay 4 1 true true < racePay 4 1 false false) ∧
    ¬ cH.Justified .race ∧ cH.Justified .cap ∧ ¬ cH.PrefersP (cH.judged compt .cap .lift 1) (cH.welfare .cap) ∧
    BadMinority cH := by
  have hle : ∀ s b, wH .race s b ≤ wH .cap s b := fun s b => by fin_cases b <;> norm_num [wH]
  have hfl : ∀ s c, (2 : ℝ) ≤ cH.welfare .cap s c := fun s c => by
    show (2 : ℝ) ≤ wH .cap s c
    fin_cases c <;> norm_num [wH]
  refine ⟨rat_race (by norm_num) (by norm_num),
    race_not_justified (C := cH) (lR := .race) (lC := .cap) (u := 1) (Set.mem_univ _) hle
      ⟨0, by show wH .race 0 1 < wH .cap 0 1; norm_num [wH]⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    hoursCap_stands hfl ⟨0, 2, by decide, by show wH .lift 0 2 < 2; norm_num [wH]⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_floor hfl ⟨0, 2, by show wH .lift 0 2 < 2; norm_num [wH]⟩

theorem coate_loury_example :
    CLEq (fun x => x / 2) 1 (1 / 3) ((fun x : ℝ => x / 2) 1) true ∧ CLEq (fun x => x / 2) 1 (1 / 3) 0 false :=
  coate_loury (by norm_num) (by norm_num) (by norm_num)

@[deprecated (since := "2026-12-11")] alias mk := Worlds.Kinds.mkF
@[deprecated (since := "2026-12-11")] alias mk_badMinority := Worlds.Kinds.mkF_badMinority
@[deprecated (since := "2026-12-11")] alias mk_value := Worlds.Kinds.mkF_value
@[deprecated (since := "2026-12-11")] alias not_superior_mk := Worlds.Kinds.not_superior_mkF
@[deprecated (since := "2026-12-11")] alias Tr := Worlds.Kinds.Tr
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Kinds.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Kinds.mkT_transfers

end Models

@[deprecated (since := "2026-12-11")] alias Surplus := Contract.Surplus
@[deprecated (since := "2026-12-11")] alias not_justified_of_lower_surplus := Contract.Transfers.not_justified_of_surplus

@[deprecated (since := "2026-12-11")] alias matchSurplus := Lex.matchSurplus
@[deprecated (since := "2026-12-11")] alias match_le := Lex.match_le
@[deprecated (since := "2026-12-11")] alias individual_beats_group := Lex.individual_beats_group
@[deprecated (since := "2026-12-11")] alias individual_beats_group_strict := Lex.individual_beats_group_strict

end Lex.Employment
