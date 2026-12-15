import Lex.Sanctions
import Lex.Employment
import Lex.CostBenefit
import Lex.Concentration
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset

namespace Lex.Antitrust

open Contract

section Scoped

end Scoped

section Cartels

def profit (a b c Q : ℝ) : ℝ := (a - b * Q - c) * Q

noncomputable def consumerSurplus (b Q : ℝ) : ℝ := b * Q ^ 2 / 2

theorem cartel_gain {a b c QM QE : ℝ} (hb : 0 < b) (hac : c < a) (hQM : 2 * b * QM = a - c)
    (hQE : b * QE = a - c) :
    profit a b c QE = 0 ∧ (∀ Q, profit a b c Q ≤ profit a b c QM) ∧ profit a b c QM = (a - c) ^ 2 / (4 * b) ∧
      consumerSurplus b QE - consumerSurplus b QM = profit a b c QM + (a - c) ^ 2 / (8 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hE2 : QE = 2 * QM := by
    have : b * QE = b * (2 * QM) := by linarith
    exact mul_left_cancel₀ hb0 this
  have ha : a = 2 * b * QM + c := by linarith
  subst hE2 ha
  refine ⟨?_, fun Q => ?_, ?_, ?_⟩
  · unfold profit; ring
  · unfold profit; nlinarith [mul_nonneg hb.le (sq_nonneg (Q - QM))]
  · unfold profit; field_simp; ring
  · unfold consumerSurplus profit; field_simp; ring

noncomputable def reportCost (rL rB : ℝ) (k : ℕ) : ℝ := (rL + ((k : ℝ) - 1) * rB) / k

noncomputable def silentCost (p F : ℝ) (k : ℕ) : ℝ := if k = 0 then p * F else F

theorem silence_breaks {p F rL rB : ℝ} (hpF : rL < p * F) (hF : rL < F) (hB : rB ≤ F)
    (k : ℕ) : reportCost rL rB (k + 1) < silentCost p F k := by
  unfold reportCost silentCost
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    norm_num
    linarith
  · rw [ite_eq_right hk]
    push_cast
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ k)]

theorem report_eq {F rL rB : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : rL ≤ F) (hB : rB ≤ F) :
    reportCost rL rB n ≤ F := by
  unfold reportCost
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]

theorem silence_stable {p F rL rB : ℝ} (h : p * F ≤ rL) : silentCost p F 0 ≤ reportCost rL rB 1 := by
  unfold silentCost reportCost
  norm_num
  exact h

theorem leniency_cost (F : ℝ) (n : ℕ) : reportCost 0 F n = ((n : ℝ) - 1) / n * F := by
  unfold reportCost
  ring

theorem leniency_cost_ge_half {F : ℝ} {n : ℕ} (hn : 2 ≤ n) (hF : 0 ≤ F) : F / 2 ≤ reportCost 0 F n := by
  rw [leniency_cost]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : ((n : ℝ) - 1) / n * F - F / 2 = ((n : ℝ) - 2) / (2 * n) * F := by
    field_simp
    ring
  have : 0 ≤ ((n : ℝ) - 2) / (2 * n) * F := mul_nonneg (div_nonneg (by linarith) (by positivity)) hF
  linarith

theorem leniency_deters_more_iff {p F : ℝ} {n : ℕ} (hF : 0 < F) :
    p * F < reportCost 0 F n ↔ p < ((n : ℝ) - 1) / n := by
  rw [leniency_cost]
  exact ⟨fun h => lt_of_mul_lt_mul_right h hF.le, fun h => mul_lt_mul_of_pos_right h hF⟩

theorem leniency_deters_any_p {p F g : ℝ} {n : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hF : 0 < F) (hg : g ≤ F / 2) :
    (∀ k : ℕ, reportCost 0 F (k + 1) < silentCost p F k) ∧ g ≤ reportCost 0 F n :=
  ⟨silence_breaks (mul_pos hp hF) hF le_rfl, hg.trans (leniency_cost_ge_half hn hF.le)⟩

theorem leniency_example :
    (∀ k : ℕ, reportCost 0 2 (k + 1) < silentCost (1 / 10) 2 k) ∧ (1 : ℝ) ≤ reportCost 0 2 3 ∧
      (1 / 10 : ℝ) * 2 < 1 :=
  ⟨(leniency_deters_any_p (g := 1) (n := 3) (p := 1 / 10) (F := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1,
    (leniency_deters_any_p (g := 1) (n := 3) (p := 1 / 10) (F := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2,
    by norm_num⟩

variable {W : World} {C : Contract W}

theorem cartel_fine_required_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lVoid lFine : C.Law} {a b c QM QE E : ℝ} (hS : Contract.SharesGain C G lVoid lFine)
    (hV : Contract.Surplus C G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ s x, x ∉ G → C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b) (hac : c < a)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hE : E < (a - c) ^ 2 / (8 * b)) :
    ¬ C.Justified lVoid := by
  obtain ⟨-, -, -, h4, h5, -⟩ := MarketFailures.linear_monopoly hb hac hQM hQE
  exact hS.not_justified_of_surplus hV hF hout (by linarith)

theorem cartel_fine_required [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lVoid lFine : C.Law}
    {a b c QM QE E : ℝ} (hT : Contract.Transfers C G) (hlF : lFine ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ s x, x ∉ G → C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b) (hac : c < a)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hE : E < (a - c) ^ 2 / (8 * b)) :
    ¬ C.Justified lVoid := by
  obtain ⟨-, -, -, h4, h5, -⟩ := MarketFailures.linear_monopoly hb hac hQM hQE
  exact cartel_fine_required_of_sharesGain
    (hT.sharesGain hlF (Contract.Surplus.toWaste hV hF hout (by linarith)).le) hV hF hout hb hac hQM hQE hE

end Cartels

section Collusion

noncomputable def stream (δ s : ℝ) : ℝ := s / (1 - δ)

noncomputable def devStream (δ d : ℝ) (k : ℕ) : ℝ := d * (1 - δ ^ k) / (1 - δ)

theorem stream_eq_tsum {δ s : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : stream δ s = ∑' t : ℕ, s * δ ^ t := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, stream, div_eq_mul_inv]

theorem devStream_eq_sum {δ d : ℝ} (h1 : δ ≠ 1) (k : ℕ) : devStream δ d k = ∑ t ∈ range k, d * δ ^ t := by
  rw [← Finset.mul_sum, geom_sum_eq h1, devStream]
  have h2 : δ - 1 ≠ 0 := sub_ne_zero.2 h1
  have h3 : 1 - δ ≠ 0 := fun h => h1 (by linarith)
  field_simp
  ring

def Sustains (δ s d : ℝ) (k : ℕ) : Prop := devStream δ d k ≤ stream δ s

theorem sustains_iff {δ s d : ℝ} {k : ℕ} (h1 : δ < 1) : Sustains δ s d k ↔ d * (1 - δ ^ k) ≤ s := by
  unfold Sustains devStream stream
  exact div_le_div_iff_of_pos_right (by linarith)

theorem bertrand_iff {δ π : ℝ} {n : ℕ} (hn : 0 < n) (hπ : 0 < π) (h1 : δ < 1) :
    Sustains δ (π / n) π 1 ↔ 1 - 1 / (n : ℝ) ≤ δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sustains_iff h1, pow_one, le_div_iff₀ hn']
  have e : 1 - 1 / (n : ℝ) ≤ δ ↔ (1 - δ) * n ≤ 1 := by
    rw [sub_le_comm, le_div_iff₀ hn']
  rw [e]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

theorem fewer_sellers {δ π : ℝ} {n n' : ℕ} (hn : 0 < n) (hnn : n ≤ n') (hπ : 0 < π) (h1 : δ < 1)
    (h : Sustains δ (π / n') π 1) : Sustains δ (π / n) π 1 := by
  have hn' : 0 < n' := lt_of_lt_of_le hn hnn
  rw [bertrand_iff hn' hπ h1] at h
  rw [bertrand_iff hn hπ h1]
  have : 1 / (n' : ℝ) ≤ 1 / n :=
    one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast hnn)
  linarith

theorem shared_pricer {δ π : ℝ} {n m : ℕ} (hmn : m < n) (hπ : 0 < π) (h1 : δ < 1)
    (h : Sustains δ (π / n) π 1) : Sustains δ (π / ((n - m : ℕ) : ℝ)) π 1 :=
  fewer_sellers (by omega) (by omega) hπ h1 h

theorem enough_sellers {δ π : ℝ} {n : ℕ} (hn : 0 < n) (hπ : 0 < π) (h1 : δ < 1) (h : 1 < (1 - δ) * n) :
    ¬ Sustains δ (π / n) π 1 := by
  rw [bertrand_iff hn hπ h1]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro hd
  have h2 : 1 - δ ≤ 1 / (n : ℝ) := by linarith
  rw [le_div_iff₀ hn'] at h2
  linarith

theorem sustains_of_faster {δ s d : ℝ} {k k' : ℕ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hd : 0 ≤ d) (hk : k' ≤ k)
    (h : Sustains δ s d k) : Sustains δ s d k' := by
  rw [sustains_iff h1] at h ⊢
  have hp : δ ^ k ≤ δ ^ k' := pow_le_pow_of_le_one h0 h1.le hk
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - δ ^ k' ≤ 1 - δ ^ k by linarith) hd]

theorem horizon_breaks {δ s d : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (_hs : 0 ≤ s) (hsd : s < d) :
    ∃ K : ℕ, ∀ k, K ≤ k → ¬ Sustains δ s d k := by
  obtain ⟨K, hK⟩ := General.exists_mul_pow_lt (a := d) h0 h1 (sub_pos.2 hsd)
  refine ⟨K, fun k hk hS => ?_⟩
  rw [sustains_iff h1, mul_sub, mul_one] at hS
  linarith [hK k hk]

end Collusion

section Predation

noncomputable def predValue (δ πP πD πM q : ℝ) : ℝ := πP + δ * (q * πM + (1 - q) * πD) / (1 - δ)

theorem predation_pays_iff {δ πP πD πM q : ℝ} (h1 : δ < 1) :
    stream δ πD < predValue δ πP πD πM q ↔ (1 - δ) * (πD - πP) < δ * q * (πM - πD) := by
  have h : 0 < 1 - δ := by linarith
  have hne : 1 - δ ≠ 0 := h.ne'
  have e : predValue δ πP πD πM q - stream δ πD =
      ((1 - δ) * (πP - πD) + δ * q * (πM - πD)) / (1 - δ) := by
    unfold predValue stream
    field_simp
    ring
  constructor
  · intro hlt
    have h2 : 0 < ((1 - δ) * (πP - πD) + δ * q * (πM - πD)) / (1 - δ) := by rw [← e]; linarith
    have h3 := mul_pos h2 h
    rw [div_mul_cancel₀ _ hne] at h3
    linarith
  · intro hlt
    have h2 : 0 < ((1 - δ) * (πP - πD) + δ * q * (πM - πD)) / (1 - δ) := div_pos (by linarith) h
    rw [← e] at h2
    linarith

theorem no_recoupment {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hrec : q * (πM - πD) ≤ 0)
    (hP : πP < πD) : ¬ stream δ πD < predValue δ πP πD πM q := by
  rw [predation_pays_iff h1]
  intro h
  have ha : 0 < (1 - δ) * (πD - πP) := mul_pos (by linarith) (by linarith)
  have hb : δ * (q * (πM - πD)) ≤ 0 := by nlinarith
  have e : δ * q * (πM - πD) = δ * (q * (πM - πD)) := by ring
  linarith

theorem predation_needs_recoupment {δ πP πD πM q : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hq : 0 ≤ q) (hP : πP < 0)
    (hD : 0 ≤ πD) (h : stream δ πD < predValue δ πP πD πM q) : 0 < q ∧ πD < πM := by
  rw [predation_pays_iff h1] at h
  have ha : 0 < (1 - δ) * (πD - πP) := mul_pos (by linarith) (by linarith)
  have hpos : 0 < δ * q * (πM - πD) := lt_trans ha h
  constructor
  · by_contra hq0
    push Not at hq0
    have hq' : q = 0 := le_antisymm hq0 hq
    rw [hq'] at hpos
    simp at hpos
  · by_contra hM
    push Not at hM
    nlinarith [mul_nonneg h0 hq]

theorem below_cost_loses {p c y : ℝ} (hp : p < c) (hy : 0 < y) : (p - c) * y < 0 :=
  mul_neg_of_neg_of_pos (by linarith) hy

theorem predation_example : stream (1 / 2) 1 < predValue (1 / 2) (-1) 1 4 1 := by
  rw [predation_pays_iff (by norm_num)]
  norm_num

end Predation

section Exclusive

def Entry (N S m : ℕ) : Prop := m + S ≤ N

instance (N S m : ℕ) : Decidable (Entry N S m) := inferInstanceAs (Decidable (m + S ≤ N))

noncomputable def freePay (uM uE : ℝ) (N S m : ℕ) : ℝ := if Entry N S m then uE else uM

theorem rrw {uM uE x : ℝ} {N m : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (hx : 0 ≤ x) :
    ¬ Entry N N m ∧ freePay uM uE N (N - 1) m ≤ uM + x := by
  refine ⟨fun h => by unfold Entry at h; omega, ?_⟩
  unfold freePay
  rw [ite_eq_right (by unfold Entry; omega)]
  linarith

theorem chicago_iff {uM uE x : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    freePay uM uE N (N - 1) 1 ≤ uM + x ↔ uE - uM ≤ x := by
  unfold freePay
  rw [ite_eq_left (by unfold Entry; omega)]
  constructor <;> intro h <;> linarith

theorem chicago {uM uE x πM πE : ℝ} {N : ℕ} (hN : 1 ≤ N) (heq : freePay uM uE N (N - 1) 1 ≤ uM + x)
    (heff : πM + N * uM < πE + N * uE) : πM - N * x < πE := by
  have hx := (chicago_iff hN).1 heq
  have : (N : ℝ) * (uE - uM) ≤ N * x := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N)
  nlinarith

theorem signing_dominant {uM uE x : ℝ} (hx : uE - uM ≤ x) (huE : uM ≤ uE) (N S m : ℕ) :
    freePay uM uE N S m ≤ uM + x := by
  unfold freePay
  split_ifs <;> linarith

theorem segal_whinston {N m : ℕ} (hm : m ≤ N) : ¬ Entry N (N - m + 1) m := by
  unfold Entry
  omega

theorem segal_whinston_example :
    ¬ Entry 3 (3 - 2 + 1) 2 ∧ ((3 - 2 + 1 : ℕ) : ℝ) * 1 < 5 / 2 ∧ (5 / 2 : ℝ) < 3 * 1 := by
  refine ⟨segal_whinston (by norm_num), by norm_num, by norm_num⟩

end Exclusive

section Tying

theorem single_monopoly_profit {vA vB pR cA cM P : ℝ} (hR : pR ≤ cM) (hbuy : vB - pR ≤ vA + vB - P) :
    P - cA - cM ≤ vA - cA := by
  linarith

theorem whinston {n1 n2 vA vB cA cM cR K : ℝ} (h2 : 0 ≤ n2) (hn : 0 < n1 + n2) (hv : cM < vB)
    (hviable : K ≤ (n1 + n2) * (cM - cR)) (hfore : (cM - cR) * n2 < K) :
    (∀ pR, pR ≤ cM → (pR - cR) * n2 - K < 0) ∧
    (n1 * (vA + vB - cA - cM) + n2 * (vB - cM)) - n1 * (vA - cA) = (n1 + n2) * (vB - cM) ∧
    0 < (n1 + n2) * (vB - cM) ∧
    (n1 * (vA - cA) + (n1 + n2) * (vB - cR) - K) - (n1 * (vA - cA) + (n1 + n2) * (vB - cM)) =
      (n1 + n2) * (cM - cR) - K ∧ 0 ≤ (n1 + n2) * (cM - cR) - K := by
  refine ⟨fun pR hpR => ?_, by ring, mul_pos hn (by linarith), by ring, by linarith⟩
  have : (pR - cR) * n2 ≤ (cM - cR) * n2 := mul_le_mul_of_nonneg_right (by linarith) h2
  linarith

theorem whinston_example : (1 : ℝ) * 1 < 3 / 2 ∧ (3 / 2 : ℝ) ≤ (1 + 1) * (2 - 1) ∧ (2 : ℝ) < 3 := by
  norm_num

theorem rival_stays {n2 cM cR K : ℝ} (h : K ≤ (cM - cR) * n2) : 0 ≤ (cM - cR) * n2 - K := by
  linarith

end Tying

section Facility

theorem access_least_cost {SM SC K r : ℝ} : (SM < SC - r ↔ r < SC - SM) ∧ (SC - K < SC - r ↔ r < K) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem access_price_keeps_investment {πO a c qR I : ℝ} (hq : 0 < qR) (ha : c + (I - πO) / qR ≤ a) :
    I ≤ πO + (a - c) * qR := by
  have h : (I - πO) / qR ≤ a - c := by linarith
  rw [div_le_iff₀ hq] at h
  linarith

theorem margin_squeeze {p a d dR y : ℝ} (hsq : p - a < d) (hR : d ≤ dR) (hy : 0 < y) : (p - a - dR) * y < 0 :=
  mul_neg_of_neg_of_pos (by linarith) hy

end Facility

section Discrimination

variable {ι : Type*}

def tsurplus (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q : ι → ℝ) : ℝ := ∑ i ∈ I, (u i (q i) - c * q i)

theorem varian_upper {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + p0 i * (y - q0 i)) :
    tsurplus I u c q - tsurplus I u c q0 ≤ ∑ i ∈ I, (p0 i - c) * (q i - q0 i) := by
  unfold tsurplus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have := hsup i hi (q i)
  nlinarith

theorem varian_lower {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q i) + p i * (y - q i)) :
    ∑ i ∈ I, (p i - c) * (q i - q0 i) ≤ tsurplus I u c q - tsurplus I u c q0 := by
  unfold tsurplus
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have := hsup i hi (q0 i)
  nlinarith

theorem schmalensee {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + P * (y - q0 i)) (hP : c ≤ P)
    (hout : ∑ i ∈ I, q i ≤ ∑ i ∈ I, q0 i) : tsurplus I u c q ≤ tsurplus I u c q0 := by
  have h : tsurplus I u c q - tsurplus I u c q0 ≤ ∑ i ∈ I, (P - c) * (q i - q0 i) := varian_upper hsup
  have e : ∑ i ∈ I, (P - c) * (q i - q0 i) = (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 : (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) ≤ (P - c) * 0 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem schmalensee_strict {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q0 i) + P * (y - q0 i)) (hP : c < P)
    (hout : ∑ i ∈ I, q i < ∑ i ∈ I, q0 i) : tsurplus I u c q < tsurplus I u c q0 := by
  have h : tsurplus I u c q - tsurplus I u c q0 ≤ ∑ i ∈ I, (P - c) * (q i - q0 i) := varian_upper hsup
  have e : ∑ i ∈ I, (P - c) * (q i - q0 i) = (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 : (P - c) * (∑ i ∈ I, q i - ∑ i ∈ I, q0 i) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

theorem schmalensee_of_deriv {I : Finset ι} {u : ι → ℝ → ℝ} {c P : ℝ} {q q0 : ι → ℝ}
    (hc : ∀ i ∈ I, ConcaveOn ℝ Set.univ (u i)) (hd : ∀ i ∈ I, HasDerivAt (u i) P (q0 i)) (hP : c ≤ P)
    (hout : ∑ i ∈ I, q i ≤ ∑ i ∈ I, q0 i) : tsurplus I u c q ≤ tsurplus I u c q0 :=
  schmalensee (fun i hi y => MarketFailures.concave_tangent (hc i hi) (hd i hi) y) hP hout

theorem schmalensee_example :
    tsurplus (univ : Finset (Fin 2)) (fun _ q => 4 * q - q ^ 2 / 2) 1 ![3, 0] <
      tsurplus (univ : Finset (Fin 2)) (fun _ q => 4 * q - q ^ 2 / 2) 1 ![2, 2] := by
  refine schmalensee_strict (P := 2) (fun i _ y => ?_) (by norm_num) ?_
  · fin_cases i <;> norm_num <;> nlinarith [sq_nonneg (y - 2)]
  · norm_num [Fin.sum_univ_two]

theorem opening_markets {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q i) + p i * (y - q i)) (hp : ∀ i ∈ I, c ≤ p i)
    (hq : ∀ i ∈ I, q0 i ≤ q i) : tsurplus I u c q0 ≤ tsurplus I u c q := by
  have h := varian_lower (c := c) (q0 := q0) hsup
  have h2 : 0 ≤ ∑ i ∈ I, (p i - c) * (q i - q0 i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (by linarith [hp i hi]) (by linarith [hq i hi])
  linarith

variable {W : World} {C : Contract W}

theorem traitPrice_not_justified {α : Type*} [Nonempty C.State] {G : Finset W.Being} {lT lU : C.Law} {a q : ℝ}
    (τ : W.Being → α) (ρ : α → ℝ) (hT : ∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b))
    (hU : ∀ s, ∀ b ∈ G, C.welfare lU s b = a - q) (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b = C.welfare lU s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hdiff : q < ρ (τ b₀)) (hf : lU ∈ C.feasible) : C.Superior lU lT ∧ ¬ C.Justified lT :=
  Insurance.traitRating_not_justified τ ρ hT hU hbud hout hb₀ hdiff hf

end Discrimination

section Vertical

theorem retail_best (a w p : ℝ) : (p - w) * (a - p) ≤ ((a + w) / 2 - w) * (a - (a + w) / 2) := by
  nlinarith [sq_nonneg (p - (a + w) / 2)]

theorem wholesale_best (a c w : ℝ) :
    (w - c) * (a - (a + w) / 2) ≤ ((a + c) / 2 - c) * (a - (a + (a + c) / 2) / 2) := by
  nlinarith [sq_nonneg (w - (a + c) / 2)]

theorem spengler {a b c : ℝ} (hb : 0 < b) (hc : c < a) :
    (a + c) / 2 < (3 * a + c) / 4 ∧
    ((a + c) / 2 - c) * ((a - (3 * a + c) / 4) / b) + ((3 * a + c) / 4 - (a + c) / 2) * ((a - (3 * a + c) / 4) / b)
      < ((a + c) / 2 - c) * ((a - (a + c) / 2) / b) ∧
    (a - (3 * a + c) / 4) ^ 2 / (2 * b) < (a - (a + c) / 2) ^ 2 / (2 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hX : 0 < (a - c) ^ 2 := pow_pos (sub_pos.2 hc) 2
  refine ⟨by linarith, ?_, ?_⟩
  · have e : ((a + c) / 2 - c) * ((a - (a + c) / 2) / b) -
        (((a + c) / 2 - c) * ((a - (3 * a + c) / 4) / b) + ((3 * a + c) / 4 - (a + c) / 2) * ((a - (3 * a + c) / 4) / b))
        = (a - c) ^ 2 / (16 * b) := by
      field_simp
      ring
    have : 0 < (a - c) ^ 2 / (16 * b) := div_pos hX (by positivity)
    linarith
  · have e : (a - (a + c) / 2) ^ 2 / (2 * b) - (a - (3 * a + c) / 4) ^ 2 / (2 * b) = 3 * (a - c) ^ 2 / (32 * b) := by
      field_simp
      ring
    have : 0 < 3 * (a - c) ^ 2 / (32 * b) := div_pos (by linarith) (by positivity)
    linarith

theorem max_rpm {a c w p : ℝ} (hcw : c ≤ w) (hp : p ≤ (a + c) / 2) :
    (p - w) * (a - p) ≤ ((a + c) / 2 - w) * (a - (a + c) / 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (show (0 : ℝ) ≤ a + w - (a + c) / 2 - p by linarith)]

theorem rpm_harmless_of_many {δ π : ℝ} {n k : ℕ} (hn : 0 < n) (hπ : 0 < π) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hk : 1 ≤ k) (h : 1 < (1 - δ) * n) : ¬ Sustains δ (π / n) π k := fun hS =>
  enough_sellers hn hπ h1 h (sustains_of_faster h0 h1 hπ.le hk hS)

theorem rpm_facilitates_example : Sustains (3 / 5) (1 / 2) 1 1 ∧ ¬ Sustains (3 / 5) (1 / 2) 1 3 := by
  rw [sustains_iff (by norm_num), sustains_iff (by norm_num)]
  norm_num

variable {W : World} {C : Contract W}

theorem separation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lSep lInt : C.Law} {πS πI : ℝ} (hSG : Contract.SharesGain C G lSep lInt)
    (hS : Contract.Surplus C G k0 lSep πS) (hIs : Contract.Surplus C G k0 lInt πI)
    (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b) (hlt : πS < πI) : ¬ C.Justified lSep :=
  hSG.not_justified_of_surplus hS hIs hout hlt

theorem separation_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lSep lInt : C.Law}
    {πS πI : ℝ} (hT : Contract.Transfers C G) (hI : lInt ∈ C.feasible) (hS : Contract.Surplus C G k0 lSep πS)
    (hIs : Contract.Surplus C G k0 lInt πI) (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b)
    (hlt : πS < πI) : ¬ C.Justified lSep :=
  separation_not_justified_of_sharesGain (hT.sharesGain hI (Contract.Surplus.toWaste hS hIs hout hlt).le) hS hIs hout
    hlt

end Vertical

section Merger

noncomputable def ts (a b c q : ℝ) : ℝ := (a - c) * q - b * q ^ 2 / 2

theorem williamson_identity {a b p0 p1 c0 c1 q0 q1 : ℝ} (h0 : b * q0 = a - p0) (h1 : b * q1 = a - p1) :
    ts a b c1 q1 - ts a b c0 q0 = (c0 - c1) * q1 - (q0 - q1) * ((p0 + p1) / 2 - c0) := by
  have hp0 : p0 = a - b * q0 := by linarith
  have hp1 : p1 = a - b * q1 := by linarith
  subst hp0 hp1
  unfold ts
  ring

theorem williamson {a b p1 c0 c1 q0 q1 : ℝ} (h0 : b * q0 = a - c0) (h1 : b * q1 = a - p1) :
    ts a b c1 q1 - ts a b c0 q0 = (c0 - c1) * q1 - b * (q0 - q1) ^ 2 / 2 := by
  rw [williamson_identity h0 h1]
  have hp : p1 = c0 + b * (q0 - q1) := by linarith
  subst hp
  ring

theorem williamson_iff {a b p1 c0 c1 q0 q1 : ℝ} (h0 : b * q0 = a - c0) (h1 : b * q1 = a - p1) :
    ts a b c0 q0 < ts a b c1 q1 ↔ b * (q0 - q1) ^ 2 < 2 * ((c0 - c1) * q1) := by
  have := williamson (c1 := c1) h0 h1
  constructor <;> intro h <;> linarith

theorem consumer_loss {b q0 q1 : ℝ} (hb : 0 < b) (hq1 : 0 ≤ q1) (hq : q1 < q0) :
    consumerSurplus b q1 < consumerSurplus b q0 := by
  unfold consumerSurplus
  have : q1 ^ 2 < q0 ^ 2 := by nlinarith
  nlinarith

theorem standards_diverge : ts 10 1 4 6 < ts 10 1 3 5 ∧ consumerSurplus 1 5 < consumerSurplus 1 6 := by
  unfold ts consumerSurplus
  norm_num

variable {W : World} {C : Contract W}

theorem blocking_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBlock lMerge : C.Law} {x y : ℝ} (hS : Contract.SharesGain C G lBlock lMerge)
    (hB : Contract.Surplus C G k0 lBlock x) (hMs : Contract.Surplus C G k0 lMerge y)
    (hout : ∀ s b, b ∉ G → C.welfare lBlock s b ≤ C.welfare lMerge s b) (hxy : x < y) : ¬ C.Justified lBlock :=
  hS.not_justified_of_surplus hB hMs hout hxy

theorem blocking_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBlock lMerge : C.Law}
    {x y : ℝ} (hT : Contract.Transfers C G) (hM : lMerge ∈ C.feasible) (hB : Contract.Surplus C G k0 lBlock x)
    (hMs : Contract.Surplus C G k0 lMerge y) (hout : ∀ s b, b ∉ G → C.welfare lBlock s b ≤ C.welfare lMerge s b)
    (hxy : x < y) : ¬ C.Justified lBlock :=
  blocking_not_justified_of_sharesGain (hT.sharesGain hM (Contract.Surplus.toWaste hB hMs hout hxy).le) hB hMs hout
    hxy

theorem merger_not_superior_of_regressive {lBlock lMerge : C.Law} {m : ℝ} (hR : C.Regressive lMerge lBlock m)
    (hloss : ∃ s b, C.welfare lMerge s b < C.welfare lBlock s b) : ¬ C.Superior lMerge lBlock :=
  Contract.not_superior_of_regressive hR hloss

theorem cap_backstop (E : Concentration.Exposure C) {lMerge lBlock : C.Law} {G e D Ds : ℝ}
    (hM : E.Gives lMerge (G + e) (G + e - D)) (hB : E.Gives lBlock G (G - Ds)) (hBf : lBlock ∈ C.feasible)
    (he : 0 ≤ e) (hDs : 0 ≤ Ds) (hw : e + Ds ≤ D) (h : (1 - E.p) * e < E.p * (D - e - Ds)) :
    ¬ C.Justified lMerge :=
  E.not_justified_riskier hM hB hBf (by linarith) (by linarith) (by linarith) (by
    have : G - Ds - (G + e - D) = D - e - Ds := by ring
    rw [this, show G + e - G = e by ring]
    exact h)

end Merger

section Platforms

noncomputable def reachB (interop : Bool) (N : ℕ) : ℝ := if interop then (N : ℝ) - 1 else 0

def StaysOnA (vA vB β s : ℝ) (interop : Bool) (N : ℕ) : Prop :=
  vB + β * reachB interop N - s ≤ vA + β * ((N : ℝ) - 1)

theorem staysOnA_iff {vA vB β s : ℝ} {N : ℕ} : StaysOnA vA vB β s false N ↔ vB - vA ≤ β * ((N : ℝ) - 1) + s := by
  unfold StaysOnA reachB
  simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

theorem lockin_large {vA vB β : ℝ} (hβ : 0 < β) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → StaysOnA vA vB β 0 false N := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((vB - vA) / β + 1)
  refine ⟨N0, fun N hN => ?_⟩
  rw [staysOnA_iff]
  have hN' : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (vB - vA) / β < (N : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hβ] at h2
  nlinarith

theorem split_unstable {v β : ℝ} {N k : ℕ} (hβ : 0 < β) (hkN : 2 * k ≤ N) :
    v + β * ((k : ℝ) - 1) < v + β * ((N : ℝ) - k) := by
  have h2 : (2 * k : ℝ) ≤ N := by exact_mod_cast hkN
  have h3 : ((k : ℝ) - 1) < (N : ℝ) - k := by linarith
  nlinarith

theorem staysOnA_interop_iff {vA vB β s : ℝ} {N : ℕ} : StaysOnA vA vB β s true N ↔ vB - vA ≤ s := by
  unfold StaysOnA reachB
  simp only [ite_true]
  constructor <;> intro h <;> linarith

theorem portability_iff {vA vB β : ℝ} {N : ℕ} : StaysOnA vA vB β 0 true N ↔ vB ≤ vA := by
  rw [staysOnA_interop_iff]
  constructor <;> intro h <;> linarith

theorem no_network_no_lockin {vA vB : ℝ} {N : ℕ} : StaysOnA vA vB 0 0 false N ↔ vB ≤ vA := by
  rw [staysOnA_iff]
  constructor <;> intro h <;> linarith

theorem split_loss {β : ℝ} {N k : ℕ} (hk : k ≤ N) :
    β * ((N : ℝ) * ((N : ℝ) - 1)) - β * ((k : ℝ) * ((k : ℝ) - 1) + ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) - 1)) =
      2 * β * k * ((N - k : ℕ) : ℝ) := by
  rw [Nat.cast_sub hk]
  ring

theorem two_sided_iff {p c e : ℝ} : (∀ θ : ℝ, p ≤ θ ↔ c ≤ θ + e) ↔ p = c - e := by
  constructor
  · intro h
    have h1 := (h p).1 le_rfl
    have h2 := (h (c - e)).2 (by linarith)
    linarith
  · rintro rfl θ
    constructor <;> intro h <;> linarith

theorem efficient_side_below_cost {p c e : ℝ} (h : ∀ θ : ℝ, p ≤ θ ↔ c ≤ θ + e) (he : 0 < e) : p < c := by
  rw [two_sided_iff.1 h]
  linarith

end Platforms

section StateAid

theorem race_dissipates {B lam σ : ℝ} (hlam : 0 ≤ lam)
    (hloser : ∀ σ', σ < σ' → B - (1 + lam) * σ' ≤ 0) (hwinner : 0 ≤ B - (1 + lam) * σ) :
    σ = B / (1 + lam) := by
  have h1 : 0 < 1 + lam := by linarith
  have h1ne : (1 + lam) ≠ 0 := h1.ne'
  have hge : B ≤ (1 + lam) * σ := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < (B - (1 + lam) * σ) / (2 * (1 + lam)) := div_pos (by linarith) (by linarith)
    have h3 := hloser (σ + (B - (1 + lam) * σ) / (2 * (1 + lam))) (by linarith)
    have e : (1 + lam) * (σ + (B - (1 + lam) * σ) / (2 * (1 + lam))) = (1 + lam) * σ + (B - (1 + lam) * σ) / 2 := by
      field_simp
    linarith
  rw [eq_div_iff h1ne]
  linarith

theorem race_loss {B lam : ℝ} (hlam : 0 < lam) (hB : 0 < B) :
    B - (B / (1 + lam) + (B - (1 + lam) * (B / (1 + lam)))) = lam * B / (1 + lam) ∧ 0 < lam * B / (1 + lam) := by
  have h1 : (1 + lam) ≠ 0 := by linarith
  refine ⟨?_, by positivity⟩
  field_simp
  ring

theorem aid_pigou {π E : ℝ → ℝ} {qs : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hπ : DifferentiableAt ℝ π qs)
    (hE : DifferentiableAt ℝ E qs) (hs : ∀ q, π q + E q ≤ π qs + E qs) :
    ∀ q, π q + deriv E qs * q ≤ π qs + deriv E qs * qs := by
  have h := MarketFailures.pigou_charge (H := fun y => -E y) hc hπ hE.neg
    (fun q => by simpa [sub_neg_eq_add] using hs q)
  intro q
  have h2 := h q
  have hd : deriv (fun y => -E y) qs = -deriv E qs := by
    have h3 : HasDerivAt (fun y => -E y) (-deriv E qs) qs := hE.hasDerivAt.neg
    exact h3.deriv
  rw [hd] at h2
  linarith

theorem race_pure_transfer (B : ℝ) : B - (B / (1 + 0) + (B - (1 + 0) * (B / (1 + 0)))) = 0 := by
  ring

variable {W : World} {C : Contract W}

theorem subsidy_race_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lRace lDisc : C.Law} {x B lam : ℝ} (hS : Contract.SharesGain C G lRace lDisc)
    (hR : Contract.Surplus C G k0 lRace (x + B / (1 + lam))) (hDs : Contract.Surplus C G k0 lDisc (x + B))
    (hout : ∀ s b, b ∉ G → C.welfare lRace s b ≤ C.welfare lDisc s b) (hlam : 0 < lam) (hB : 0 < B) :
    ¬ C.Justified lRace :=
  hS.not_justified_of_surplus hR hDs hout (by
    have : B / (1 + lam) < B := div_lt_self hB (by linarith)
    linarith)

theorem subsidy_race_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lRace lDisc : C.Law}
    {x B lam : ℝ} (hT : Contract.Transfers C G) (hD : lDisc ∈ C.feasible)
    (hR : Contract.Surplus C G k0 lRace (x + B / (1 + lam))) (hDs : Contract.Surplus C G k0 lDisc (x + B))
    (hout : ∀ s b, b ∉ G → C.welfare lRace s b ≤ C.welfare lDisc s b) (hlam : 0 < lam) (hB : 0 < B) :
    ¬ C.Justified lRace := by
  have : B / (1 + lam) < B := div_lt_self hB (by linarith)
  exact subsidy_race_not_justified_of_sharesGain
    (hT.sharesGain hD (Contract.Surplus.toWaste hR hDs hout (by linarith)).le) hR hDs hout hlam hB

end StateAid

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

noncomputable def wMerge (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![0, 0, 5] b else ![1, 0, 3] b

noncomputable abbrev mergeC : Contract world := econS Bool Set.univ wMerge

theorem merge_regressive : Regressive mergeC true false 1 := by
  intro s b
  fin_cases b <;> norm_num [Sorted, wMerge]

theorem standard_needs_transfers :
    (∑ b : B3, wMerge false 0 b < ∑ b : B3, wMerge true 0 b) ∧ mergeC.Justified false ∧ mergeC.Justified true ∧
      BadMinority mergeC := by
  refine ⟨by norm_num [Fin.sum_univ_three, wMerge], ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact merger_not_superior_of_regressive merge_regressive ⟨0, 0, by norm_num [wMerge]⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wMerge]
    · exact superior_irrefl _

noncomputable def lBlock : Fin 3 → B3 → ℝ := fun _ => ![1, 3, 0]

noncomputable def lMerge : Fin 3 → B3 → ℝ := fun _ => ![0, 5, 0]

theorem standard_consistent : ¬ (allocC fun _ => 5).Justified lBlock ∧ BadMinority (allocC fun _ => 5) := by
  refine ⟨?_, econS_badMinority⟩
  have : Nonempty (allocC fun _ => 5).State := ⟨(0 : Fin 3)⟩
  refine blocking_not_justified (G := {0, 1}) (k0 := fun _ => 0) (lMerge := lMerge) (x := 4) (y := 5)
    (allocC_transfers _) (fun s => ⟨by norm_num [lMerge], by norm_num [lMerge]⟩) (fun s => ?_) (fun s => ?_)
    (fun s b hb => ?_) (by norm_num)
  · norm_num [Contract.total, lBlock]
  · norm_num [Contract.total, lMerge]
  · fin_cases b <;> simp_all [lBlock, lMerge]

noncomputable def lFree : Fin 3 → B3 → ℝ := fun _ => ![-2, 0, 0]

noncomputable def lRule : Fin 3 → B3 → ℝ := fun _ => ![-1, 0, 0]

noncomputable def lBan : Fin 3 → B3 → ℝ := fun _ => ![0, -1, 0]

noncomputable def lScoped : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

theorem scoped_consistent :
    ¬ (allocC fun _ => 0).Justified lFree ∧ ¬ (allocC fun _ => 0).Justified lBan ∧
      BadMinority (allocC fun _ => 0) := by
  have : Nonempty (allocC fun _ => 0).State := ⟨(0 : Fin 3)⟩
  refine ⟨?_, ?_, econS_badMinority⟩
  · refine MarketFailures.rule_required (G := {0, 1}) (k0 := fun _ => 0) (lRule := lRule) (x := 0) (D := 2) (e := 1)
      (allocC_transfers _) (fun s => ⟨by norm_num [lRule], by norm_num [lRule]⟩) (fun s => ?_) (fun s => ?_)
      (fun s b hb => ?_) (by norm_num)
    · norm_num [Contract.total, lFree]
    · norm_num [Contract.total, lRule]
    · fin_cases b <;> simp_all [lFree, lRule]
  · refine MarketFailures.ban_not_justified_of_harmless (G := {0, 1}) (k0 := fun _ => 0) (lScoped := lScoped) (x := 0) (e := 1)
      (allocC_transfers _) (fun s => ⟨by norm_num [lScoped], by norm_num [lScoped]⟩) (fun s => ?_) (fun s => ?_)
      (fun s b hb => ?_) (by norm_num)
    · norm_num [Contract.total, lBan]
    · norm_num [Contract.total, lScoped]
    · fin_cases b <;> simp_all [lBan, lScoped]

noncomputable def expo {L : Type} (F : Set L) (w : L → Fin 3 → B3 → ℝ) :
    Concentration.Exposure (econS L F w) where
  exposed s _ := s = 0
  p := 1 / 3
  uniform _ := by
    rw [Finset.sum_filter]
    norm_num [Fin.sum_univ_three]
    have h3 : Fintype.card (econS L F w).State = 3 := Fintype.card_fin 3
    rw [h3]
    norm_num
  inhabited := ⟨0⟩

noncomputable def wCap (l : Bool) (s : Fin 3) (_ : B3) : ℝ := if l then (if s = 0 then -3 else 1) else 0

theorem backstop_consistent :
    ¬ (econS Bool Set.univ wCap).Justified true ∧ BadMinority (econS Bool Set.univ wCap) := by
  refine ⟨cap_backstop (expo Set.univ wCap) (lBlock := false) (G := 0) (e := 1) (D := 4) (Ds := 0) ?_ ?_
    (Set.mem_univ _)
    (by norm_num) le_rfl (by norm_num) ?_, econS_badMinority⟩
  · intro s b
    fin_cases s
    · norm_num [wCap, expo]
    · norm_num [wCap, expo]
    · norm_num [wCap, expo]
      decide
  · intro s b
    fin_cases s <;> norm_num [wCap, expo]
  · norm_num [expo]

noncomputable def wCap2 (l : Bool) (s : Fin 3) (_ : B3) : ℝ := if l then (if s = 0 then 0 else 1) else 0

theorem backstop_needed :
    ¬ (econS Bool Set.univ wCap2).Justified false ∧ BadMinority (econS Bool Set.univ wCap2) := by
  refine ⟨Contract.not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨1, 0, ?_⟩,
    econS_badMinority⟩
  · fin_cases s <;> norm_num [wCap2]
  · norm_num [wCap2]

end Models

@[deprecated (since := "2026-12-11")] alias rule_required := MarketFailures.rule_required
@[deprecated (since := "2026-12-11")] alias ban_not_justified_of_harmless := MarketFailures.ban_not_justified_of_harmless

end Lex.Antitrust
