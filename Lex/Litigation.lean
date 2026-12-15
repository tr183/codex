import Lex.Contracts
import Lex.Worlds
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter

namespace Lex.Litigation

open Contract (superior_of_paretoBetter not_justified_of_superior not_justified_of_better prefers_of_expect
  superior_of_expect expect_le_of_floor mass sum_ite_prop act_ne_of_lt exists_bad Transfers Redistributable
  not_justified_of_redistribution not_justified_of_surplus total superior_of_pair PairNoBetter value_eq_states
  subset_upto not_superior_of_lt not_superior_of_floorOn two_point Waste Selects prefers_of_sure superior_of_sure
  Abuse WrongedOnly welfare_eq_of_windfall)

open Selection

variable {W : World} {C : Contract W}

section Suing

variable {ι : Type*}

def privateGain (J cp : ℝ) : ℝ := J - cp

def socialValue (Δ cp cd cs : ℝ) : ℝ := Δ - cp - cd - cs

theorem private_sub_social (J Δ cp cd cs : ℝ) :
    privateGain J cp - socialValue Δ cp cd cs = J + cd + cs - Δ := by
  unfold privateGain socialValue; ring

theorem excess_suit {J Δ cp cd cs : ℝ} (hJ : cp < J) (hΔ : Δ < cp + cd + cs) :
    0 < privateGain J cp ∧ socialValue Δ cp cd cs < 0 := by
  unfold privateGain socialValue; constructor <;> linarith

theorem deficient_suit {J Δ cp cd cs : ℝ} (hJ : J ≤ cp) (hΔ : cp + cd + cs < Δ) :
    privateGain J cp ≤ 0 ∧ 0 < socialValue Δ cp cd cs := by
  unfold privateGain socialValue; constructor <;> linarith

theorem neither_dominates :
    (0 < privateGain 2 1 ∧ socialValue 0 1 1 1 < 0) ∧ (privateGain 0 1 ≤ 0 ∧ 0 < socialValue 5 1 1 1) := by
  unfold privateGain socialValue; norm_num

theorem fee_aligns (J Δ cp cd cs : ℝ) :
    0 < privateGain J cp - (J + cd + cs - Δ) ↔ 0 < socialValue Δ cp cd cs := by
  unfold privateGain socialValue; constructor <;> intro h <;> linarith

noncomputable def suesWith (J cp : ι → ℝ) (τ : ℝ) (i : ι) : Bool := decide (0 < J i - cp i - τ)

theorem suesWith_eq_best {ι : Type*} (J Δ cp cd cs : ι → ℝ) {τ : ℝ}
    (hτ : ∀ i, J i + cd i + cs i - Δ i = τ) (i : ι) :
    suesWith J cp τ i = best (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) i := by
  unfold suesWith best
  rw [← hτ i]
  exact decide_eq_decide.2 (fee_aligns (J i) (Δ i) (cp i) (cd i) (cs i))

theorem free_court_test {ι : Type*} (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (J Δ cp cd cs : ι → ℝ) :
    gain I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp 0) ≤
      gain I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i))
        (best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) :=
  gain_le_best I hw _ _

theorem selfish_sues {l : C.Law} {s : C.State} {p : W.Being} (hp : W.actor p) (hs : C.selfish s p)
    {sue stay : C.Action} {a J cp : ℝ} (hsue : C.payoffIf l s p sue = a + J - cp) (hstay : C.payoffIf l s p stay = a)
    (hJ : cp < J) : C.act l s p ≠ stay :=
  act_ne_of_lt (a := stay) (a' := sue) hp hs (by rw [hsue, hstay]; linarith)

theorem selfish_stays {l : C.Law} {s : C.State} {p : W.Being} (hp : W.actor p) (hs : C.selfish s p)
    {sue stay : C.Action} {a J cp : ℝ} (hsue : C.payoffIf l s p sue = a + J - cp) (hstay : C.payoffIf l s p stay = a)
    (hJ : J < cp) : C.act l s p ≠ sue :=
  act_ne_of_lt (a := sue) (a' := stay) hp hs (by rw [hsue, hstay]; linarith)

theorem suit_fee_not_justified_of_sharesGain {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ}
    {κ : C.State → ℝ} {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Contract.Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (suesWith J cp τ))
    (h' : Contract.Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (Selection.best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀)
    (hm : Selection.Mismatch (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp τ) i₀)
    (hS : Contract.SharesGain C G l l') : ¬ C.Justified l :=
  h.not_justified_of_sharesGain h' hw hout hi hw₀ hm hS

theorem suit_fee_not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ} {κ : C.State → ℝ}
    {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (suesWith J cp τ))
    (h' : Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀) (hm : Mismatch (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp τ) i₀)
    (hT : Transfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  suit_fee_not_justified_of_sharesGain h h' hw hout hi hw₀ hm (hT.sharesGain hf (h.waste h' hw hout hi hw₀ hm).le)

end Suing

section Settlement

theorem settle_range (q x cp cd : ℝ) (hc : 0 ≤ cp + cd) : ∃ S, q * x - cp ≤ S ∧ S ≤ q * x + cd :=
  ⟨q * x - cp, le_rfl, by linarith⟩

theorem joint_saving (q x cp cd S : ℝ) : (S - (q * x - cp)) + ((q * x + cd) - S) = cp + cd := by ring

theorem trial_iff_optimism (qp qd x cp cd : ℝ) :
    (¬ ∃ S, qp * x - cp ≤ S ∧ S ≤ qd * x + cd) ↔ cp + cd < (qp - qd) * x := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨qp * x - cp, le_rfl, by linarith⟩
  · rintro h ⟨S, h1, h2⟩
    linarith

def demandLow (qL x cd : ℝ) : ℝ := qL * x + cd

def demandHigh (π qL qH x cp cd : ℝ) : ℝ := (1 - π) * (qH * x + cd) + π * (qL * x - cp)

theorem screen_iff (π qL qH x cp cd : ℝ) :
    demandLow qL x cd < demandHigh π qL qH x cp cd ↔ π * (cp + cd) < (1 - π) * (qH - qL) * x := by
  have e : demandHigh π qL qH x cp cd - demandLow qL x cd = (1 - π) * (qH - qL) * x - π * (cp + cd) := by
    unfold demandHigh demandLow; ring
  constructor <;> intro h <;> linarith

theorem screen_mono {π qL qH x X cp cd : ℝ} (hπ : π ≤ 1) (hq : qL ≤ qH) (hX : x ≤ X)
    (h : π * (cp + cd) < (1 - π) * (qH - qL) * x) : π * (cp + cd) < (1 - π) * (qH - qL) * X := by
  have : (1 - π) * (qH - qL) * x ≤ (1 - π) * (qH - qL) * X :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) (by linarith))
  linarith

theorem priestKlein {y y₀ ε ep ed x cp cd : ℝ} (hp : |ep - y| ≤ ε) (hd : |ed - y| ≤ ε) (hx : 0 ≤ x)
    (hc : 0 < cp + cd)
    (htrial : cp + cd < ((if y₀ < ep then 1 else 0) - (if y₀ < ed then 1 else 0)) * x) : |y - y₀| ≤ ε := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  by_cases h1 : y₀ < ep
  · by_cases h2 : y₀ < ed
    · simp only [h1, h2, ↓reduceIte, sub_self, zero_mul] at htrial
      linarith
    · simp only [h1, h2, ↓reduceIte, sub_zero, one_mul] at htrial
      push Not at h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · by_cases h2 : y₀ < ed
    · simp only [h1, h2, ↓reduceIte, zero_sub, neg_mul, one_mul] at htrial
      linarith
    · simp only [h1, h2, ↓reduceIte, sub_self, zero_mul] at htrial
      linarith

section Veil

open Classical

variable {p d : W.Being} {win : C.State → Prop} {ap ad x cp cd S : ℝ} {lT lS : C.Law}

structure Trial (C : Contract W) (p d : W.Being) (win : C.State → Prop) (ap ad x cp cd : ℝ) (lT : C.Law) :
    Prop where
  plaintiff : ∀ s, C.welfare lT s p = ap + (if win s then x else 0) - cp
  defendant : ∀ s, C.welfare lT s d = ad - (if win s then x else 0) - cd

structure Settled (C : Contract W) (p d : W.Being) (ap ad S : ℝ) (lS : C.Law) : Prop where
  plaintiff : ∀ s, C.welfare lS s p = ap + S
  defendant : ∀ s, C.welfare lS s d = ad - S

noncomputable def pWin (C : Contract W) (win : C.State → Prop) : ℝ := ∑ s ∈ C.states with win s, C.prob s

theorem Trial.mean_plaintiff (h : Trial C p d win ap ad x cp cd lT) :
    ∑ s ∈ C.states, C.prob s * C.welfare lT s p = mass C * (ap - cp) + pWin C win * x := by
  have e : ∀ s, C.prob s * C.welfare lT s p = C.prob s * (ap - cp) + C.prob s * (if win s then x else 0) :=
    fun s => by rw [h.plaintiff s]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ite_prop]
  unfold mass pWin
  ring

theorem Trial.mean_defendant (h : Trial C p d win ap ad x cp cd lT) :
    ∑ s ∈ C.states, C.prob s * C.welfare lT s d = mass C * (ad - cd) - pWin C win * x := by
  have e : ∀ s, C.prob s * C.welfare lT s d = C.prob s * (ad - cd) - C.prob s * (if win s then x else 0) :=
    fun s => by rw [h.defendant s]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ite_prop]
  unfold mass pWin
  ring

theorem settlement_prefers (hT : Trial C p d win ap ad x cp cd lT) (hS : Settled C p d ap ad S lS) (hpd : p ≠ d)
    (hlo : pWin C win * x - mass C * cp ≤ mass C * S) (hhi : mass C * S ≤ pWin C win * x + mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) : C.Prefers lS lT := by
  refine prefers_of_sure (G := {p, d}) (x := fun b => if b = p then ap + S else ad - S)
    (fun b hb s => ?_) (fun b hb => ?_) (fun s b hb => ?_)
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · simp [hS.plaintiff s]
    · rw [Finset.mem_singleton.1 hb]; simp [Ne.symm hpd, hS.defendant s]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · simp only [↓reduceIte]; rw [hT.mean_plaintiff]; linarith
    · rw [Finset.mem_singleton.1 hb]; simp only [Ne.symm hpd, ↓reduceIte]; rw [hT.mean_defendant]; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hout s b hb.1 hb.2

theorem settlement_superior (hT : Trial C p d win ap ad x cp cd lT) (hS : Settled C p d ap ad S lS) (hpd : p ≠ d)
    (hlo : pWin C win * x - mass C * cp ≤ mass C * S) (hhi : mass C * S ≤ pWin C win * x + mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) (hc : 0 < mass C * (cp + cd)) :
    C.Superior lS lT := by
  have hsure : ∀ b ∈ ({p, d} : Finset W.Being), ∀ s,
      (fun b => if b = p then ap + S else ad - S) b ≤ C.welfare lS s b := by
    intro b hb s
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp [hS.plaintiff s]
    · rw [Finset.mem_singleton.1 hb]; simp [Ne.symm hpd, hS.defendant s]
  have hmean : ∀ b ∈ ({p, d} : Finset W.Being), ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤
      mass C * (fun b => if b = p then ap + S else ad - S) b := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp only [↓reduceIte]; rw [hT.mean_plaintiff]; linarith
    · rw [Finset.mem_singleton.1 hb]; simp only [Ne.symm hpd, ↓reduceIte]; rw [hT.mean_defendant]; linarith
  have hout' : ∀ s b, b ∉ ({p, d} : Finset W.Being) → C.welfare lT s b ≤ C.welfare lS s b := by
    intro s b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hout s b hb.1 hb.2
  by_cases hstrict : pWin C win * x - mass C * cp < mass C * S
  · refine superior_of_sure hsure hmean hout' (b₀ := p) (by simp) ?_
    simp only [↓reduceIte]; rw [hT.mean_plaintiff]; linarith
  · refine superior_of_sure hsure hmean hout' (b₀ := d) (by simp) ?_
    simp only [Ne.symm hpd, ↓reduceIte]; rw [hT.mean_defendant]
    have : mass C * cp + mass C * cd = mass C * (cp + cd) := by ring
    linarith

theorem trial_not_justified (hT : Trial C p d win ap ad x cp cd lT) (hS : Settled C p d ap ad S lS) (hpd : p ≠ d)
    (hlo : pWin C win * x - mass C * cp ≤ mass C * S) (hhi : mass C * S ≤ pWin C win * x + mass C * cd)
    (hout : ∀ s b, b ≠ p → b ≠ d → C.welfare lT s b ≤ C.welfare lS s b) (hc : 0 < mass C * (cp + cd))
    (hf : lS ∈ C.feasible) : ¬ C.Justified lT :=
  fun hj => hj.2 lS hf (settlement_superior hT hS hpd hlo hhi hout hc)

end Veil

variable {x t : W.Being} {k : ℝ} {dmg : C.State → ℝ} {lB lP : C.Law}

structure Release (C : Contract W) (x t : W.Being) (k : ℝ) (dmg : C.State → ℝ) (lB lP : C.Law) : Prop where
  injurer : ∀ s, C.welfare lB s x = C.welfare lP s x + k
  third : ∀ s, C.welfare lB s t = C.welfare lP s t - k - dmg s
  dmg_nonneg : ∀ s, 0 ≤ dmg s
  weaker : ∀ s, C.welfare lP s t - k ≤ C.welfare lP s x
  rest : ∀ s b, b ≠ x → b ≠ t → C.welfare lB s b ≤ C.welfare lP s b

theorem Release.superior (h : Release C x t k dmg lB lP) (hxt : x ≠ t) (hch : C.chance x = C.chance t)
    (hk : 0 ≤ k) (hd : ∃ s, 0 < dmg s) : C.Superior lP lB := by
  refine superior_of_pair hxt hch (fun s => Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩) h.rest ?_
  · rw [h.third s]; linarith [h.weaker s, h.dmg_nonneg s]
  · rw [h.third s]; linarith [h.dmg_nonneg s]
  · rw [h.third s, h.injurer s]; linarith [h.dmg_nonneg s]
  · obtain ⟨s, hs⟩ := hd
    exact ⟨s, by rw [h.third s, h.injurer s]; linarith⟩

theorem Release.not_justified (h : Release C x t k dmg lB lP) (hxt : x ≠ t) (hch : C.chance x = C.chance t)
    (hk : 0 ≤ k) (hd : ∃ s, 0 < dmg s) (hf : lP ∈ C.feasible) : ¬ C.Justified lB :=
  fun hj => hj.2 lP hf (h.superior hxt hch hk hd)

end Settlement

section Costs

def americanValue (q x cp : ℝ) : ℝ := q * x - cp

def englishValue (q x cp cd : ℝ) : ℝ := q * x - (1 - q) * (cp + cd)

theorem english_sub_american (q x cp cd : ℝ) :
    englishValue q x cp cd - americanValue q x cp = q * cp - (1 - q) * cd := by
  unfold englishValue americanValue; ring

theorem english_favours_strong {q x c : ℝ} (hc : 0 < c) :
    americanValue q x c < englishValue q x c c ↔ 1 / 2 < q := by
  have e : englishValue q x c c - americanValue q x c = (2 * q - 1) * c := by
    unfold englishValue americanValue; ring
  constructor
  · intro h
    by_contra hq
    push Not at hq
    have : (2 * q - 1) * c ≤ 0 := by nlinarith
    linarith
  · intro hq
    have : 0 < (2 * q - 1) * c := mul_pos (by linarith) hc
    linarith

theorem sues_iff (q x cp cd : ℝ) :
    (0 < americanValue q x cp ↔ cp < q * x) ∧ (0 < englishValue q x cp cd ↔ (1 - q) * (cp + cd) < q * x) := by
  unfold americanValue englishValue
  constructor <;> constructor <;> intro h <;> linarith

theorem english_riskier {φ : ℝ → ℝ} (hφ : Chooser φ) {q x cp cd : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : 0 ≤ x)
    (hcp : 0 ≤ cp) (hcd : 0 ≤ cd) (hw : q * cp ≤ (1 - q) * cd) :
    q * φ x + (1 - q) * φ (-(cp + cd)) ≤ q * φ (x - cp) + (1 - q) * φ (-cp) := by
  have := Chooser.gain_loss_weighted hφ (α := q) (β := 1 - q) (x₁ := x - cp) (y₁ := x) (x₂ := -cp)
    (y₂ := -(cp + cd)) hq0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

theorem strong_split {q x c : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hx : 0 ≤ x) (hc : 0 < c) :
    q * (x - c) + (1 - q) * (-c) < q * x + (1 - q) * (-(c + c)) ∧
      q * min x (-c) + (1 - q) * min (-(c + c)) (-c) < q * min (x - c) (-c) + (1 - q) * min (-c) (-c) := by
  constructor
  · nlinarith
  · rw [min_eq_right (by linarith : -c ≤ x), min_eq_left (by linarith : -(c + c) ≤ -c),
      min_eq_right (by linarith : -c ≤ x - c), min_self]
    nlinarith

theorem english_settles_iff (qp qd x cp cd : ℝ) :
    (∃ S, qp * x - (1 - qp) * (cp + cd) ≤ S ∧ S ≤ qd * (x + (cp + cd))) ↔
      (qp - qd) * (x + (cp + cd)) ≤ cp + cd := by
  constructor
  · rintro ⟨S, h1, h2⟩; nlinarith
  · intro h; exact ⟨qp * x - (1 - qp) * (cp + cd), le_rfl, by nlinarith⟩

theorem english_more_trials {qp qd x cp cd : ℝ} (hopt : qd ≤ qp) (hc : 0 ≤ cp + cd)
    (h : (qp - qd) * (x + (cp + cd)) ≤ cp + cd) : (qp - qd) * x ≤ cp + cd := by
  nlinarith [mul_nonneg (sub_nonneg.2 hopt) hc]

theorem english_more_trials_strict :
    (1 - 0 : ℝ) * 1 ≤ 3 / 2 ∧ ¬ ((1 - 0 : ℝ) * (1 + 3 / 2) ≤ 3 / 2) := by norm_num

def perceivedSaving (qp qd x cp cd α f : ℝ) : ℝ :=
  (qd * x + cd + α * (qd * cp - (1 - qd) * cd) + qd * f) -
    (qp * x - cp + α * (qp * cp - (1 - qp) * cd) - (1 - qp) * f)

theorem perceivedSaving_eq (qp qd x cp cd α f : ℝ) :
    perceivedSaving qp qd x cp cd α f = cp + cd - (qp - qd) * (x + α * (cp + cd)) + (1 - (qp - qd)) * f := by
  unfold perceivedSaving; ring

theorem perceivedSaving_common (q x cp cd α f : ℝ) :
    perceivedSaving q q x cp cd α f = cp + cd + f := by
  rw [perceivedSaving_eq]; ring

theorem shifting_narrows {qp qd x cp cd f α α' : ℝ} (hopt : qd ≤ qp) (hc : 0 ≤ cp + cd) (hα : α ≤ α') :
    perceivedSaving qp qd x cp cd α' f ≤ perceivedSaving qp qd x cp cd α f := by
  rw [perceivedSaving_eq, perceivedSaving_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hopt) (mul_nonneg (sub_nonneg.2 hα) hc)]

theorem court_fee_widens {qp qd x cp cd α f f' : ℝ} (hdiv : qp - qd ≤ 1) (hf : f ≤ f') :
    perceivedSaving qp qd x cp cd α f ≤ perceivedSaving qp qd x cp cd α f' := by
  rw [perceivedSaving_eq, perceivedSaving_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hdiv) (sub_nonneg.2 hf)]

theorem capped_floor (cp cd K : ℝ) : -cp - K ≤ -cp - min cd K := by
  have := min_le_right cd K; linarith

theorem cap_not_beaten {G : Finset W.Being} {lK lE : C.Law} {t : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lE s b = C.welfare lK s b) (hfloor : ∀ s b, b ∈ G → t ≤ C.welfare lK s b)
    (hbelow : ∃ s, ∃ b ∈ G, C.welfare lE s b < t) : ¬ C.Superior lE lK :=
  not_superior_of_floorOn hout hfloor hbelow

end Costs

section Disclosure

theorem unravel {τ : Type*} (S : Finset τ) (π v : τ → ℝ) (hπ : ∀ t ∈ S, 0 < π t) (b : ℝ)
    (hbayes : ∑ t ∈ S, π t * v t = b * ∑ t ∈ S, π t) (hsilent : ∀ t ∈ S, v t ≤ b) : ∀ t ∈ S, v t = b := by
  have hsum : ∑ t ∈ S, π t * (b - v t) = 0 := by
    have e : ∑ t ∈ S, π t * (b - v t) = (∑ t ∈ S, π t) * b - ∑ t ∈ S, π t * v t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e, hbayes]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    mul_nonneg (hπ t ht).le (sub_nonneg.2 (hsilent t ht))).1 hsum
  intro t ht
  rcases mul_eq_zero.1 (hz t ht) with h | h
  · exact absurd h (hπ t ht).ne'
  · linarith

theorem below_belief {τ : Type*} (S : Finset τ) (π v : τ → ℝ) (hπ : ∀ t ∈ S, 0 ≤ π t) {r m b v₀ : ℝ}
    (hr : 0 < r) (hbayes : (r + ∑ t ∈ S, π t) * b = r * m + ∑ t ∈ S, π t * v t) (hlow : ∀ t ∈ S, v₀ ≤ v t)
    (hm : v₀ < m) : v₀ < b := by
  have h1 : ∑ t ∈ S, π t * v₀ ≤ ∑ t ∈ S, π t * v t :=
    Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hlow t ht) (hπ t ht)
  have hP : 0 ≤ ∑ t ∈ S, π t := Finset.sum_nonneg hπ
  have h2 : (r + ∑ t ∈ S, π t) * v₀ < (r + ∑ t ∈ S, π t) * b := by
    rw [hbayes, add_mul, Finset.sum_mul]
    have := mul_lt_mul_of_pos_left hm hr
    linarith
  exact lt_of_mul_lt_mul_left h2 (by linarith)

theorem selfish_discloses {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {disclose silent : C.Action} {v b : ℝ} (hd : C.payoffIf l s x disclose = v) (hsil : C.payoffIf l s x silent = b)
    (hvb : b < v) : C.act l s x ≠ silent :=
  act_ne_of_lt (a := silent) (a' := disclose) hx hs (by rw [hd, hsil]; exact hvb)

section Veil

open Classical

variable {x y : W.Being} {k L : ℝ} {hide : C.State → Prop} {lN lD : C.Law}

structure Concealment (C : Contract W) (x y : W.Being) (k L : ℝ) (hide : C.State → Prop) (lN lD : C.Law) :
    Prop where
  holder : ∀ s, C.welfare lD s x = C.welfare lN s x - (if hide s then k else 0)
  opponent : ∀ s, C.welfare lN s y = C.welfare lD s y - (if hide s then L else 0)
  weaker : ∀ s, hide s → C.welfare lD s y - L ≤ C.welfare lD s x
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lD s b

theorem Concealment.superior (h : Concealment C x y k L hide lN lD) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hk : 0 ≤ k) (hkL : k < L) (he : ∃ s, hide s) : C.Superior lD lN := by
  refine superior_of_pair hxy hch (fun s => ?_) h.rest ?_
  · have hx := h.holder s
    have hy := h.opponent s
    by_cases hs : hide s
    · simp only [hs, ↓reduceIte] at hx hy
      have hw := h.weaker s hs
      exact Or.inr ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩
    · simp only [hs, ↓reduceIte, sub_zero] at hx hy
      exact Or.inl ⟨by linarith, by linarith⟩
  · obtain ⟨s, hs⟩ := he
    have hx := h.holder s
    have hy := h.opponent s
    simp only [hs, ↓reduceIte] at hx hy
    exact ⟨s, by linarith⟩

theorem Concealment.not_justified (h : Concealment C x y k L hide lN lD) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hk : 0 ≤ k) (hkL : k < L) (he : ∃ s, hide s) (hf : lD ∈ C.feasible) :
    ¬ C.Justified lN :=
  fun hj => hj.2 lD hf (h.superior hxy hch hk hkL he)

end Veil

noncomputable def shifted (co τ : ℝ) : ℝ := max (co - τ) 0

theorem abusive_request {cr m : ℝ} (h : cr < m) : 0 < 0 - cr + m := by linarith

theorem threshold_keeps {v cr co τ : ℝ} (hτ : 0 ≤ τ) (hco : 0 ≤ co) (hv : cr + co < v) :
    cr + shifted co τ < v := by
  unfold shifted
  have : max (co - τ) 0 ≤ co := max_le (by linarith) hco
  linarith

theorem threshold_bounds (co τ : ℝ) : co - shifted co τ ≤ τ := by
  unfold shifted
  have := le_max_left (co - τ) 0
  linarith

theorem worthless_needs {cr co τ m : ℝ} (hm : m ≤ co) (h : cr + shifted co τ < m) : cr < τ := by
  unfold shifted at h
  have := le_max_left (co - τ) 0
  linarith

theorem requester_pays_all {cr co m : ℝ} (hcr : 0 ≤ cr) (hm : m ≤ co) : ¬ cr + shifted co 0 < m := fun h => by
  have := worthless_needs hm h
  linarith

theorem premiseM_needed : (0 : ℝ) + shifted 1 0 < 2 := by
  unfold shifted; norm_num

theorem discovery_not_justified {x y : W.Being} {cr co : ℝ} {lN lP : C.Law} (h : Abuse C x y cr co lN lP)
    (hx : W.actor x) (hcr : 0 ≤ cr) (hco : 0 < co) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hx hcr hco hf

end Disclosure

section Collective

theorem negative_value_liability (n : ℕ) {q h c : ℝ} (hneg : q * h ≤ c) :
    (n : ℝ) * (if c < q * h then q * h else 0) = 0 := by
  simp [not_lt.2 hneg]

theorem aggregate_brought {n : ℕ} {q h F k : ℝ} (hk : k < q * h) (hn : F / (q * h - k) < n) :
    F + k * n < q * h * n := by
  have hpos : 0 < q * h - k := by linarith
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

theorem opt_in_fails {φ q h cj : ℝ} (hlt : (1 - φ) * q * h < cj) : (1 - φ) * q * h - cj < 0 := by linarith

theorem agency_gap {φ R K S : ℝ} (hφ : 0 < φ) (hlo : R - K / φ < S) : φ * R - K < φ * S := by
  have : φ * (R - K / φ) < φ * S := mul_lt_mul_of_pos_left hlo hφ
  rw [mul_sub, mul_div_cancel₀ K hφ.ne'] at this
  exact this

theorem approval_bound {φ R S δ : ℝ} (hφ : φ ≤ 1) (hS : R - δ ≤ S) : (1 - φ) * R - (1 - φ) * S ≤ (1 - φ) * δ := by
  nlinarith

theorem share_fee_monotone {φ S S' : ℝ} (hφ : 0 < φ) (h : S < S') : φ * S < φ * S' :=
  mul_lt_mul_of_pos_left h hφ

theorem collective_required_of_sharesGain {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ}
    {κ : C.State → ℝ} {lI lA : C.Law} [Nonempty C.State] (hI : Contract.Selects C G I w v κ lI fun _ => false)
    (hA : Contract.Selects C G I w v κ lA (Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hS : Contract.SharesGain C G lI lA) : ¬ C.Justified lI :=
  hI.not_justified_of_sharesGain hA hw hout hi hw₀ (Or.inr ⟨rfl, hv⟩) hS

theorem collective_required {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lI lA : C.Law} [Nonempty C.State] (hI : Selects C G I w v κ lI fun _ => false)
    (hA : Selects C G I w v κ lA (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hT : Transfers C G) (hf : lA ∈ C.feasible) : ¬ C.Justified lI :=
  collective_required_of_sharesGain hI hA hw hout hi hw₀ hv
    (hT.sharesGain hf (hI.waste hA hw hout hi hw₀ (Or.inr ⟨rfl, hv⟩)).le)

end Collective

section Fees

theorem contingency_finances {q x c : ℝ} (hc : 0 < c) (hqx : c < q * x) :
    0 < c / (q * x) ∧ c / (q * x) < 1 ∧ c / (q * x) * (q * x) = c ∧
      (1 - c / (q * x)) * (q * x) = q * x - c := by
  have hpos : 0 < q * x := by linarith
  refine ⟨div_pos hc hpos, (div_lt_one hpos).2 hqx, div_mul_cancel₀ c hpos.ne', ?_⟩
  rw [sub_mul, one_mul, div_mul_cancel₀ c hpos.ne']

theorem contingency_screens {φ q x c : ℝ} (hφx : 0 < φ * x) (h : c ≤ φ * (q * x)) : c / (φ * x) ≤ q := by
  rw [div_le_iff₀ hφx]; linarith

theorem contingency_insures {φ : ℝ → ℝ} (hφ : Chooser φ) {q x c f : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hc : 0 ≤ c)
    (hqx : c ≤ q * x) (hf : f * (q * x) = c) :
    q * φ (x - c) + (1 - q) * φ (-c) ≤ q * φ ((1 - f) * x) + (1 - q) * φ 0 := by
  have hx : 0 ≤ x := by
    by_contra hx; push Not at hx; nlinarith
  have hfx : f * x * q = c := by rw [← hf]; ring
  have hfx0 : 0 ≤ f * x := by
    by_contra h0; push Not at h0; nlinarith
  have hcfx : c ≤ f * x := by nlinarith
  have hfx1 : f * x ≤ x := by nlinarith
  have h := two_point (S := (Finset.univ : Finset Bool)) (π := fun b => if b then q else 1 - q)
    (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith) hφ
    (X := fun b => if b then (1 - f) * x else 0) (Y := fun b => if b then x - c else -c) (a := x - c)
    (c := -c) (by linarith)
    (fun b _ => by cases b <;> simp)
    (fun b _ => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith)
    (by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; nlinarith)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm] using h

theorem contingency_agency_bound {φ R K S : ℝ} (hφ : 0 < φ) (hφ1 : φ ≤ 1) (h : φ * R - K < φ * S) :
    (1 - φ) * (R - S) ≤ (1 - φ) * (K / φ) := by
  have h1 : R - S < K / φ := by
    rw [lt_div_iff₀ hφ]; nlinarith
  exact mul_le_mul_of_nonneg_left h1.le (by linarith)

theorem selfish_funder_drops {l : C.Law} {s : C.State} {f : W.Being} (hf : W.actor f) (hs : C.selfish s f)
    {pursue drop : C.Action} {a B : ℝ} (hp : C.payoffIf l s f pursue = a) (hd : C.payoffIf l s f drop = B)
    (hB : a < B) : C.act l s f ≠ pursue :=
  act_ne_of_lt (a := pursue) (a' := drop) hf hs (by rw [hp, hd]; exact hB)

theorem ban_not_justified_of_sharesGain {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ}
    {κ : C.State → ℝ} {lB lC : C.Law} [Nonempty C.State] (hB : Contract.Selects C G I w v κ lB fun _ => false)
    (hC : Contract.Selects C G I w v κ lC (Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hS : Contract.SharesGain C G lB lC) : ¬ C.Justified lB :=
  collective_required_of_sharesGain hB hC hw hout hi hw₀ hv hS

theorem ban_not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lB lC : C.Law} [Nonempty C.State] (hB : Selects C G I w v κ lB fun _ => false)
    (hC : Selects C G I w v κ lC (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hT : Transfers C G) (hf : lC ∈ C.feasible) : ¬ C.Justified lB :=
  ban_not_justified_of_sharesGain hB hC hw hout hi hw₀ hv
    (hT.sharesGain hf (hB.waste hC hw hout hi hw₀ (Or.inr ⟨rfl, hv⟩)).le)

end Fees

section Nuisance

theorem extract_iff (cf T : ℝ) : (∃ S, S ≤ T ∧ cf < S) ↔ cf < T :=
  ⟨fun ⟨_, h1, h2⟩ => h2.trans_le h1, fun h => ⟨T, le_rfl, h⟩⟩

theorem nuisance_pays_iff (cf cr : ℝ) : (∃ S, S ≤ cr ∧ cf < S) ↔ cf < cr := extract_iff cf cr

theorem sanction_deters_iff (cf cr e : ℝ) : (∃ S, S ≤ cr ∧ cf + e < S) ↔ cf + e < cr := extract_iff (cf + e) cr

theorem early_dismissal {cf ce : ℝ} (h : ce ≤ cf) : ¬ ∃ S, S ≤ ce ∧ cf < S := fun hex =>
  absurd ((extract_iff cf ce).1 hex) (not_lt.2 h)

theorem reimbursed_iff (cf cr ρ : ℝ) : (∃ S, S ≤ (1 - ρ) * cr ∧ cf < S) ↔ cf < (1 - ρ) * cr :=
  extract_iff cf ((1 - ρ) * cr)

theorem good_no_nuisance {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    (hgood : ¬ C.bad s x) {file stay : C.Action} {a cf : ℝ}
    (hfile : C.payoffIf l s x file = a - cf + C.malice l s x) (hstay : C.payoffIf l s x stay = a) (hcf : 0 < cf) :
    C.act l s x ≠ file :=
  act_ne_of_lt (a := file) (a' := stay) hx hs (by rw [hfile, hstay, C.malice_good l s x hgood]; linarith)

theorem bad_nuisance {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {file stay : C.Action} {a cf : ℝ} (hfile : C.payoffIf l s x file = a - cf + C.malice l s x)
    (hstay : C.payoffIf l s x stay = a) (hm : cf < C.malice l s x) : C.act l s x ≠ stay :=
  act_ne_of_lt (a := stay) (a' := file) hx hs (by rw [hfile, hstay]; linarith)

theorem nuisance_not_justified {x y : W.Being} {cf S : ℝ} {lN lR : C.Law} (h : Abuse C x y cf S lN lR)
    (hx : W.actor x) (hcf : 0 ≤ cf) (hS : 0 < S) (hf : lR ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hx hcf hS hf

end Nuisance

section Summary

theorem objects_iff (D ko : ℝ) : (0 < D - ko ↔ ko < D) ∧ (0 ≤ ko → ¬ 0 < (0 : ℝ) - ko) := by
  constructor
  · constructor <;> intro h <;> linarith
  · intro h h'; linarith

theorem order_saves_iff (u K ko : ℝ) : u * ko + (1 - u) * K < K ↔ 0 < u * (K - ko) := by
  constructor <;> intro h <;> nlinarith

theorem summary_not_justified {lT lS : C.Law} {base J cT cS : C.State → W.Being → ℝ}
    (hT : ∀ s b, C.welfare lT s b = base s b + J s b - cT s b)
    (hS : ∀ s b, C.welfare lS s b = base s b + J s b - cS s b) (hle : ∀ s b, cS s b ≤ cT s b)
    (hlt : ∃ s b, cS s b < cT s b) (hf : lS ∈ C.feasible) : ¬ C.Justified lT := by
  refine not_justified_of_better hf (fun s b => ?_) ?_
  · rw [hT, hS]; linarith [hle s b]
  · obtain ⟨s, b, h⟩ := hlt
    exact ⟨s, b, by rw [hT, hS]; linarith⟩

end Summary

section Arbitration

theorem arbitration_agreed_iff (g h : ℝ) : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g := Contracts.informed_agree

theorem unread_clause_not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : Contracts.ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  hT.not_justified hxy hch hg hgh hx hf

theorem selfish_arbitrator_favours {l : C.Law} {s : C.State} {z : W.Being} (hz : W.actor z) (hs : C.selfish s z)
    {merits favour : C.Action} {fee R : ℝ} (hm : C.payoffIf l s z merits = fee)
    (hfav : C.payoffIf l s z favour = fee + R) (hR : 0 < R) : C.act l s z ≠ merits :=
  act_ne_of_lt (a := merits) (a' := favour) hz hs (by rw [hm, hfav]; linarith)

theorem selfish_arbitrator_merits {l : C.Law} {s : C.State} {z : W.Being} (hz : W.actor z) (hs : C.selfish s z)
    {merits favour : C.Action} {fee ε : ℝ} (hm : C.payoffIf l s z merits = fee + ε)
    (hfav : C.payoffIf l s z favour = fee) (hε : 0 < ε) : C.act l s z ≠ favour :=
  act_ne_of_lt (a := favour) (a' := merits) hz hs (by rw [hm, hfav]; linarith)

theorem repeatPlayer_not_justified {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err]
    {lR lL : C.Law} (h : WrongedOnly C y L err lR lL) (hL : 0 < L) (he : ∃ s, err s) (hf : lL ∈ C.feasible) :
    ¬ C.Justified lR :=
  h.not_justified hL he hf

theorem mediated_in_range {qp qd x cp cd S : ℝ} (hp : qp * x - cp ≤ S) (hd : S ≤ qd * x + cd) :
    0 ≤ S - (qp * x - cp) ∧ 0 ≤ (qd * x + cd) - S := ⟨by linarith, by linarith⟩

end Arbitration

section Limitation

noncomputable def lateValue (d δ L k : ℝ) (e : ℕ → ℝ) (t : ℕ) : ℝ := d * δ ^ t - L * e t - k

theorem lateValue_antitone {d δ L k : ℝ} {e : ℕ → ℝ} (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 0 ≤ L)
    (he : Monotone e) : Antitone (lateValue d δ L k e) := by
  intro a b hab
  unfold lateValue
  have h1 : δ ^ b ≤ δ ^ a := pow_le_pow_of_le_one hδ0 hδ1 hab
  have h2 : e a ≤ e b := he hab
  nlinarith [mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_left h2 hL]

theorem best_is_period {D : ℕ → ℝ} (hD : Antitone D) (N : ℕ) : ∃ T ≤ N, ∀ t < N, (0 < D t ↔ t < T) := by
  classical
  have hex : ∃ T, T = N ∨ D T ≤ 0 := ⟨N, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), fun t ht => ⟨fun hpos => ?_, fun hlt => ?_⟩⟩
  · by_contra hge
    push Not at hge
    rcases Nat.find_spec hex with h | h
    · omega
    · linarith [hD hge]
  · have := Nat.find_min hex hlt
    push Not at this
    exact this.2

theorem allowed_mono_harm {a δ L k h h' : ℝ} {e : ℕ → ℝ} {t : ℕ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hh : h ≤ h')
    (hpos : 0 < lateValue (a * h) δ L k e t) : 0 < lateValue (a * h') δ L k e t := by
  unfold lateValue at *
  have : a * h * δ ^ t ≤ a * h' * δ ^ t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ha) (pow_nonneg hδ t)
  linarith

theorem period_finite {d δ L k : ℝ} {e : ℕ → ℝ} (hδ1 : δ < 1) (hk : 0 < k) (hLe : ∀ t, 0 ≤ L * e t) :
    ∃ t, lateValue d δ L k e t < 0 := by
  obtain ⟨n, hn⟩ := General.exists_mul_pow_lt_once (a := d) hδ1 hk
  exact ⟨n, by unfold lateValue; linarith [hLe n]⟩

theorem no_limit {d L k : ℝ} {e : ℕ → ℝ} (hL : 0 ≤ L) (he : ∀ t, e t ≤ 1) (hd : L + k < d) (t : ℕ) :
    0 < lateValue d 1 L k e t := by
  unfold lateValue
  have := mul_le_mul_of_nonneg_left (he t) hL
  simp only [one_pow, mul_one]
  linarith

theorem hidden_escapes {h₀ T : ℕ} (hT : T ≤ h₀) : ¬ ∃ t, h₀ ≤ t ∧ t < T := by
  rintro ⟨t, h1, h2⟩; omega

theorem limitation_not_justified_of_sharesGain {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {κ : C.State → ℝ}
    {lX lP : C.Law} {d : ℕ → Bool} [Nonempty C.State] (hX : Contract.Selects C G (Finset.range N) w D κ lX d)
    (hP : Contract.Selects C G (Finset.range N) w D κ lP (Selection.best D))
    (hw : ∀ i ∈ Finset.range N, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lP s b)
    {t₀ : ℕ} (ht : t₀ < N) (hw₀ : 0 < w t₀) (hm : Selection.Mismatch D d t₀)
    (hS : Contract.SharesGain C G lX lP) : ¬ C.Justified lX :=
  hX.not_justified_of_sharesGain hP hw hout (Finset.mem_range.2 ht) hw₀ hm hS

theorem limitation_not_justified {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {κ : C.State → ℝ} {lX lP : C.Law}
    {d : ℕ → Bool} [Nonempty C.State] (hX : Selects C G (Finset.range N) w D κ lX d)
    (hP : Selects C G (Finset.range N) w D κ lP (best D)) (hw : ∀ i ∈ Finset.range N, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lP s b) {t₀ : ℕ} (ht : t₀ < N) (hw₀ : 0 < w t₀)
    (hm : Mismatch D d t₀) (hT : Transfers C G) (hf : lP ∈ C.feasible) : ¬ C.Justified lX :=
  limitation_not_justified_of_sharesGain hX hP hw hout ht hw₀ hm
    (hT.sharesGain hf (hX.waste hP hw hout (Finset.mem_range.2 ht) hw₀ hm).le)

end Limitation

namespace Models

open Worlds.Small (B S kindF subF world bad ch upto_all V)

noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S → B → ℝ) : Contract world :=
  Worlds.Small.mk L feas w fun _ _ _ => True

variable {L : Type} {feas : Set L} {w : L → S → B → ℝ}

theorem badMinority_mk : BadMinority (mk L feas w) := Worlds.Small.badMinority_mk

theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (l : L) : (mk L feas w).value T φ l = V φ (w l) :=
  Worlds.Small.value_mk T φ l

theorem not_superior_mk {l l' : L} (h : ∃ φ, Chooser φ ∧ V φ (w l) < V φ (w l')) :
    ¬ (mk L feas w).Superior l l' :=
  Worlds.Small.not_superior_mk h

theorem mass_mk : mass (mk L feas w) = 6 := by
  simp [mass]

noncomputable def abW (l : Bool) (s : S) (b : B) : ℝ :=
  if l = false ∧ s.1 = 0 then (if b = 0 then -1 else if b = 1 then -2 else 0) else 0

noncomputable abbrev abM : Contract world := mk Bool Set.univ abW

theorem abuse_world : Abuse abM 0 1 1 2 false true ∧ ¬ abM.Justified false ∧ abM.Justified true := by
  have hA : Abuse abM 0 1 1 2 false true := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s b hs h0 h1 => ?_, fun s b hs => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [abW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [abW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all [abW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all [abW, bad]
  refine ⟨hA, hA.not_justified (show (0 : B).val < 3 by decide) (by norm_num) (by norm_num) (Set.mem_univ _),
    Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => by
      show abW false s b ≤ abW true s b
      obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [abW]
  · exact Contract.superior_irrefl _

noncomputable def abW' (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if s.1 ≠ 0 ∧ s.2 = 0 ∧ b = 0 then -5 / 2 else 0) else abW false s b

noncomputable abbrev abM' : Contract world := mk Bool Set.univ abW'

theorem abuse_good_needed : abM'.Justified false ∧ abM'.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (-2), chooser_min (-2), by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, abW', abW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, abW', abW]⟩
    · exact Contract.superior_irrefl _

noncomputable def wrW (l : Bool) (s : S) (b : B) : ℝ := if l = false ∧ s.2 = 0 ∧ b = 1 then -2 else 0

noncomputable abbrev wrM : Contract world := mk Bool Set.univ wrW

theorem wronged_world : WrongedOnly wrM 1 2 (fun s => s.2 = 0) false true ∧ ¬ wrM.Justified false := by
  have hW : WrongedOnly wrM 1 2 (fun s => s.2 = 0) false true := by
    refine ⟨fun s => ?_, fun s b hb => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp [wrW]
    · show wrW false s b ≤ wrW true s b
      unfold wrW; simp [hb]
  exact ⟨hW, hW.not_justified (by norm_num) ⟨((0 : Fin 3), (0 : Fin 2)), rfl⟩ (Set.mem_univ _)⟩

noncomputable def stW (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then 2 else if b = 2 then -2 else 0)
  else (if b = 0 then (if s.2 = 0 then 4 else 0) - 1 else if b = 2 then -(if s.2 = 0 then 4 else 0) - 1 else 0)

noncomputable abbrev stM : Contract world := mk Bool Set.univ stW

theorem pWin_st : pWin stM (fun s => s.2 = 0) = 3 := by
  unfold pWin
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

theorem settlement_world : Trial stM 0 2 (fun s => s.2 = 0) 0 0 4 1 1 false ∧ Settled stM 0 2 0 0 2 true ∧
    stM.Superior true false ∧ ¬ stM.Justified false := by
  have hT : Trial stM 0 2 (fun s => s.2 = 0) 0 0 4 1 1 false := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · show stW false s 0 = _
      by_cases h : s.2 = 0 <;> simp [stW, h]
    · show stW false s 2 = _
      by_cases h : s.2 = 0 <;> simp [stW, h]
  have hS : Settled stM 0 2 0 0 2 true := ⟨fun s => by simp [stW], fun s => by simp [stW]⟩
  have hsup : stM.Superior true false := by
    refine settlement_superior hT hS (by decide) ?_ ?_ (fun s b h0 h2 => ?_) ?_
    · rw [pWin_st, mass_mk]; norm_num
    · rw [pWin_st, mass_mk]; norm_num
    · show stW false s b ≤ stW true s b
      simp [stW, h0, h2]
    · rw [mass_mk]; norm_num
  exact ⟨hT, hS, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def stW' (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then 5 else if b = 2 then -5 else 0) else stW false s b

noncomputable abbrev stM' : Contract world := mk Bool Set.univ stW'

theorem range_needed : stM'.Justified false ∧ stM'.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (-1), chooser_min (-1), by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, stW', stW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, stW', stW]⟩
    · exact Contract.superior_irrefl _

noncomputable def coW (k : ℝ) (l : Bool) (s : S) (b : B) : ℝ :=
  if s.2 = 0 then (if l = false then (if b = 1 then -3 else 0) else (if b = 0 then -k else 0)) else 0

noncomputable abbrev coM (k : ℝ) : Contract world := mk Bool Set.univ (coW k)

theorem concealment_world : Concealment (coM 1) 0 1 1 3 (fun s => s.2 = 0) false true ∧
    (coM 1).Superior true false ∧ ¬ (coM 1).Justified false := by
  have hC : Concealment (coM 1) 0 1 1 3 (fun s => s.2 = 0) false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s b h0 h1 => ?_⟩
    · show coW 1 true s 0 = coW 1 false s 0 - _
      by_cases h : s.2 = 0 <;> simp [coW, h]
    · show coW 1 false s 1 = coW 1 true s 1 - _
      by_cases h : s.2 = 0 <;> simp [coW, h]
    · show coW 1 true s 1 - 3 ≤ coW 1 true s 0
      have hs' : s.2 = 0 := hs
      simp [coW, hs']
    · show coW 1 false s b ≤ coW 1 true s b
      by_cases h : s.2 = 0 <;> simp [coW, h, h0, h1]
  have hsup := hC.superior (by decide) (by simp [ch]) (by norm_num) (by norm_num) ⟨((0 : Fin 3), (0 : Fin 2)), rfl⟩
  exact ⟨hC, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

theorem disclosure_cost_needed : (coM 4).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨id, chooser_id, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, coW]⟩

noncomputable def rlW (a δ : ℝ) (l : Bool) (_ : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then a else 0) else (if b = 0 then a - 1 - δ else if b = 1 then 1 else 0)

noncomputable abbrev rlM (a δ : ℝ) : Contract world := mk Bool Set.univ (rlW a δ)

theorem release_world : Release (rlM 1 1) 1 0 1 (fun _ => 1) false true ∧ ¬ (rlM 1 1).Justified false := by
  have hR : Release (rlM 1 1) 1 0 1 (fun _ => 1) false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun _ => zero_le_one, fun s => ?_, fun s b h1 h0 => ?_⟩
    · show rlW 1 1 false s 1 = rlW 1 1 true s 1 + 1
      simp [rlW]
    · show rlW 1 1 false s 0 = rlW 1 1 true s 0 - 1 - 1
      simp [rlW]
    · show rlW 1 1 true s 0 - 1 ≤ rlW 1 1 true s 1
      simp [rlW]
    · show rlW 1 1 false s b ≤ rlW 1 1 true s b
      simp [rlW, h1, h0]
  exact ⟨hR, hR.not_justified (by decide) (by simp [ch]) zero_le_one ⟨((0 : Fin 3), (0 : Fin 2)), one_pos⟩
    (Set.mem_univ _)⟩

theorem release_weaker_needed : (rlM 5 (1 / 2)).Justified false ∧ (rlM 5 (1 / 2)).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (1 / 2), chooser_min (1 / 2), by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, rlW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, rlW]⟩
    · exact Contract.superior_irrefl _

noncomputable def one : Unit → ℝ := fun _ => 1

noncomputable def seW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ b = 0 then 1 else 0

noncomputable def seTW (l : Bool × (S → B → ℝ)) (s : S) (b : B) : ℝ :=
  seW l.1 s b + if b ∈ ({0, 1} : Finset B) then l.2 s b else 0

noncomputable abbrev seTM : Contract world := mk (Bool × (S → B → ℝ)) Set.univ seTW

theorem selects_world : Transfers seTM {0, 1} ∧
    Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (false, fun _ _ => 0) (fun _ => false) ∧
    Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (true, fun _ _ => 0) (best one) ∧
    ¬ seTM.Justified (false, fun _ _ => 0) := by
  have hT : Transfers seTM {0, 1} := by
    intro l' _ τ _
    refine ⟨(l'.1, fun s b => l'.2 s b + τ s b), Set.mem_univ _, fun s b => ?_⟩
    show seTW _ s b = seTW l' s b + _
    unfold seTW
    by_cases hb : b ∈ ({0, 1} : Finset B)
    · simp only [hb, ↓reduceIte]; ring
    · simp only [hb, ↓reduceIte, add_zero]
  have h0 : Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (false, fun _ _ => 0) (fun _ => false) := by
    refine ⟨fun s => ?_⟩
    simp [total, gain, seTW, seW, one]
  have h1 : Selects seTM {0, 1} Finset.univ one one (fun _ => 0) (true, fun _ _ => 0) (best one) := by
    refine ⟨fun s => ?_⟩
    simp [total, gain, seTW, seW, one, best]
  refine ⟨hT, h0, h1, h0.not_justified h1 (fun _ _ => by norm_num [one]) (fun s b hb => ?_) (Finset.mem_univ ())
    (by norm_num [one]) (Or.inr ⟨rfl, by norm_num [one]⟩) hT (Set.mem_univ _)⟩
  show seTW _ s b ≤ seTW _ s b
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [seTW, seW, hb.1, hb.2]

noncomputable def ntW (l : Bool) (_ : S) (b : B) : ℝ := if l = true then (if b = 0 then 2 else if b = 1 then -1 else 0)
  else 0

noncomputable abbrev ntM : Contract world := mk Bool Set.univ ntW

theorem transfers_needed : Selects ntM {0, 1} Finset.univ one one (fun _ => 0) false (fun _ => false) ∧
    Selects ntM {0, 1} Finset.univ one one (fun _ => 0) true (best one) ∧ ntM.Justified false ∧ ntM.Justified true := by
  refine ⟨⟨fun s => ?_⟩, ⟨fun s => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · simp [total, gain, ntW, one]
  · simp [total, gain, ntW, one, best]
    norm_num
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ntW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ntW]⟩
    · exact Contract.superior_irrefl _

noncomputable def nuσ (_ : Unit) (s b : Fin 3) : ℝ := if s = 0 ∧ b = 0 then 1 else if s = 0 ∧ b = 1 then 2 else 0

noncomputable def nuMal (_ : Unit) (s b : Fin 3) : ℝ := if s = 0 ∧ b = 0 then 2 else 0

def nuAct (_ : Unit) (s b : Fin 3) : Bool := decide (s = 0 ∧ b = 0)

noncomputable def nuPay (l : Unit) (s b : Fin 3) (a : Bool) : ℝ :=
  if b = 0 then (if a = true then -1 + (if s = 0 then 2 else 0) else 0) else -nuσ l s b

noncomputable abbrev nuC : Contract (Worlds.humans 3) :=
  Worlds.buildOneBad (n := 3) (by norm_num) Unit Bool nuσ
    (fun _ s b => by unfold nuσ; split_ifs <;> norm_num) nuAct nuPay nuMal
    (fun _ s b => by unfold nuMal; split_ifs <;> norm_num)
    (fun _ s b h => by
      unfold nuMal
      split_ifs with hsb
      · exact absurd (hsb.2.trans hsb.1.symm) h
      · rfl)
    (fun _ s b => by
      unfold nuPay nuAct nuσ nuMal
      fin_cases s <;> fin_cases b <;> simp)
    (fun _ s b a => by
      unfold nuPay nuAct
      fin_cases s <;> fin_cases b <;> cases a <;> simp)

theorem nuisance_play : BadMinority nuC ∧
    (nuC.payoffIf () 0 0 true = 0 - 1 + nuC.malice () 0 0 ∧ nuC.payoffIf () 0 0 false = 0 ∧
      1 < nuC.malice () 0 0) ∧
    (¬ nuC.bad 1 0 ∧ nuC.payoffIf () 1 0 true = 0 - 1 + nuC.malice () 1 0 ∧ nuC.payoffIf () 1 0 false = 0) ∧
    nuC.act () 0 0 = true ∧ nuC.act () 1 0 = false := by
  refine ⟨Worlds.oneBad_badMinority (by norm_num) (by norm_num), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show nuPay () 0 0 true = 0 - 1 + nuMal () 0 0
    simp [nuPay, nuMal]
  · show nuPay () 0 0 false = 0
    simp [nuPay]
  · show (1 : ℝ) < nuMal () 0 0
    simp [nuMal]
  · show ¬ Worlds.oneBad 3 1 0
    unfold Worlds.oneBad
    decide
  · show nuPay () 1 0 true = 0 - 1 + nuMal () 1 0
    simp [nuPay, nuMal]
  · show nuPay () 1 0 false = 0
    simp [nuPay]
  · show nuAct () 0 0 = true
    decide
  · show nuAct () 1 0 = false
    decide

@[deprecated (since := "2026-12-11")] alias B := Worlds.Small.B
@[deprecated (since := "2026-12-11")] alias S := Worlds.Small.S
@[deprecated (since := "2026-12-11")] alias kindF := Worlds.Small.kindF
@[deprecated (since := "2026-12-11")] alias subF := Worlds.Small.subF
@[deprecated (since := "2026-12-11")] alias world := Worlds.Small.world
@[deprecated (since := "2026-12-11")] alias bad := Worlds.Small.bad
@[deprecated (since := "2026-12-11")] alias ch := Worlds.Small.ch
@[deprecated (since := "2026-12-11")] alias upto_all := Worlds.Small.upto_all
@[deprecated (since := "2026-12-11")] alias V := Worlds.Small.V

end Models

@[deprecated (since := "2026-12-11")] alias gain := Selection.gain
@[deprecated (since := "2026-12-11")] alias best := Selection.best
@[deprecated (since := "2026-12-11")] alias term_le_best := Selection.term_le_best
@[deprecated (since := "2026-12-11")] alias Mismatch := Selection.Mismatch
@[deprecated (since := "2026-12-11")] alias term_lt_best := Selection.term_lt_best
@[deprecated (since := "2026-12-11")] alias gain_le_best := Selection.gain_le_best
@[deprecated (since := "2026-12-11")] alias gain_lt_best := Selection.gain_lt_best
@[deprecated (since := "2026-12-11")] alias gain_eq_best := Selection.gain_eq_best
@[deprecated (since := "2026-12-11")] alias Waste := Contract.Waste
@[deprecated (since := "2026-12-11")] alias Waste.not_justified := Contract.Waste.not_justified
@[deprecated (since := "2026-12-11")] alias Waste.util_lt := Contract.Waste.util_lt
@[deprecated (since := "2026-12-11")] alias Waste.not_superior := Contract.Waste.not_superior
@[deprecated (since := "2026-12-11")] alias Selects := Contract.Selects
@[deprecated (since := "2026-12-11")] alias Selects.waste := Contract.Selects.waste
@[deprecated (since := "2026-12-11")] alias Selects.not_justified := Contract.Selects.not_justified
@[deprecated (since := "2026-12-11")] alias Selects.util_lt := Contract.Selects.util_lt
@[deprecated (since := "2026-12-11")] alias prefers_of_sure := Contract.prefers_of_sure
@[deprecated (since := "2026-12-11")] alias superior_of_sure := Contract.superior_of_sure
@[deprecated (since := "2026-12-11")] alias Abuse := Contract.Abuse
@[deprecated (since := "2026-12-11")] alias Abuse.paretoBetter := Contract.Abuse.paretoBetter
@[deprecated (since := "2026-12-11")] alias Abuse.not_justified := Contract.Abuse.not_justified
@[deprecated (since := "2026-12-11")] alias WrongedOnly := Contract.WrongedOnly
@[deprecated (since := "2026-12-11")] alias WrongedOnly.paretoBetter := Contract.WrongedOnly.paretoBetter
@[deprecated (since := "2026-12-11")] alias WrongedOnly.not_justified := Contract.WrongedOnly.not_justified
@[deprecated (since := "2026-12-11")] alias welfare_eq_of_windfall := Contract.welfare_eq_of_windfall

end Lex.Litigation
