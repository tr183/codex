import Lex.Assemble

open Finset Filter Topology

namespace Lex.Finance

open Contract (superior_irrefl superior_of_paretoBetter not_superior_of_le prefers_of_le mass expect_le_of_floor
  expect_le_of_spread prefers_of_group superior_of_group not_superior_of_floorOn not_superior_of_util sum_ite_prop
  act_ne_of_lt)

section Tools

variable {W : World} {C : Contract W}

theorem mass_nonneg (C : Contract W) : 0 ≤ mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le

theorem mass_pos (s₀ : C.State) : 0 < mass C :=
  lt_of_lt_of_le (C.prob_pos s₀)
    (Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le) (C.mem_states s₀))

theorem expect_id (l : C.Law) (b : W.Being) :
    Contract.expect C id l b = ∑ s ∈ C.states, C.prob s * C.welfare l s b := rfl

end Tools

section Runs

noncomputable def early (N c₁ k : ℝ) : ℝ := if k * c₁ ≤ N then c₁ else N / k

noncomputable def late (N R c₁ k : ℝ) : ℝ := if k * c₁ ≤ N then R * (N - k * c₁) / (N - k) else 0

variable {N R c₁ k n : ℝ}

theorem early_le (hk : 0 < k) : early N c₁ k ≤ c₁ := by
  unfold early
  split_ifs with h
  · exact le_rfl
  · rw [div_le_iff₀ hk]
    linarith [not_le.1 h]

theorem early_pos (hN : 0 < N) (hc : 0 < c₁) (hk : 0 < k) : 0 < early N c₁ k := by
  unfold early
  split_ifs
  · exact hc
  · exact div_pos hN hk

theorem wait_best (hn : 0 ≤ n) (hIC : c₁ ≤ late N R c₁ n) : early N c₁ (n + 1) ≤ late N R c₁ n :=
  (early_le (by linarith)).trans hIC

theorem wait_best_strict (hn : 0 ≤ n) (hIC : c₁ < late N R c₁ n) : early N c₁ (n + 1) < late N R c₁ n :=
  (early_le (by linarith)).trans_lt hIC

theorem run_best (hN : 1 < N) (hrun : N < (N - 1) * c₁) : late N R c₁ (N - 1) < early N c₁ N := by
  have hc : 0 < c₁ := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : ¬ (N - 1) * c₁ ≤ N := not_le.2 hrun
  have h2 : ¬ N * c₁ ≤ N := by nlinarith
  simp only [late, early, h1, h2, ite_false]
  rw [div_self (by linarith)]
  norm_num

theorem wait_dominant (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hR : 1 < R) (hk : 0 ≤ k) (hkN : k + 1 ≤ N) :
    early N c₁ (k + 1) < late N R c₁ k := by
  have h1 : (k + 1) * c₁ ≤ N := by nlinarith
  have h2 : k * c₁ ≤ N := by nlinarith
  have hNk : 0 < N - k := by linarith
  have h3 : N - k ≤ N - k * c₁ := by nlinarith
  simp only [early, late, h1, h2, ite_true]
  rw [lt_div_iff₀ hNk]
  nlinarith

theorem both_equilibria_example :
    early 3 2 (1 + 1) < late 3 5 2 1 ∧ late 3 5 2 (3 - 1) < early 3 2 3 ∧ late 3 5 2 1 = 5 / 2 := by
  refine ⟨wait_best_strict (by norm_num) ?_, run_best (by norm_num) (by norm_num), ?_⟩ <;> norm_num [late]

noncomputable def topUp (N R c₁ c₂ k : ℝ) : ℝ := k * (c₁ - early N c₁ k) + (N - k) * (c₂ - late N R c₁ k)

theorem topUp_good (h : n * c₁ ≤ N) : topUp N R c₁ (late N R c₁ n) n = 0 := by
  simp [topUp, early, h]

theorem topUp_run (hN : 0 < N) (hc : 1 < c₁) : topUp N R c₁ c₂ N = N * (c₁ - 1) ∧ 0 < N * (c₁ - 1) := by
  have h : ¬ N * c₁ ≤ N := by nlinarith
  refine ⟨?_, mul_pos hN (by linarith)⟩
  simp only [topUp, early, h, ite_false, sub_self, zero_mul, add_zero]
  rw [div_self hN.ne']

noncomputable def latePay (R π c₁ : ℝ) : ℝ := R * (1 - π * c₁) / (1 - π)

noncomputable def ddValue (u : ℝ → ℝ) (R π c₁ : ℝ) : ℝ := π * u c₁ + (1 - π) * u (latePay R π c₁)

theorem latePay_one {R π : ℝ} (hπ : π ≠ 1) : latePay R π 1 = R := by
  have h : (1 : ℝ) - π ≠ 0 := sub_ne_zero.2 (Ne.symm hπ)
  unfold latePay
  rw [mul_one, mul_div_assoc, div_self h, mul_one]

theorem late_eq_latePay {π : ℝ} (hN : 0 < N) (h : π * N * c₁ ≤ N) :
    late N R c₁ (π * N) = latePay R π c₁ := by
  simp only [late, h, ite_true, latePay]
  rw [show N - π * N * c₁ = N * (1 - π * c₁) by ring, show N - π * N = N * (1 - π) by ring, mul_left_comm,
    mul_div_mul_left _ _ hN.ne']

theorem insurance_gain {u : ℝ → ℝ} {d₁ dR π : ℝ} (hu1 : HasDerivAt u d₁ 1) (huR : HasDerivAt u dR R)
    (hdd : R * dR < d₁) (hπ0 : 0 < π) (hπ1 : π < 1) (hR : 1 < R) :
    ∃ c₁, 1 < c₁ ∧ c₁ < latePay R π c₁ ∧ latePay R π c₁ < R ∧ ddValue u R π 1 < ddValue u R π c₁ := by
  have h1π : 0 < 1 - π := by linarith
  have hc2 : HasDerivAt (latePay R π) (R * -(π * 1) / (1 - π)) 1 :=
    ((((hasDerivAt_id (1 : ℝ)).const_mul π).const_sub 1).const_mul R).div_const (1 - π)
  have huR' : HasDerivAt u dR (latePay R π 1) := by rwa [latePay_one hπ1.ne]
  have hcomp : HasDerivAt (fun c => u (latePay R π c)) (dR * (R * -(π * 1) / (1 - π))) 1 :=
    huR'.comp 1 hc2
  have hf : HasDerivAt (ddValue u R π) (π * d₁ + (1 - π) * (dR * (R * -(π * 1) / (1 - π)))) 1 :=
    (hu1.const_mul π).add (hcomp.const_mul (1 - π))
  have hpos : 0 < π * d₁ + (1 - π) * (dR * (R * -(π * 1) / (1 - π))) := by
    have e : (1 - π) * (dR * (R * -(π * 1) / (1 - π))) = -(π * (R * dR)) := by
      calc (1 - π) * (dR * (R * -(π * 1) / (1 - π))) = -(π * (R * dR)) * ((1 - π) / (1 - π)) := by ring
        _ = -(π * (R * dR)) := by rw [div_self h1π.ne', mul_one]
    rw [e]
    nlinarith [mul_pos hπ0 (sub_pos.2 hdd)]
  have hev : ∀ᶠ c in 𝓝[>] (1 : ℝ), ddValue u R π 1 < ddValue u R π c := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
    have ht' : ∀ᶠ c in 𝓝[>] (1 : ℝ), 0 < slope (ddValue u R π) 1 c :=
      ht.filter_mono (nhdsWithin_mono _ fun c hc => (Set.mem_Ioi.1 hc).ne')
    filter_upwards [ht', self_mem_nhdsWithin] with c hc hc1
    rw [slope_def_field] at hc
    have hc1' : 0 < c - 1 := sub_pos.2 hc1
    have := (div_pos_iff_of_pos_right hc1').1 hc
    linarith
  have hd : 0 < 1 - π + R * π := by nlinarith
  have hb : 1 < R / (1 - π + R * π) := by
    rw [lt_div_iff₀ hd]
    nlinarith [mul_pos (sub_pos.2 hR) h1π]
  obtain ⟨c, hc, hcI⟩ := (hev.and (Ioo_mem_nhdsGT hb)).exists
  refine ⟨c, hcI.1, ?_, ?_, hc⟩
  · have h := hcI.2
    rw [lt_div_iff₀ hd] at h
    unfold latePay
    rw [lt_div_iff₀ h1π]
    nlinarith
  · unfold latePay
    rw [div_lt_iff₀ h1π]
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < R) hπ0) (sub_pos.2 hcI.1)]

theorem crra2_example :
    latePay 4 (1 / 2) (4 / 3) = 8 / 3 ∧ ddValue (fun c => 1 - 1 / c) 4 (1 / 2) 1 = 3 / 8 ∧
      ddValue (fun c => 1 - 1 / c) 4 (1 / 2) (4 / 3) = 7 / 16 := by
  refine ⟨by norm_num [latePay], by norm_num [ddValue, latePay], by norm_num [ddValue, latePay]⟩

end Runs

section DepositsVeil

open Classical

variable {W : World} {C : Contract W}

structure LiquidityShocks (C : Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (π : ℝ) :
    Prop where
  chance : ∀ b ∈ G, ∑ s ∈ C.states with imp s b, C.prob s = π * mass C

def Pays (C : Contract W) (l : C.Law) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (x y : ℝ) : Prop :=
  ∀ s b, b ∈ G → C.welfare l s b = if imp s b then x else y

variable {G : Finset W.Being} {imp : C.State → W.Being → Prop} {π : ℝ}

theorem Pays.mean (hLS : LiquidityShocks C G imp π) {l : C.Law} {x y : ℝ} (h : Pays C l G imp x y)
    {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare l s b = mass C * (π * x + (1 - π) * y) := by
  calc ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (if imp s b then x else y) :=
        Finset.sum_congr rfl fun s _ => by rw [h s b hb]
    _ = mass C * (π * x + (1 - π) * y) := by rw [sum_ite_prop, hLS.chance b hb]; ring

theorem bank_expect_le (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂)) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R ≤ π * u c₁ + (1 - π) * u c₂) {b : W.Being} (hbG : b ∈ G)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : Contract.expect C φ la b ≤ Contract.expect C φ lb b := by
  refine expect_le_of_spread (hu (h1.trans (h12.trans h2))) (fun s => ?_) (fun s => ?_) ?_ hφ
  · rw [ha s b hbG]
    split_ifs <;> simp
  · rw [hb s b hbG]
    split_ifs
    · exact ⟨hu h1, hu (h12.trans h2)⟩
    · exact ⟨hu (h1.trans h12), hu h2⟩
  · rw [Pays.mean hLS ha hbG, Pays.mean hLS hb hbG]
    exact mul_le_mul_of_nonneg_left hgain (mass_nonneg C)

theorem bank_prefers (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R ≤ π * u c₁ + (1 - π) * u c₂) : C.Prefers lb la :=
  prefers_of_group hout fun _ hφ _ hbG => bank_expect_le hLS ha hb hu h1 h12 h2 hgain hbG hφ

theorem bank_superior (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R < π * u c₁ + (1 - π) * u c₂) (hG : G.Nonempty) (s₀ : C.State) :
    C.Superior lb la := by
  refine superior_of_group hout (fun _ hφ _ hbG => bank_expect_le hLS ha hb hu h1 h12 h2 hgain.le hbG hφ) ?_
  obtain ⟨b, hbG⟩ := hG
  refine ⟨b, hbG, ?_⟩
  rw [expect_id, expect_id, Pays.mean hLS ha hbG, Pays.mean hLS hb hbG]
  exact mul_lt_mul_of_pos_left hgain (mass_pos s₀)

theorem autarky_not_justified (hLS : LiquidityShocks C G imp π) {la lb : C.Law} {u : ℝ → ℝ} {R c₁ c₂ : ℝ}
    (ha : Pays C la G imp (u 1) (u R)) (hb : Pays C lb G imp (u c₁) (u c₂))
    (hout : ∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) (hu : Monotone u)
    (h1 : 1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ R)
    (hgain : π * u 1 + (1 - π) * u R < π * u c₁ + (1 - π) * u c₂) (hG : G.Nonempty) (s₀ : C.State)
    (hlb : lb ∈ C.feasible) : ¬ C.Justified la :=
  fun h => h.2 lb hlb (bank_superior hLS ha hb hout hu h1 h12 h2 hgain hG s₀)

theorem deposits_insure (hLS : LiquidityShocks C G imp π) (hG : G.Nonempty) (s₀ : C.State) {u : ℝ → ℝ}
    (hu : Monotone u) {d₁ dR R : ℝ} (hd₁ : HasDerivAt u d₁ 1) (hdR : HasDerivAt u dR R) (hdd : R * dR < d₁)
    (hπ0 : 0 < π) (hπ1 : π < 1) (hR : 1 < R) {la : C.Law} (ha : Pays C la G imp (u 1) (u R)) :
    ∃ c₁, 1 < c₁ ∧ c₁ < latePay R π c₁ ∧ latePay R π c₁ < R ∧
      ∀ lb, Pays C lb G imp (u c₁) (u (latePay R π c₁)) →
        (∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) → C.Superior lb la := by
  obtain ⟨c₁, h1, h12, h2, hgain⟩ := insurance_gain hd₁ hdR hdd hπ0 hπ1 hR
  refine ⟨c₁, h1, h12, h2, fun lb hb hout =>
    bank_superior hLS ha hb hout hu h1.le h12.le h2.le ?_ hG s₀⟩
  have e : ddValue u R π 1 = π * u 1 + (1 - π) * u R := by rw [ddValue, latePay_one hπ1.ne]
  rw [← e]
  exact hgain

structure PatientChoice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ)
    (N R c₁ k : ℝ) : Prop where
  withdraw : C.payoffIf l s b w = u (early N c₁ (k + 1))
  wait : C.payoffIf l s b v = u (late N R c₁ k)

structure ImpatientChoice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ)
    (N c₁ k : ℝ) : Prop where
  withdraw : C.payoffIf l s b w = u (early N c₁ (k + 1))
  wait : C.payoffIf l s b v = u 0

variable {l : C.Law} {s : C.State} {b : W.Being} {w v : C.Action} {u : ℝ → ℝ} {N R c₁ c₂ k n : ℝ}

theorem selfish_runs (hb : W.actor b) (hs : C.selfish s b) (hg : PatientChoice C l s b w v u N R c₁ (N - 1))
    (hu : StrictMono u) (hN : 1 < N) (hrun : N < (N - 1) * c₁) : C.act l s b ≠ v :=
  act_ne_of_lt hb hs (a' := w) (by rw [hg.withdraw, hg.wait, sub_add_cancel]; exact hu (run_best hN hrun))

theorem selfish_waits (hb : W.actor b) (hs : C.selfish s b) (hg : PatientChoice C l s b w v u N R c₁ n)
    (hu : StrictMono u) (hn : 0 ≤ n) (hIC : c₁ < late N R c₁ n) : C.act l s b ≠ w :=
  act_ne_of_lt hb hs (a' := v) (by rw [hg.withdraw, hg.wait]; exact hu (wait_best_strict hn hIC))

theorem impatient_withdraws (hb : W.actor b) (hs : C.selfish s b) (hg : ImpatientChoice C l s b w v u N c₁ k)
    (hu : StrictMono u) (hN : 0 < N) (hc : 0 < c₁) (hk : 0 ≤ k) : C.act l s b ≠ v :=
  act_ne_of_lt hb hs (a' := w) (by rw [hg.withdraw, hg.wait]; exact hu (early_pos hN hc (by linarith)))

theorem selfish_waits_uninsured (hb : W.actor b) (hs : C.selfish s b)
    (hg : PatientChoice C l s b w v u N R c₁ k) (hu : StrictMono u) (hc0 : 0 < c₁) (hc1 : c₁ ≤ 1) (hR : 1 < R)
    (hk : 0 ≤ k) (hkN : k + 1 ≤ N) : C.act l s b ≠ w :=
  act_ne_of_lt hb hs (a' := v) (by rw [hg.withdraw, hg.wait]; exact hu (wait_dominant hc0 hc1 hR hk hkN))

structure GuaranteedChoice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (w v : C.Action) (u : ℝ → ℝ)
    (c₁ c₂ : ℝ) : Prop where
  withdraw : C.payoffIf l s b w = u c₁
  wait : C.payoffIf l s b v = u c₂

theorem selfish_waits_guaranteed (hb : W.actor b) (hs : C.selfish s b)
    (hg : GuaranteedChoice C l s b w v u c₁ c₂) (hu : StrictMono u) (h : c₁ < c₂) : C.act l s b ≠ w :=
  act_ne_of_lt hb hs (a' := v) (by rw [hg.withdraw, hg.wait]; exact hu h)

structure RunRisk (C : Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop) (run : C.State → Prop)
    (lu lg : C.Law) (u : ℝ → ℝ) (c₁ c₂ : ℝ) : Prop where
  calm : ∀ s b, b ∈ G → ¬ run s → C.welfare lu s b = if imp s b then u c₁ else u c₂
  panic : ∀ s b, b ∈ G → run s → C.welfare lu s b = u 1
  guaranteed : Pays C lg G imp (u c₁) (u c₂)
  outside : ∀ s b, b ∉ G → C.welfare lg s b = C.welfare lu s b

variable {run : C.State → Prop} {lu lg : C.Law}

theorem RunRisk.paretoBetter (h : RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u) (h1 : 1 < c₁)
    (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) : C.ParetoBetter lg lu := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [h.guaranteed s b hb]
      by_cases hr : run s
      · rw [h.panic s b hb hr]
        split_ifs
        · exact hu.monotone h1.le
        · exact hu.monotone (h1.le.trans h12)
      · exact (h.calm s b hb hr).le
    · exact (h.outside s b hb).ge
  · obtain ⟨s, hr⟩ := hrun
    obtain ⟨b, hb⟩ := hG
    refine ⟨s, b, ?_⟩
    rw [h.guaranteed s b hb, h.panic s b hb hr]
    split_ifs
    · exact hu h1
    · exact hu (h1.trans_le h12)

theorem RunRisk.superior (h : RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u) (h1 : 1 < c₁)
    (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) : C.Superior lg lu :=
  superior_of_paretoBetter (h.paretoBetter hu h1 h12 hrun hG)

theorem RunRisk.uninsured_not_justified (h : RunRisk C G imp run lu lg u c₁ c₂) (hu : StrictMono u)
    (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) (hlg : lg ∈ C.feasible) :
    ¬ C.Justified lu :=
  fun hj => hj.2 lg hlg (h.superior hu h1 h12 hrun hG)

end DepositsVeil

section Hazard

def ownSafe (Rs k : ℝ) : ℝ := Rs - (1 - k)

def ownRisky (θ Rh k : ℝ) : ℝ := θ * (Rh - (1 - k))

def putValue (θ k : ℝ) : ℝ := (1 - θ) * (1 - k)

def riskGain (θ Rh Rs k : ℝ) : ℝ := ownRisky θ Rh k - ownSafe Rs k

theorem riskGain_eq (θ Rh Rs k : ℝ) : riskGain θ Rh Rs k = putValue θ k - (Rs - θ * Rh) := by
  unfold riskGain ownRisky ownSafe putValue
  ring

theorem ownRisky_eq (θ Rh k : ℝ) : ownRisky θ Rh k = θ * Rh - (1 - k) + putValue θ k := by
  unfold ownRisky putValue
  ring

theorem riskGain_one (θ Rh Rs : ℝ) : riskGain θ Rh Rs 1 = θ * Rh - Rs := by
  unfold riskGain ownRisky ownSafe
  ring

noncomputable def kStar (θ Rh Rs : ℝ) : ℝ := 1 - (Rs - θ * Rh) / (1 - θ)

variable {θ Rh Rs k k' μ : ℝ}

theorem riskGain_pos_iff (hθ : θ < 1) : 0 < riskGain θ Rh Rs k ↔ k < kStar θ Rh Rs := by
  have h0 : 0 < 1 - θ := by linarith
  rw [riskGain_eq, putValue, kStar]
  constructor
  · intro h
    have : (Rs - θ * Rh) / (1 - θ) < 1 - k := by
      rw [div_lt_iff₀ h0]
      linarith
    linarith
  · intro h
    have : (Rs - θ * Rh) / (1 - θ) < 1 - k := by linarith
    rw [div_lt_iff₀ h0] at this
    linarith

theorem riskGain_nonpos_iff (hθ : θ < 1) : riskGain θ Rh Rs k ≤ 0 ↔ kStar θ Rh Rs ≤ k := by
  rw [← not_lt, riskGain_pos_iff hθ, not_lt]

theorem riskGain_neg_iff (hθ : θ < 1) : riskGain θ Rh Rs k < 0 ↔ kStar θ Rh Rs < k := by
  have h0 : 0 < 1 - θ := by linarith
  rw [riskGain_eq, putValue, kStar]
  constructor
  · intro h
    have : 1 - k < (Rs - θ * Rh) / (1 - θ) := by
      rw [lt_div_iff₀ h0]
      linarith
    linarith
  · intro h
    have : 1 - k < (Rs - θ * Rh) / (1 - θ) := by linarith
    rw [lt_div_iff₀ h0] at this
    linarith

theorem riskGain_anti (hθ : θ ≤ 1) (hk : k ≤ k') : riskGain θ Rh Rs k' ≤ riskGain θ Rh Rs k := by
  rw [riskGain_eq, riskGain_eq, putValue, putValue]
  nlinarith

theorem riskGain_strictAnti (hθ : θ < 1) (hk : k < k') : riskGain θ Rh Rs k' < riskGain θ Rh Rs k := by
  rw [riskGain_eq, riskGain_eq, putValue, putValue]
  nlinarith

theorem kStar_pos_iff (hθ : θ < 1) : 0 < kStar θ Rh Rs ↔ Rs - θ * Rh < 1 - θ := by
  have h0 : 0 < 1 - θ := by linarith
  rw [kStar, sub_pos, div_lt_one h0]

theorem kStar_lt_one (hθ : θ < 1) (hΔ : θ * Rh < Rs) : kStar θ Rh Rs < 1 := by
  have h0 : 0 < 1 - θ := by linarith
  rw [kStar, sub_lt_self_iff]
  exact div_pos (by linarith) h0

theorem bad_deterred_iff (hθ : θ < 1) : riskGain θ Rh Rs k + μ < 0 ↔ kStar θ Rh Rs + μ / (1 - θ) < k := by
  have h0 : 0 < 1 - θ := by linarith
  have e : kStar θ Rh Rs + μ / (1 - θ) = 1 + (μ - (Rs - θ * Rh)) / (1 - θ) := by
    rw [kStar]
    ring
  rw [e, riskGain_eq, putValue]
  constructor
  · intro h
    have : (μ - (Rs - θ * Rh)) / (1 - θ) < k - 1 := by
      rw [div_lt_iff₀ h0]
      linarith
    linarith
  · intro h
    have : (μ - (Rs - θ * Rh)) / (1 - θ) < k - 1 := by linarith
    rw [div_lt_iff₀ h0] at this
    linarith

theorem looter_undeterred (hθ : θ ≤ 1) (hk : k ≤ 1) (hμ : Rs - θ * Rh < μ) : 0 < riskGain θ Rh Rs k + μ := by
  rw [riskGain_eq, putValue]
  nlinarith [mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hk)]

theorem band_of_capital (hθ : θ < 1) {μbar kK : ℝ} (hkK : kStar θ Rh Rs + μbar / (1 - θ) < kK)
    (hμ : μ ≤ μbar ∨ Rs - θ * Rh < μ) : riskGain θ Rh Rs kK + μ < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ := by
  rcases hμ with h | h
  · left
    have := (bad_deterred_iff hθ).2 hkK
    linarith
  · right
    rw [riskGain_one]
    linarith

end Hazard

section HazardVeil

open Classical

variable {W : World} {C : Contract W}

structure Incentive (C : Contract W) (l : C.Law) (s : C.State) (banker : W.Being) (safe risky : C.Action)
    (θ Rh Rs k μ : ℝ) : Prop where
  gain : C.payoffIf l s banker risky - C.payoffIf l s banker safe = riskGain θ Rh Rs k + μ
  malice_nonneg : 0 ≤ μ
  malice_good : ¬ C.bad s banker → μ = 0

variable {l : C.Law} {s : C.State} {banker : W.Being} {safe risky : C.Action} {θ Rh Rs k μ : ℝ}

theorem Incentive.takes_risk (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hg : 0 < riskGain θ Rh Rs k + μ) : C.act l s banker ≠ safe :=
  act_ne_of_lt hb hs (a' := risky) (by linarith [h.gain])

theorem Incentive.holds_safe (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hg : riskGain θ Rh Rs k + μ < 0) : C.act l s banker ≠ risky :=
  act_ne_of_lt hb hs (a' := safe) (by linarith [h.gain])

theorem Incentive.gain_nonneg (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (ha : C.act l s banker = risky) : 0 ≤ riskGain θ Rh Rs k + μ := by
  have := C.self_interest l s banker hb hs safe
  rw [ha] at this
  linarith [h.gain]

theorem hazard (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker) (hs : C.selfish s banker)
    (hθ : θ < 1) (hk : k < kStar θ Rh Rs) : C.act l s banker ≠ safe :=
  h.takes_risk hb hs (by linarith [(riskGain_pos_iff hθ).2 hk, h.malice_nonneg])

theorem capital_deters (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hgood : ¬ C.bad s banker) (hθ : θ < 1) (hk : kStar θ Rh Rs < k) :
    C.act l s banker ≠ risky :=
  h.holds_safe hb hs (by rw [h.malice_good hgood, add_zero]; exact (riskGain_neg_iff hθ).2 hk)

theorem looter_takes_risk (h : Incentive C l s banker safe risky θ Rh Rs k μ) (hb : W.actor banker)
    (hs : C.selfish s banker) (hθ : θ ≤ 1) (hk : k ≤ 1) (hμ : Rs - θ * Rh < μ) : C.act l s banker ≠ safe :=
  h.takes_risk hb hs (looter_undeterred hθ hk hμ)

structure BankSystem (C : Contract W) (G : Finset W.Being) (imp : C.State → W.Being → Prop)
    (run : C.State → Prop) (banker : W.Being) (safe risky : C.Action) (base : W.Being → ℝ) (u : ℝ → ℝ)
    (c₁ c₂ Rs m : ℝ) (lu lG lK : C.Law) : Prop where
  uninsured : ∀ s b, b ∈ G → C.welfare lu s b =
    base b + (if run s then u 1 else if imp s b then u c₁ else u c₂) + (if C.act lu s banker = risky then m else Rs)
  guaranteed : ∀ s b, b ∈ G → C.welfare lG s b =
    base b + (if imp s b then u c₁ else u c₂) + (if C.act lG s banker = risky then m else Rs)
  capital : ∀ s b, b ∈ G → C.welfare lK s b =
    base b + (if imp s b then u c₁ else u c₂) + (if C.act lK s banker = risky then m else Rs)
  outside_G : ∀ s b, b ∉ G → C.welfare lG s b = C.welfare lu s b
  outside_K : ∀ s b, b ∉ G → C.welfare lK s b = C.welfare lu s b
  two_u : ∀ s, C.act lu s banker = safe ∨ C.act lu s banker = risky
  two_G : ∀ s, C.act lG s banker = safe ∨ C.act lG s banker = risky
  two_K : ∀ s, C.act lK s banker = safe ∨ C.act lK s banker = risky
  alike : ∀ s, ¬ C.selfish s banker →
    C.act lG s banker = C.act lK s banker ∧ C.act lu s banker = C.act lK s banker

structure BankIncentives (C : Contract W) (banker : W.Being) (safe risky : C.Action) (θ Rh Rs kG kK : ℝ)
    (μ : C.State → ℝ) (lu lG lK : C.Law) : Prop where
  uninsured : ∀ s, Incentive C lu s banker safe risky θ Rh Rs 1 (μ s)
  guaranteed : ∀ s, Incentive C lG s banker safe risky θ Rh Rs kG (μ s)
  capital : ∀ s, Incentive C lK s banker safe risky θ Rh Rs kK (μ s)

variable {G : Finset W.Being} {imp : C.State → W.Being → Prop} {run : C.State → Prop} {base : W.Being → ℝ}
  {u : ℝ → ℝ} {c₁ c₂ m kG kK : ℝ} {μ : C.State → ℝ} {lu lG lK : C.Law}

theorem ret_capital_ge (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hk : kG < kK) (hm : m ≤ Rs) (s : C.State) :
    (if C.act lG s banker = risky then m else Rs) ≤ (if C.act lK s banker = risky then m else Rs) := by
  by_cases hs : C.selfish s banker
  · by_cases hK : C.act lK s banker = risky
    · have h1 := (hI.capital s).gain_nonneg hb hs hK
      have h2 : 0 < riskGain θ Rh Rs kG + μ s := by
        linarith [riskGain_strictAnti (Rh := Rh) (Rs := Rs) hθ hk]
      have hG' : C.act lG s banker = risky :=
        (hB.two_G s).resolve_left ((hI.guaranteed s).takes_risk hb hs h2)
      simp [hK, hG']
    · rw [ite_eq_right hK]
      split_ifs <;> linarith
  · exact le_of_eq (by rw [(hB.alike s hs).1])

theorem ret_capital_ge_uninsured (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ ≤ 1)
    (hkK : kK ≤ 1) (hm : m ≤ Rs)
    (hband : ∀ s, C.selfish s banker → riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ s)
    (s : C.State) :
    (if C.act lu s banker = risky then m else Rs) ≤ (if C.act lK s banker = risky then m else Rs) := by
  by_cases hs : C.selfish s banker
  · rcases hband s hs with h | h
    · rw [ite_eq_right ((hI.capital s).holds_safe hb hs h)]
      split_ifs <;> linarith
    · have hu' : C.act lu s banker = risky :=
        (hB.two_u s).resolve_left ((hI.uninsured s).takes_risk hb hs h)
      have h2 : 0 < riskGain θ Rh Rs kK + μ s := by
        linarith [riskGain_anti (Rh := Rh) (Rs := Rs) hθ hkK]
      have hK' : C.act lK s banker = risky :=
        (hB.two_K s).resolve_left ((hI.capital s).takes_risk hb hs h2)
      simp [hu', hK']
  · exact le_of_eq (by rw [(hB.alike s hs).2])

theorem capital_paretoBetter (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < kStar θ Rh Rs) (hkK : kStar θ Rh Rs < kK) (hm : m < Rs)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hG : G.Nonempty) : C.ParetoBetter lK lG := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [hB.guaranteed s b hbG, hB.capital s b hbG]
      linarith [ret_capital_ge hB hI hb hθ (hkG.trans hkK) hm.le s]
    · exact le_of_eq ((hB.outside_G s b hbG).trans (hB.outside_K s b hbG).symm)
  · obtain ⟨s, hs, hgd⟩ := hgood
    obtain ⟨b, hbG⟩ := hG
    have hG' : C.act lG s banker = risky :=
      (hB.two_G s).resolve_left (hazard (hI.guaranteed s) hb hs hθ hkG)
    have hK' : C.act lK s banker ≠ risky := capital_deters (hI.capital s) hb hs hgd hθ hkK
    refine ⟨s, b, ?_⟩
    rw [hB.guaranteed s b hbG, hB.capital s b hbG, ite_eq_left hG', ite_eq_right hK']
    linarith

theorem guarantee_alone_not_justified
    (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < kStar θ Rh Rs) (hkK : kStar θ Rh Rs < kK) (hm : m < Rs)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hG : G.Nonempty) (hlK : lK ∈ C.feasible) :
    ¬ C.Justified lG :=
  fun hj => hj.2 lK hlK (superior_of_paretoBetter
    (capital_paretoBetter hB hI hb hθ hkG hkK hm hgood hG))

theorem package_paretoBetter (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ ≤ 1)
    (hkK : kK ≤ 1) (hm : m ≤ Rs)
    (hband : ∀ s, C.selfish s banker → riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ s)
    (hu : StrictMono u) (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) :
    C.ParetoBetter lK lu := by
  have hdep : ∀ s b, (if run s then u 1 else if imp s b then u c₁ else u c₂) ≤
      (if imp s b then u c₁ else u c₂) := by
    intro s b
    split_ifs
    · exact hu.monotone h1.le
    · exact hu.monotone (h1.le.trans h12)
    · exact le_rfl
    · exact le_rfl
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [hB.uninsured s b hbG, hB.capital s b hbG]
      linarith [hdep s b, ret_capital_ge_uninsured hB hI hb hθ hkK hm hband s]
    · exact le_of_eq (hB.outside_K s b hbG).symm
  · obtain ⟨s, hr⟩ := hrun
    obtain ⟨b, hbG⟩ := hG
    refine ⟨s, b, ?_⟩
    rw [hB.uninsured s b hbG, hB.capital s b hbG, ite_eq_left hr]
    have hlt : u 1 < (if imp s b then u c₁ else u c₂) := by
      split_ifs
      · exact hu h1
      · exact hu (h1.trans_le h12)
    linarith [ret_capital_ge_uninsured hB hI hb hθ hkK hm hband s]

theorem package (hB : BankSystem C G imp run banker safe risky base u c₁ c₂ Rs m lu lG lK)
    (hI : BankIncentives C banker safe risky θ Rh Rs kG kK μ lu lG lK) (hb : W.actor banker) (hθ : θ < 1)
    (hkG : kG < kStar θ Rh Rs) (hkK : kStar θ Rh Rs < kK) (hkK1 : kK ≤ 1) (hm : m < Rs)
    (hband : ∀ s, C.selfish s banker → riskGain θ Rh Rs kK + μ s < 0 ∨ 0 < riskGain θ Rh Rs 1 + μ s)
    (hgood : ∃ s, C.selfish s banker ∧ ¬ C.bad s banker) (hu : StrictMono u) (h1 : 1 < c₁) (h12 : c₁ ≤ c₂)
    (hrun : ∃ s, run s) (hG : G.Nonempty) (hlK : lK ∈ C.feasible) :
    C.Superior lK lu ∧ C.Superior lK lG ∧ ¬ C.Justified lu ∧ ¬ C.Justified lG := by
  have h1' := superior_of_paretoBetter
    (package_paretoBetter hB hI hb hθ.le hkK1 hm.le hband hu h1 h12 hrun hG)
  have h2' := superior_of_paretoBetter (capital_paretoBetter hB hI hb hθ hkG hkK hm hgood hG)
  exact ⟨h1', h2', fun hj => hj.2 lK hlK h1', fun hj => hj.2 lK hlK h2'⟩

structure Supervision (C : Contract W) (G : Finset W.Being) (lK lS : C.Law) (supervisor : W.Being) (κ Δ : ℝ)
    (caught : C.State → Prop) : Prop where
  supervised : ∀ s b, b ∈ G → C.welfare lS s b = C.welfare lK s b - κ + (if caught s then Δ else 0)
  outside : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lK s b
  capture : ∀ s, caught s → ¬ C.bad s supervisor

variable {lS : C.Law} {supervisor : W.Being} {κ Δ : ℝ} {caught : C.State → Prop}

theorem Supervision.expect_eq (h : Supervision C G lK lS supervisor κ Δ caught) {b : W.Being} (hb : b ∈ G) :
    Contract.expect C id lS b =
      Contract.expect C id lK b - κ * mass C + (∑ s ∈ C.states with caught s, C.prob s) * Δ := by
  rw [expect_id, expect_id]
  have e : ∀ s, C.prob s * C.welfare lS s b =
      C.prob s * C.welfare lK s b - κ * C.prob s + C.prob s * (if caught s then Δ else 0) := fun s => by
    rw [h.supervised s b hb]
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_prop]
  unfold mass
  ring

theorem Supervision.misses (h : Supervision C G lK lS supervisor κ Δ caught) (hsup : W.actor supervisor) :
    ∃ s, ¬ caught s := by
  obtain ⟨⟨s, hs⟩, -⟩ := C.bad_possible supervisor hsup
  exact ⟨s, fun hc => h.capture s hc hs⟩

theorem Supervision.capture_test (h : Supervision C G lK lS supervisor κ Δ caught) {b : W.Being} (hb : b ∈ G)
    (hΔ : 0 ≤ Δ) (hutil : Contract.expect C id lK b ≤ Contract.expect C id lS b) :
    κ * mass C ≤ Δ * (mass C - Contract.pBad C supervisor) := by
  rw [h.expect_eq hb] at hutil
  have hsub : ∑ s ∈ C.states with caught s, C.prob s ≤ ∑ s ∈ C.states with ¬ C.bad s supervisor, C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, h.capture s (Finset.mem_filter.1 hs).2⟩)
      (fun s _ _ => (C.prob_pos s).le)
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · supervisor) C.prob
  have hp : ∑ s ∈ C.states with ¬ C.bad s supervisor, C.prob s = mass C - Contract.pBad C supervisor := by
    unfold mass Contract.pBad
    linarith
  rw [hp] at hsub
  nlinarith

theorem Supervision.not_superior_of_miss (h : Supervision C G lK lS supervisor κ Δ caught) (hκ : 0 < κ)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hmiss : ¬ caught s₀)
    (hworst : ∀ s b, b ∈ G → C.welfare lK s₀ b₀ ≤ C.welfare lK s b) : ¬ C.Superior lS lK := by
  refine not_superior_of_floorOn (t := C.welfare lK s₀ b₀) h.outside (fun s b hb => hworst s b hb)
    ⟨s₀, b₀, hb₀, ?_⟩
  rw [h.supervised s₀ b₀ hb₀, ite_eq_right hmiss]
  linarith

theorem Supervision.not_rejected (h : Supervision C G lK lS supervisor κ Δ caught)
    (hgain : κ * mass C < (∑ s ∈ C.states with caught s, C.prob s) * Δ) (hG : G.Nonempty) :
    ¬ C.Superior lK lS := by
  have hle : ∀ b, Contract.expect C id lK b ≤ Contract.expect C id lS b := by
    intro b
    by_cases hb : b ∈ G
    · rw [h.expect_eq hb]
      linarith
    · exact le_of_eq (by simp only [Contract.expect, fun s => h.outside s b hb])
  obtain ⟨b, hb⟩ := hG
  exact not_superior_of_util hle ⟨b, by rw [h.expect_eq hb]; linarith⟩

theorem Supervision.open_choice (h : Supervision C G lK lS supervisor κ Δ caught) (hκ : 0 < κ)
    (hgain : κ * mass C < (∑ s ∈ C.states with caught s, C.prob s) * Δ) (hG : G.Nonempty)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hmiss : ¬ caught s₀)
    (hworst : ∀ s b, b ∈ G → C.welfare lK s₀ b₀ ≤ C.welfare lK s b) :
    ¬ C.Superior lS lK ∧ ¬ C.Superior lK lS :=
  ⟨h.not_superior_of_miss hκ hb₀ hmiss hworst, h.not_rejected hgain hG⟩

end HazardVeil

section Systemic

def Fails (K x : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | i + 1 => Fails K x i ∧ K (i + 1) < x i

theorem fails_all {K x : ℕ → ℝ} (h : ∀ i, K (i + 1) < x i) : ∀ i, Fails K x i
  | 0 => trivial
  | i + 1 => ⟨fails_all h i, h i⟩

theorem fails_contained {K x : ℕ → ℝ} (h0 : x 0 ≤ K 1) : ∀ i, ¬ Fails K x (i + 1)
  | 0 => fun h => absurd h.2 (not_lt.2 h0)
  | i + 1 => fun h => fails_contained h0 i h.1

open Classical in

theorem failures_count {K x : ℕ → ℝ} (n : ℕ) :
    ((∀ i, K (i + 1) < x i) → ((Finset.range (n + 1)).filter (Fails K x)).card = n + 1) ∧
      (x 0 ≤ K 1 → ((Finset.range (n + 1)).filter (Fails K x)).card = 1) := by
  refine ⟨fun h => ?_, fun h0 => ?_⟩
  · rw [Finset.filter_true_of_mem fun i _ => fails_all h i, Finset.card_range]
  · have : (Finset.range (n + 1)).filter (Fails K x) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hi⟩
        rcases i with _ | i
        · rfl
        · exact absurd hi (fails_contained h0 i)
      · rintro rfl
        exact ⟨by omega, trivial⟩
    rw [this, Finset.card_singleton]

theorem rescue_iff {β H x : ℝ} (hx : 0 < x) (hH : 0 < H) : β * x < H * x ^ 2 ↔ β / H < x := by
  rw [div_lt_iff₀ hH]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

def riskGainResolvable (θ Rh Rs d : ℝ) : ℝ := (1 - θ) * d - (Rs - θ * Rh)

theorem tbtf_captures {θ Rh Rs d k : ℝ} (hθ : θ ≤ 1) (hd : d ≤ 1 - k) :
    riskGainResolvable θ Rh Rs d ≤ riskGain θ Rh Rs k := by
  rw [riskGain_eq, putValue, riskGainResolvable]
  nlinarith

theorem resolvable_deterred_iff {θ Rh Rs d : ℝ} (hθ : θ < 1) :
    riskGainResolvable θ Rh Rs d < 0 ↔ d < 1 - kStar θ Rh Rs := by
  have h0 : 0 < 1 - θ := by linarith
  rw [riskGainResolvable, kStar, sub_sub_cancel, lt_div_iff₀ h0]
  constructor <;> intro h <;> linarith

noncomputable def capStar (γ p Δ H : ℝ) : ℝ := (γ - p * Δ) / (2 * p * H)

theorem capStar_best {γ p Δ H : ℝ} (hp : 0 < p) (hH : 0 < H) (x : ℝ) :
    γ * x - p * (Δ * x + H * x ^ 2) = γ * capStar γ p Δ H - p * (Δ * capStar γ p Δ H + H * capStar γ p Δ H ^ 2) -
      p * H * (x - capStar γ p Δ H) ^ 2 := by
  have hp' : p ≠ 0 := hp.ne'
  have hH' : H ≠ 0 := hH.ne'
  unfold capStar
  field_simp
  ring

theorem capStar_anti {γ p Δ Δ' H : ℝ} (hp : 0 < p) (hH : 0 < H) (hΔ : Δ ≤ Δ') :
    capStar γ p Δ' H ≤ capStar γ p Δ H := by
  unfold capStar
  have h2 : 0 < 2 * p * H := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  nlinarith

end Systemic

section SystemicVeil

open Classical

variable {W : World} {C : Contract W}

structure Resolution (C : Contract W) (l : C.Law) (s : C.State) (auth : W.Being) (rescue resolve : C.Action)
    (cR cF : ℝ) : Prop where
  pay_rescue : C.payoffIf l s auth rescue = -cR
  pay_resolve : C.payoffIf l s auth resolve = -cF

theorem rescued_regardless {l : C.Law} {s : C.State} {auth : W.Being} {rescue resolve : C.Action} {cR cF : ℝ}
    (h : Resolution C l s auth rescue resolve cR cF) (ha : W.actor auth) (hs : C.selfish s auth) (hc : cR < cF) :
    C.act l s auth ≠ resolve :=
  act_ne_of_lt ha hs (a' := rescue) (by rw [h.pay_rescue, h.pay_resolve]; linarith)

structure Systemic (C : Contract W) (G : Finset W.Being) (lB lC : C.Law) (fail : C.State → Prop) (g Rs L t : ℝ) :
    Prop where
  big : ∀ s b, b ∈ G → C.welfare lB s b = g + Rs - (if fail s then L else 0)
  capped : ∀ s b, b ∈ G → t ≤ C.welfare lC s b
  outside : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lB s b

variable {G : Finset W.Being} {lB lC : C.Law} {fail : C.State → Prop} {g Rs L t : ℝ}

theorem Systemic.mean (h : Systemic C G lB lC fail g Rs L t) {b : W.Being} (hb : b ∈ G) :
    ∑ s ∈ C.states, C.prob s * C.welfare lB s b =
      mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L := by
  have e : ∀ s, C.prob s * C.welfare lB s b = C.prob s * (g + Rs) - C.prob s * (if fail s then L else 0) :=
    fun s => by rw [h.big s b hb]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, sum_ite_prop, ← Finset.sum_mul]
  unfold mass
  ring

theorem mass_mul_le_of_floor {l : C.Law} {b : W.Being} {t : ℝ} (h : ∀ s, t ≤ C.welfare l s b) :
    mass C * t ≤ ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le

theorem Systemic.prefers (h : Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L ≤ mass C * t) : C.Prefers lC lB :=
  prefers_of_group h.outside fun _ hφ b hb =>
    expect_le_of_floor (fun s => h.capped s b hb) (by rw [h.mean hb]; exact hmean) hφ

theorem Systemic.superior (h : Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < mass C * t) (hG : G.Nonempty) :
    C.Superior lC lB := by
  refine superior_of_group h.outside (fun _ hφ b hb =>
    expect_le_of_floor (fun s => h.capped s b hb) (by rw [h.mean hb]; exact hmean.le) hφ) ?_
  obtain ⟨b, hb⟩ := hG
  refine ⟨b, hb, ?_⟩
  rw [expect_id, expect_id, h.mean hb]
  exact hmean.trans_le (mass_mul_le_of_floor fun s => h.capped s b hb)

theorem Systemic.too_concentrated (h : Systemic C G lB lC fail g Rs L t)
    (hmean : mass C * (g + Rs) - (∑ s ∈ C.states with fail s, C.prob s) * L < mass C * t) (hG : G.Nonempty)
    (hpow : C.LessConcentrated .economic lC lB) (hlC : lC ∈ C.feasible) :
    (∃ l' ∈ C.feasible, C.LessConcentrated .economic l' lB ∧ C.Superior l' lB) ∧ ¬ C.Justified lB :=
  ⟨⟨lC, hlC, hpow, h.superior hmean hG⟩, fun hj => hj.not_too_concentrated .economic
    ⟨lC, hlC, hpow, h.superior hmean hG⟩⟩

end SystemicVeil

section Money

noncomputable def bgLoss (b π πe : ℝ) : ℝ := π ^ 2 / 2 - b * (π - πe)

theorem discretion_best (b π πe : ℝ) : bgLoss b b πe ≤ bgLoss b π πe := by
  unfold bgLoss
  nlinarith [sq_nonneg (π - b)]

theorem discretion_equilibrium {b π : ℝ} (h : ∀ π', bgLoss b π π ≤ bgLoss b π' π) : π = b := by
  have h1 := h b
  unfold bgLoss at h1
  have h2 : (π - b) ^ 2 ≤ 0 := by nlinarith
  have h3 : (π - b) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)

theorem commitment_better {b : ℝ} (hb : b ≠ 0) : bgLoss b 0 0 < bgLoss b b b := by
  unfold bgLoss
  nlinarith [mul_self_pos.2 hb]

end Money

section MoneyVeil

open Classical

variable {W : World} {C : Contract W}

structure Monetary (C : Contract W) (G : Finset W.Being) (lD lI : C.Law) (base : W.Being → ℝ) (b : ℝ) : Prop where
  discretion : ∀ s x, x ∈ G → C.welfare lD s x = base x - bgLoss b b b
  independent : ∀ s x, x ∈ G → C.welfare lI s x = base x - bgLoss b 0 0
  outside : ∀ s x, x ∉ G → C.welfare lI s x = C.welfare lD s x

variable {G : Finset W.Being} {lD lI : C.Law} {base : W.Being → ℝ} {b : ℝ}

theorem Monetary.paretoBetter (h : Monetary C G lD lI base b) (hb : b ≠ 0) (hG : G.Nonempty) (s₀ : C.State) :
    C.ParetoBetter lI lD := by
  have hlt := commitment_better hb
  refine ⟨fun s x => ?_, ?_⟩
  · by_cases hx : x ∈ G
    · rw [h.discretion s x hx, h.independent s x hx]
      linarith
    · exact (h.outside s x hx).ge
  · obtain ⟨x, hx⟩ := hG
    refine ⟨s₀, x, ?_⟩
    rw [h.discretion s₀ x hx, h.independent s₀ x hx]
    linarith

theorem Monetary.superior (h : Monetary C G lD lI base b) (hb : b ≠ 0) (hG : G.Nonempty) (s₀ : C.State) :
    C.Superior lI lD :=
  superior_of_paretoBetter (h.paretoBetter hb hG s₀)

theorem discretion_inflates {l : C.Law} {s : C.State} {auth : W.Being} {stable inflate : C.Action} {πe : ℝ}
    (hp : C.payoffIf l s auth inflate - C.payoffIf l s auth stable = bgLoss b 0 πe - bgLoss b b πe)
    (hb : b ≠ 0) (ha : W.actor auth) (hs : C.selfish s auth) : C.act l s auth ≠ stable := by
  refine act_ne_of_lt ha hs (a' := inflate) ?_
  have : 0 < bgLoss b 0 πe - bgLoss b b πe := by
    unfold bgLoss
    nlinarith [mul_self_pos.2 hb]
  linarith

theorem follows_mandate {l : C.Law} {s : C.State} {auth : W.Being} {mandate : C.Action} (ha : W.actor auth)
    (hs : C.selfish s auth) (h : ∀ a, a ≠ mandate → C.payoffIf l s auth a < C.payoffIf l s auth mandate) :
    C.act l s auth = mandate := by
  by_contra hne
  exact act_ne_of_lt ha hs (h _ hne) rfl

end MoneyVeil

namespace Models

abbrev B := Fin 3

abbrev world : World where
  Being := B
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ h => by cases h
  animal_not_party := fun _ h => by cases h
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

theorem upto_univ (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (World.mem_upto world).2 (Nat.zero_le T)

open Classical in

noncomputable abbrev mk (S : Type) [Fintype S] (bad : S → B → Prop) (hsb : ∀ s, ∃ b, bad s b)
    (hsg : ∀ s, ∃ b, ¬ bad s b) (hbp : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b)
    (hbe : ∀ b b', ∑ _s ∈ Finset.univ.filter (bad · b), (1 : ℝ) = ∑ _s ∈ Finset.univ.filter (bad · b'), (1 : ℝ))
    (L : Type) (F : Set L) (w : L → S → B → ℝ) (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200)
    (A : Type) (act : L → S → B → A) (pay : L → S → B → A → ℝ) (mal : L → S → B → ℝ)
    (hmal : ∀ l s b, 0 ≤ mal l s b) (hmalg : ∀ l s b, ¬ bad s b → mal l s b = 0)
    (hpay : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) (pw : L → ℝ) (hpw : ∀ l, 0 ≤ pw l ∧ pw l ≤ 1) :
    Contract world :=
  Assemble.assemble L F
    { State := S, states := Finset.univ, bad := bad, some_bad := hsb,
      some_good := fun s => let ⟨b, hb⟩ := hsg s; ⟨b, trivial, hb⟩
      bad_possible := fun b _ => hbp b
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = {L} by ext x; simp, Finset.sum_singleton]
      animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    (.offset w 100 1000 (fun l s b => by linarith [(hw l s b).1]) (by norm_num) fun l s _ _ g _ => by
      have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
        Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
      have h2 : (g.card : ℝ) ≤ 3 := by
        have := Finset.card_le_univ g
        simp at this
        exact_mod_cast this
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      linarith)
    ⟨A, act, pay, mal, hmal, hmalg, hpay, fun _ _ => True, fun l s b _ _ a => hbr l s b a,
      fun b hb => Assemble.Veil.lt_two_mul_filter _ b hb _ fun _ => trivial⟩
    { Assemble.Institutions.basic (S := S) (F := F) with
      power := fun l _ d h => if d = .economic ∧ h = .inl 2 then pw l else 0
      power_nonneg := fun l _ d h => by
        split_ifs
        · exact (hpw l).1
        · exact le_rfl
      power_total := fun l _ d H => by
        by_cases hd : d = .economic
        · subst hd
          simp only [true_and]
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact (hpw l).2
          · norm_num
        · simp [hd] }

inductive DDLaw
  | autarky
  | uninsured
  | guaranteed
  deriving DecidableEq

def badDD (s b : Fin 3) : Prop := s = b

noncomputable def kOth (s b : Fin 3) : ℝ := if s = 0 then 2 else if s = b then 0 else 1

noncomputable def consDD : DDLaw → Fin 3 → B → ℝ
  | .autarky, s, b => if s = b then 1 else 5
  | .uninsured, s, b => if s = 0 then 1 else if s = b then 2 else 5 / 2
  | .guaranteed, s, b => if s = b then 2 else 5 / 2

def actDD : DDLaw → Fin 3 → B → Bool
  | .autarky, _, _ => true
  | .uninsured, s, b => decide (s = 0 ∨ s = b)
  | .guaranteed, s, b => decide (s = b)

noncomputable def payDD : DDLaw → Fin 3 → B → Bool → ℝ
  | .autarky, s, b, _ => consDD .autarky s b
  | .uninsured, s, b, a =>
      if a then early 3 2 (kOth s b + 1) else if s = b then 0 else late 3 5 2 (kOth s b)
  | .guaranteed, s, b, a => if a then 2 else if s = b then 0 else 5 / 2

theorem payDD_act (l : DDLaw) (s b : Fin 3) : payDD l s b (actDD l s b) = consDD l s b := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [payDD, actDD, consDD, kOth, early, late]

theorem payDD_le (l : DDLaw) (s b : Fin 3) (a : Bool) : payDD l s b a ≤ payDD l s b (actDD l s b) := by
  cases l <;> fin_cases s <;> fin_cases b <;> cases a <;> norm_num [payDD, actDD, consDD, kOth, early, late]

theorem consDD_bounds (l : DDLaw) (s b : Fin 3) : 1 ≤ consDD l s b ∧ consDD l s b ≤ 5 := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [consDD]

noncomputable abbrev ddC (u : ℝ → ℝ) (hu : Monotone u) (hu1 : -100 ≤ u 1) (hu5 : u 5 ≤ 200) (F : Set DDLaw) :
    Contract world :=
  mk (Fin 3) badDD (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, by unfold badDD; fin_cases s <;> decide⟩)
    (fun b => ⟨⟨b, rfl⟩, ⟨b + 1, by unfold badDD; fin_cases b <;> decide⟩⟩)
    (by
      intro b b'
      rw [Finset.sum_filter, Finset.sum_filter]
      fin_cases b <;> fin_cases b' <;> simp [badDD, Fin.sum_univ_three])
    DDLaw F (fun l s b => u (consDD l s b))
    (fun l s b => ⟨hu1.trans (hu (consDD_bounds l s b).1), (hu (consDD_bounds l s b).2).trans hu5⟩)
    Bool actDD (fun l s b a => u (payDD l s b a)) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    (fun l s b => by rw [payDD_act, add_zero]) (fun l s b a => hu (payDD_le l s b a))
    (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

section DD

variable {u : ℝ → ℝ} {hu : Monotone u} {hu1 : -100 ≤ u 1} {hu5 : u 5 ≤ 200} {F : Set DDLaw}

theorem dd_mass : mass (ddC u hu hu1 hu5 F) = 3 := by
  show ∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) = 3
  norm_num

open Classical in

theorem dd_liquidity : LiquidityShocks (ddC u hu hu1 hu5 F) Finset.univ (fun s b => s = b) (1 / 3) := by
  refine ⟨fun b _ => ?_⟩
  rw [dd_mass, Finset.sum_filter]
  fin_cases b <;> simp

open Classical in

theorem dd_pays_autarky : Pays (ddC u hu hu1 hu5 F) .autarky Finset.univ (fun s b => s = b) (u 1) (u 5) := by
  intro s b _
  fin_cases s <;> fin_cases b <;> simp [consDD]

open Classical in

theorem dd_pays_guaranteed :
    Pays (ddC u hu hu1 hu5 F) .guaranteed Finset.univ (fun s b => s = b) (u 2) (u (5 / 2)) := by
  intro s b _
  fin_cases s <;> fin_cases b <;> simp [consDD]

open Classical in

theorem dd_runRisk : RunRisk (ddC u hu hu1 hu5 F) Finset.univ (fun s b => s = b) (fun s => s = 0) .uninsured
    .guaranteed u 2 (5 / 2) := by
  refine ⟨fun s b _ hr => ?_, fun s b _ hr => ?_, dd_pays_guaranteed, fun s b hb => absurd (Finset.mem_univ b) hb⟩
  · fin_cases s <;> fin_cases b <;> simp_all [consDD]
  · fin_cases s <;> fin_cases b <;> simp_all [consDD]

theorem dd_run : (∀ b, (ddC u hu hu1 hu5 F).act .uninsured 0 b = true) ∧
    PatientChoice (ddC u hu hu1 hu5 F) .uninsured 0 1 true false u 3 5 2 (3 - 1) := by
  refine ⟨fun b => by fin_cases b <;> rfl, ⟨?_, ?_⟩⟩
  · show u (payDD .uninsured 0 1 true) = u (early 3 2 (3 - 1 + 1))
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 0 1 false) = u (late 3 5 2 (3 - 1))
    norm_num [payDD, kOth]

theorem dd_good : (ddC u hu hu1 hu5 F).act .uninsured 1 0 = false ∧ (ddC u hu hu1 hu5 F).act .uninsured 1 1 = true ∧
    PatientChoice (ddC u hu hu1 hu5 F) .uninsured 1 0 true false u 3 5 2 1 ∧
    ImpatientChoice (ddC u hu hu1 hu5 F) .uninsured 1 1 true false u 3 2 0 := by
  refine ⟨rfl, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show u (payDD .uninsured 1 0 true) = u (early 3 2 (1 + 1))
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 1 0 false) = u (late 3 5 2 1)
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 1 1 true) = u (early 3 2 (0 + 1))
    norm_num [payDD, kOth]
  · show u (payDD .uninsured 1 1 false) = u 0
    norm_num [payDD, kOth]

theorem dd_guaranteedChoice : GuaranteedChoice (ddC u hu hu1 hu5 F) .guaranteed 1 0 true false u 2 (5 / 2) :=
  ⟨rfl, by show u (payDD .guaranteed 1 0 false) = u (5 / 2); norm_num [payDD]⟩

end DD

noncomputable def uK (c : ℝ) : ℝ := min c ((c + 18) / 10)

theorem uK_strictMono : StrictMono uK := fun a b h => by
  unfold uK
  exact lt_min ((min_le_left _ _).trans_lt h) ((min_le_right _ _).trans_lt (by linarith))

theorem uK_vals : uK 1 = 1 ∧ uK 5 = 23 / 10 ∧ uK 2 = 2 ∧ uK (5 / 2) = 41 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [uK] <;> norm_num [min_def]

noncomputable abbrev ddK : Contract world :=
  ddC uK uK_strictMono.monotone (by rw [uK_vals.1]; norm_num) (by rw [uK_vals.2.1]; norm_num) Set.univ

theorem ddK_results : ddK.Justified .guaranteed ∧ ¬ ddK.Justified .autarky ∧ ¬ ddK.Justified .uninsured := by
  obtain ⟨h1, h5, h2, h52⟩ := uK_vals
  have hgain : (1 / 3 : ℝ) * uK 1 + (1 - 1 / 3) * uK 5 < 1 / 3 * uK 2 + (1 - 1 / 3) * uK (5 / 2) := by
    rw [h1, h5, h2, h52]
    norm_num
  have hsup : ddK.Superior .guaranteed .autarky :=
    bank_superior dd_liquidity dd_pays_autarky dd_pays_guaranteed
      (fun s b hb => absurd (Finset.mem_univ b) hb) uK_strictMono.monotone (by norm_num) (by norm_num)
      (by norm_num) hgain ⟨0, Finset.mem_univ _⟩ (0 : Fin 3)
  have hpb : ddK.ParetoBetter .guaranteed .uninsured :=
    dd_runRisk.paretoBetter uK_strictMono (by norm_num) (by norm_num) ⟨0, rfl⟩ ⟨0, Finset.mem_univ _⟩
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    autarky_not_justified dd_liquidity dd_pays_autarky dd_pays_guaranteed
      (fun s b hb => absurd (Finset.mem_univ b) hb) uK_strictMono.monotone (by norm_num) (by norm_num)
      (by norm_num) hgain ⟨0, Finset.mem_univ _⟩ (0 : Fin 3) (Set.mem_univ _),
    dd_runRisk.uninsured_not_justified uK_strictMono (by norm_num) (by norm_num) ⟨0, rfl⟩ ⟨0, Finset.mem_univ _⟩
      (Set.mem_univ _)⟩
  cases l'
  · exact fun h => Contract.not_prefers_of_superior h hsup.1
  · exact not_superior_of_le hpb.1
  · exact superior_irrefl _

theorem ddK_equilibria : ddK.act .uninsured 0 1 ≠ false ∧ ddK.act .uninsured 1 0 ≠ true := by
  refine ⟨selfish_runs trivial trivial dd_run.2 uK_strictMono (by norm_num) (by norm_num),
    selfish_waits trivial trivial dd_good.2.2.1 uK_strictMono (by norm_num) ?_⟩
  norm_num [late]

theorem ddId_autarky_justified :
    (ddC id monotone_id (by norm_num) (by norm_num) {.autarky, .guaranteed}).Justified .autarky := by
  refine ⟨by simp, fun l' hl' => ?_⟩
  rcases hl' with rfl | hl'
  · exact superior_irrefl _
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    refine not_superior_of_util (fun b => ?_) ⟨0, ?_⟩
    · fin_cases b <;> simp [Contract.expect, consDD, Fin.sum_univ_three] <;> norm_num
    · simp [Contract.expect, consDD, Fin.sum_univ_three]
      norm_num

inductive BLaw
  | uninsured
  | guarantee
  | capital
  | supervised
  deriving DecidableEq

def badB (s : Fin 6) (b : B) : Prop :=
  (s = 0 ∧ b = 0) ∨ (s = 1 ∧ b = 1) ∨ (s = 2 ∧ b = 2) ∨ (s = 3 ∧ b ≠ 2) ∨ (s = 4 ∧ b ≠ 0) ∨ (s = 5 ∧ b ≠ 1)

def looting (s : Fin 6) : Bool := decide (s = 2 ∨ s = 4 ∨ s = 5)

def caughtB (s : Fin 6) : Bool := decide (s = 2 ∨ s = 5)

noncomputable def kOf : BLaw → ℝ
  | .uninsured => 1
  | .guarantee => 0
  | .capital => 3 / 4
  | .supervised => 3 / 4

noncomputable def μB (s : Fin 6) : ℝ := if looting s then 1 else 0

noncomputable def gainB (l : BLaw) (s : Fin 6) : ℝ := riskGain (1 / 2) 3 (7 / 4) (kOf l) + μB s

def actB : BLaw → Fin 6 → B → Bool
  | .guarantee, _, _ => true
  | _, s, _ => looting s

noncomputable def wB : BLaw → Fin 6 → B → ℝ
  | .uninsured, s, _ => (if s = 0 then 1 else 2) + (if looting s then 3 / 2 else 7 / 4)
  | .guarantee, _, _ => 2 + 3 / 2
  | .capital, s, _ => 2 + (if looting s then 3 / 2 else 7 / 4)
  | .supervised, s, _ => 2 + (if looting s then 3 / 2 else 7 / 4) - 1 / 16 + (if caughtB s then 1 / 4 else 0)

noncomputable def malB (_ : BLaw) (s : Fin 6) (b : B) : ℝ := if b = 2 ∧ looting s = true then 1 else 0

noncomputable def payB (l : BLaw) (s : Fin 6) (b : B) (a : Bool) : ℝ :=
  wB l s b + malB l s b + (if b = 2 then (if a then gainB l s else 0) - (if actB l s b then gainB l s else 0) else 0)

theorem payB_act (l : BLaw) (s : Fin 6) (b : B) : payB l s b (actB l s b) = wB l s b + malB l s b := by
  simp [payB]

theorem payB_le (l : BLaw) (s : Fin 6) (b : B) (a : Bool) : payB l s b a ≤ payB l s b (actB l s b) := by
  unfold payB
  by_cases hb : b = 2
  · subst hb
    cases l <;> fin_cases s <;> cases a <;>
      norm_num [gainB, riskGain, ownRisky, ownSafe, kOf, μB, looting, actB]
  · simp [hb]

theorem wB_bounds (l : BLaw) (s : Fin 6) (b : B) : -100 ≤ wB l s b ∧ wB l s b ≤ 200 := by
  cases l <;> fin_cases s <;> norm_num [wB, looting, caughtB]

noncomputable abbrev bankC (F : Set BLaw) : Contract world :=
  mk (Fin 6) badB
    (fun s => ⟨![0, 1, 2, 0, 1, 0] s, by fin_cases s <;> unfold badB <;> decide⟩)
    (fun s => ⟨![1, 0, 0, 2, 0, 1] s, by fin_cases s <;> unfold badB <;> decide⟩)
    (fun b => ⟨⟨![(0 : Fin 6), 1, 2] b, by fin_cases b <;> unfold badB <;> decide⟩,
      ⟨![(1 : Fin 6), 0, 0] b, by fin_cases b <;> unfold badB <;> decide⟩⟩)
    (by
      intro b b'
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_six, Fin.sum_univ_six]
      fin_cases b <;> fin_cases b' <;> simp [badB])
    BLaw F wB wB_bounds Bool actB payB malB
    (fun _ _ _ => by unfold malB; split_ifs <;> norm_num)
    (fun _ s b h => by
      unfold malB
      split_ifs with h'
      · exact absurd (by obtain ⟨rfl, h2⟩ := h'; fin_cases s <;> simp_all [badB, looting]) h
      · rfl)
    payB_act payB_le (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

section BK

variable {F : Set BLaw}

theorem bk_mass : mass (bankC F) = 6 := by
  show ∑ _s ∈ (Finset.univ : Finset (Fin 6)), (1 : ℝ) = 6
  norm_num

open Classical in

theorem bk_system : BankSystem (bankC F) Finset.univ (fun _ _ => False) (fun s => s = 0) 2 false true
    (fun _ => 0) id 2 2 (7 / 4) (3 / 2) .uninsured .guarantee .capital := by
  refine ⟨fun s b _ => ?_, fun s b _ => ?_, fun s b _ => ?_, fun s b hb => absurd (Finset.mem_univ b) hb,
    fun s b hb => absurd (Finset.mem_univ b) hb, fun s => Or.symm (Bool.eq_false_or_eq_true _),
    fun s => Or.symm (Bool.eq_false_or_eq_true _), fun s => Or.symm (Bool.eq_false_or_eq_true _),
    fun s h => absurd trivial h⟩ <;>
    fin_cases s <;> simp [wB, actB, looting]

theorem bk_incentives :
    BankIncentives (bankC F) 2 false true (1 / 2) 3 (7 / 4) 0 (3 / 4) μB .uninsured .guarantee .capital := by
  have hn : ∀ s, 0 ≤ μB s := fun s => by unfold μB; split_ifs <;> norm_num
  have hg : ∀ s, ¬ badB s 2 → μB s = 0 := fun s h => by
    fin_cases s <;> simp_all [μB, badB, looting]
  refine ⟨fun s => ⟨?_, hn s, hg s⟩, fun s => ⟨?_, hn s, hg s⟩, fun s => ⟨?_, hn s, hg s⟩⟩ <;>
    show payB _ s 2 true - payB _ s 2 false = _ <;> simp [payB, gainB, kOf]

open Classical in

theorem bk_supervision : Supervision (bankC F) Finset.univ .capital .supervised 1 (1 / 16) (1 / 4)
    (fun s => caughtB s = true) :=
  ⟨fun s b _ => by simp [wB], fun s b hb => absurd (Finset.mem_univ b) hb,
    fun s hc => by fin_cases s <;> simp_all [caughtB, badB]⟩

theorem bk_kStar : kStar (1 / 2) 3 (7 / 4) = 1 / 2 := by norm_num [kStar]

theorem bk_pareto : (bankC F).ParetoBetter .capital .uninsured ∧ (bankC F).ParetoBetter .capital .guarantee := by
  have hband : ∀ s, (bankC F).selfish s 2 →
      riskGain (1 / 2) 3 (7 / 4) (3 / 4) + μB s < 0 ∨ 0 < riskGain (1 / 2) 3 (7 / 4) 1 + μB s := by
    intro s _
    fin_cases s <;> norm_num [riskGain, ownRisky, ownSafe, μB, looting]
  refine ⟨package_paretoBetter bk_system bk_incentives trivial (by norm_num) (by norm_num) (by norm_num) hband
      strictMono_id (by norm_num) le_rfl ⟨0, rfl⟩ ⟨0, Finset.mem_univ _⟩,
    capital_paretoBetter bk_system bk_incentives trivial (by norm_num) (by rw [bk_kStar]; norm_num)
      (by rw [bk_kStar]; norm_num) (by norm_num) ⟨0, trivial, by show ¬ badB 0 2; unfold badB; decide⟩
      ⟨0, Finset.mem_univ _⟩⟩

theorem bk_package : (bankC {.uninsured, .guarantee, .capital}).Justified .capital ∧
    ¬ (bankC {.uninsured, .guarantee, .capital}).Justified .uninsured ∧
    ¬ (bankC {.uninsured, .guarantee, .capital}).Justified .guarantee := by
  obtain ⟨hu, hg⟩ := bk_pareto (F := {.uninsured, .guarantee, .capital})
  refine ⟨⟨by simp, fun l' hl' => ?_⟩, fun hj => hj.2 .capital (by simp) (superior_of_paretoBetter hu),
    fun hj => hj.2 .capital (by simp) (superior_of_paretoBetter hg)⟩
  rcases hl' with rfl | rfl | hl'
  · exact not_superior_of_le hu.1
  · exact not_superior_of_le hg.1
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact superior_irrefl _

theorem bk_expect (l : BLaw) (b : B) : Contract.expect (bankC F) id l b = ∑ s : Fin 6, wB l s b := by
  simp [Contract.expect]

open Classical in

theorem bk_supervision_open : (bankC Set.univ).Justified .capital ∧ (bankC Set.univ).Justified .supervised ∧
    ¬ (bankC Set.univ).Justified .uninsured ∧ ¬ (bankC Set.univ).Justified .guarantee := by
  obtain ⟨hu, hg⟩ := bk_pareto (F := Set.univ)
  have hopen := (bk_supervision (F := Set.univ)).open_choice (by norm_num)
    (by rw [bk_mass, Finset.sum_filter, Fin.sum_univ_six]; norm_num [caughtB]) ⟨0, Finset.mem_univ _⟩
    (Finset.mem_univ 0) (s₀ := 4) (by simp [caughtB])
    (fun s b _ => by fin_cases s <;> simp [wB, looting] <;> norm_num)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    fun hj => hj.2 .capital (Set.mem_univ _) (superior_of_paretoBetter hu),
    fun hj => hj.2 .capital (Set.mem_univ _) (superior_of_paretoBetter hg)⟩
  · cases l'
    · exact not_superior_of_le hu.1
    · exact not_superior_of_le hg.1
    · exact superior_irrefl _
    · exact hopen.1
  · cases l'
    · refine not_superior_of_util (fun b => ?_) ⟨0, ?_⟩ <;>
        (try fin_cases b) <;> simp only [bk_expect, Fin.sum_univ_six, wB, looting, caughtB] <;> norm_num
    · refine not_superior_of_util (fun b => ?_) ⟨0, ?_⟩ <;>
        (try fin_cases b) <;> simp only [bk_expect, Fin.sum_univ_six, wB, looting, caughtB] <;> norm_num
    · exact hopen.2
    · exact superior_irrefl _

end BK

inductive SLaw
  | big
  | capped
  | discretion
  | independent
  deriving DecidableEq

noncomputable def wS : SLaw → Fin 3 → B → ℝ
  | .big, s, _ => 1 / 2 + 2 - (if s = 0 then 3 else 0)
  | .capped, _, _ => 2
  | .discretion, _, _ => 2 - bgLoss 1 1 1
  | .independent, _, _ => 2 - bgLoss 1 0 0

def actS : SLaw → Fin 3 → B → Bool
  | .big, _, b => decide (b = 1)
  | .discretion, _, b => decide (b = 0)
  | _, _, _ => false

noncomputable def payS : SLaw → Fin 3 → B → Bool → ℝ
  | .big, s, b, a => if s = 0 ∧ b = 1 then (if a then -1 / 2 else -1) else wS .big s b
  | .capped, s, b, _ => wS .capped s b
  | .discretion, s, b, a => if b = 0 then wS .discretion s b + (if a then 0 else -1 / 2) else wS .discretion s b
  | .independent, s, b, a => if b = 0 then wS .independent s b + (if a then -1 else 0) else wS .independent s b

theorem payS_act (l : SLaw) (s b : Fin 3) : payS l s b (actS l s b) = wS l s b + 0 := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [payS, actS, wS, bgLoss]

theorem payS_le (l : SLaw) (s b : Fin 3) (a : Bool) : payS l s b a ≤ payS l s b (actS l s b) := by
  cases l <;> fin_cases s <;> fin_cases b <;> cases a <;> norm_num [payS, actS, wS, bgLoss]

theorem wS_bounds (l : SLaw) (s b : Fin 3) : -100 ≤ wS l s b ∧ wS l s b ≤ 200 := by
  cases l <;> fin_cases s <;> norm_num [wS, bgLoss]

noncomputable def pwS : SLaw → ℝ
  | .big => 1 / 2
  | _ => 1 / 4

noncomputable abbrev sysC (F : Set SLaw) : Contract world :=
  mk (Fin 3) badDD (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, by unfold badDD; fin_cases s <;> decide⟩)
    (fun b => ⟨⟨b, rfl⟩, ⟨b + 1, by unfold badDD; fin_cases b <;> decide⟩⟩)
    (by
      intro b b'
      rw [Finset.sum_filter, Finset.sum_filter]
      fin_cases b <;> fin_cases b' <;> simp [badDD, Fin.sum_univ_three])
    SLaw F wS wS_bounds Bool actS payS (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl)
    payS_act payS_le pwS (fun l => by cases l <;> norm_num [pwS])

section SY

variable {F : Set SLaw}

theorem sy_mass : mass (sysC F) = 3 := by
  show ∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) = 3
  norm_num

open Classical in

theorem sy_systemic : Systemic (sysC F) Finset.univ .big .capped (fun s => s = 0) (1 / 2) 2 3 2 :=
  ⟨fun s b _ => by fin_cases s <;> simp [wS], fun s b _ => le_rfl, fun s b hb => absurd (Finset.mem_univ b) hb⟩

theorem sy_lessConcentrated : (sysC F).LessConcentrated .economic .capped .big := by
  refine ⟨fun s h => ?_, ⟨0, .inl 2, ?_⟩⟩
  · dsimp only
    split_ifs <;> norm_num [pwS]
  · dsimp only
    norm_num [pwS]

open Classical in

theorem sy_big_not_justified : ¬ (sysC Set.univ).Justified .big := by
  refine (sy_systemic.too_concentrated ?_ ⟨0, Finset.mem_univ _⟩ sy_lessConcentrated (Set.mem_univ _)).2
  rw [sy_mass, Finset.sum_filter]
  norm_num [Fin.sum_univ_three]

theorem sy_resolution : Resolution (sysC F) .big 0 1 true false (1 / 2) 1 ∧ (sysC F).act .big 0 1 ≠ false := by
  have h : Resolution (sysC F) .big 0 1 true false (1 / 2) 1 := ⟨by norm_num [payS], by norm_num [payS]⟩
  exact ⟨h, rescued_regardless h trivial trivial (by norm_num)⟩

theorem sy_monetary : Monetary (sysC F) Finset.univ .discretion .independent (fun _ => 2) 1 ∧
    (sysC F).Superior .independent .discretion := by
  have h : Monetary (sysC F) Finset.univ .discretion .independent (fun _ => 2) 1 :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun s b hb => absurd (Finset.mem_univ b) hb⟩
  exact ⟨h, h.superior one_ne_zero ⟨0, Finset.mem_univ _⟩ (0 : Fin 3)⟩

theorem sy_authority :
    ((sysC F).payoffIf .discretion 1 0 true - (sysC F).payoffIf .discretion 1 0 false = bgLoss 1 0 1 - bgLoss 1 1 1) ∧
      (∀ a, a ≠ false → (sysC F).payoffIf .independent 1 0 a < (sysC F).payoffIf .independent 1 0 false) ∧
      (sysC F).act .discretion 1 0 ≠ false ∧ (sysC F).act .independent 1 0 = false := by
  have h1 : (sysC F).payoffIf .discretion 1 0 true - (sysC F).payoffIf .discretion 1 0 false =
      bgLoss 1 0 1 - bgLoss 1 1 1 := by norm_num [payS, wS, bgLoss]
  have h2 : ∀ a, a ≠ false → (sysC F).payoffIf .independent 1 0 a < (sysC F).payoffIf .independent 1 0 false := by
    intro a ha
    cases a
    · exact absurd rfl ha
    · norm_num [payS, wS, bgLoss]
  exact ⟨h1, h2, discretion_inflates h1 one_ne_zero trivial trivial, follows_mandate trivial trivial h2⟩

end SY

end Models

end Lex.Finance
