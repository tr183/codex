import Lex.CriminalGeneral
import Lex.Courts
import Lex.GeneralTheorems

open Finset Filter Topology

namespace Lex.CriminalProcedure

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter)
open DueProcess (Trial)

variable {W : World} {C : Contract W}

section Compounding

noncomputable def cum (e : ℝ) (n : ℕ) : ℝ := 1 - (1 - e) ^ n

variable {e : ℝ}

theorem cum_zero (e : ℝ) : cum e 0 = 0 := by simp [cum]

theorem cum_one (e : ℝ) : cum e 1 = e := by simp [cum]

theorem cum_succ (e : ℝ) (n : ℕ) : cum e (n + 1) = cum e n + e * (1 - e) ^ n := by
  simp only [cum, pow_succ]
  ring

theorem cum_lt_succ (h0 : 0 < e) (h1 : e < 1) (n : ℕ) : cum e n < cum e (n + 1) := by
  rw [cum_succ]
  have := pow_pos (sub_pos.2 h1) n
  nlinarith

theorem cum_strictMono (h0 : 0 < e) (h1 : e < 1) : StrictMono (cum e) :=
  strictMono_nat_of_lt_succ (cum_lt_succ h0 h1)

theorem lt_cum (h0 : 0 < e) (h1 : e < 1) {n : ℕ} (hn : 2 ≤ n) : e < cum e n := by
  calc e = cum e 1 := (cum_one e).symm
    _ < cum e n := cum_strictMono h0 h1 (show 1 < n by omega)

theorem cum_lt_one (h1 : e < 1) (n : ℕ) : cum e n < 1 := by
  have := pow_pos (sub_pos.2 h1) n
  simp only [cum]
  linarith

theorem cum_tendsto (h0 : 0 < e) (h1 : e ≤ 1) : Tendsto (cum e) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 - e) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  show Tendsto (fun n : ℕ => 1 - (1 - e) ^ n) atTop (𝓝 1)
  simpa using this

theorem cum_eventually_gt (h0 : 0 < e) (h1 : e ≤ 1) {α : ℝ} (hα : α < 1) : ∀ᶠ n in atTop, α < cum e n :=
  (cum_tendsto h0 h1).eventually (lt_mem_nhds hα)

end Compounding

section Prosecutor

noncomputable def retryValue (e B c : ℝ) (n : ℕ) : ℝ :=
  B * cum e n - c * ∑ k ∈ Finset.range n, (1 - e) ^ k

variable {e B c : ℝ}

theorem retryValue_succ (n : ℕ) :
    retryValue e B c (n + 1) - retryValue e B c n = (1 - e) ^ n * (e * B - c) := by
  simp only [retryValue, cum_succ, Finset.sum_range_succ]
  ring

theorem retry_more_iff (h1 : e < 1) (n : ℕ) :
    retryValue e B c n < retryValue e B c (n + 1) ↔ c < e * B := by
  rw [← sub_pos, retryValue_succ, mul_pos_iff_of_pos_left (pow_pos (sub_pos.2 h1) n), sub_pos]

theorem relitigate_more_iff (h1 : e < 1) (n : ℕ) :
    retryValue e B c n < retryValue e B c (n + 1) ↔ retryValue e B c 0 < retryValue e B c 1 := by
  rw [retry_more_iff h1, retry_more_iff h1]

end Prosecutor

section Records

noncomputable def lrRec (g e : ℝ) (k : ℕ) : ℝ := g / e * ((1 - g) / (1 - e)) ^ k

noncomputable def postOf (π lr : ℝ) : ℝ := π * lr / (π * lr + (1 - π))

variable {g e π : ℝ}

theorem lrRec_zero (g e : ℝ) : lrRec g e 0 = g / e := by simp [lrRec]

theorem lrRec_strictAnti (he : 0 < e) (hg : e < g) (hg1 : g < 1) : StrictAnti (lrRec g e) := by
  have he1 : 0 < 1 - e := by linarith
  have hr0 : 0 < (1 - g) / (1 - e) := div_pos (by linarith) he1
  have hr1 : (1 - g) / (1 - e) < 1 := (div_lt_one he1).2 (by linarith)
  have hge : 0 < g / e := div_pos (by linarith) he
  refine strictAnti_nat_of_succ_lt fun k => ?_
  simp only [lrRec, pow_succ]
  have hp := pow_pos hr0 k
  have := mul_lt_mul_of_pos_left hr1 (mul_pos hge hp)
  nlinarith

theorem lrRec_tendsto (hg : e < g) (hg1 : g ≤ 1) : Tendsto (lrRec g e) atTop (𝓝 0) := by
  have he1 : 0 < 1 - e := by linarith
  have hr0 : 0 ≤ (1 - g) / (1 - e) := div_nonneg (by linarith) he1.le
  have hr1 : (1 - g) / (1 - e) < 1 := (div_lt_one he1).2 (by linarith)
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (g / e)
  show Tendsto (fun k : ℕ => g / e * ((1 - g) / (1 - e)) ^ k) atTop (𝓝 0)
  simpa using this

theorem postOf_strictMono (hπ0 : 0 < π) (hπ1 : π < 1) : StrictMonoOn (postOf π) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [postOf]
  have h1 : 0 < π * x + (1 - π) := by nlinarith
  have h2 : 0 < π * y + (1 - π) := by nlinarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_pos hπ0 (sub_pos.2 hπ1)]

theorem postOf_tendsto_zero (hπ1 : π < 1) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => postOf π (f k)) atTop (𝓝 0) := by
  have hn : Tendsto (fun k => π * f k) atTop (𝓝 0) := by simpa using hf.const_mul π
  have hd : Tendsto (fun k => π * f k + (1 - π)) atTop (𝓝 (1 - π)) := by
    simpa using hn.add_const (1 - π)
  have := hn.div hd (by linarith)
  rw [zero_div] at this
  exact this

theorem postRec_eventually_lt (hg : e < g) (hg1 : g ≤ 1) (hπ1 : π < 1) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k in atTop, postOf π (lrRec g e k) < t :=
  (postOf_tendsto_zero hπ1 (lrRec_tendsto hg hg1)).eventually (gt_mem_nhds ht)

theorem postRec_lt_succ (he : 0 < e) (hg : e < g) (hg1 : g < 1) (hπ0 : 0 < π) (hπ1 : π < 1) (k : ℕ) :
    postOf π (lrRec g e (k + 1)) < postOf π (lrRec g e k) := by
  have hr : ∀ j, 0 ≤ lrRec g e j := fun j =>
    mul_nonneg (div_nonneg (by linarith) he.le) (pow_nonneg (div_nonneg (by linarith) (by linarith)) j)
  exact postOf_strictMono hπ0 hπ1 (hr _) (hr _) (lrRec_strictAnti he hg hg1 (Nat.lt_succ_self k))

end Records

section Veil

variable {E : Type} [DecidableEq E] (T : Trial C E)

theorem retry_not_justified (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {retried : E}
    (he : retried ∈ r) (hp : 0 < T.pG retried + T.pI retried) (hlt : T.post retried < T.tOf id) :
    ¬ C.Justified (T.law r) :=
  T.not_justified_of_post_lt hS h₂ he hp hlt

end Veil

section ModelDJ

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

def recG (x : Fin 9) : Fin 3 := if x.val < 6 then 0 else if x.val < 8 then 1 else 2

def recI (x : Fin 9) : Fin 3 := if x.val < 3 then 0 else if x.val < 5 then 1 else 2

def djEv (s : Fin 3 × Fin 9) : Fin 3 := if s.1 = 0 then recG s.2 else recI s.2

noncomputable def djW (pen harm wA : ℝ) (r : Finset (Fin 3)) (s : Fin 3 × Fin 9) (b : Fin 3) : ℝ :=
  if b = 0 then wA - (if djEv s ∈ r then pen else 0)
  else if b = 1 then -(if s.1 = 0 ∧ djEv s ∉ r then harm else 0) else 0

noncomputable abbrev djC (pen harm wA : ℝ) : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) (Fin 9) (Finset (Fin 3)) Unit (djW pen harm wA)
    (fun _ _ _ => ()) (fun _ _ => True)

noncomputable def djT (pen harm wA : ℝ) (hp : 0 < pen) (hh : 0 < harm) :
    Trial (djC (kd := kd) (hna := hna) pen harm wA) (Fin 3) where
  ev := djEv
  accused := 0
  victim := 1
  accused_actor := trivial
  accused_ne_victim := show (0 : Fin 3) ≠ 1 by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := wA
  pen := pen
  wV := 0
  harm := harm
  pen_pos := hp
  harm_pos := hh
  welfare_accused r s := by
    show djW pen harm wA r s 0 = _
    simp [djW]
  welfare_victim r s := by
    show djW pen harm wA r s 1 = _
    by_cases h1 : s.1 = 0 <;> by_cases h2 : djEv s ∈ r <;>
      simp [djW, h1, h2, Worlds.badJ, eq_comm]
  welfare_other r s b h0 h1 := by
    show djW pen harm wA r s b = djW pen harm wA ∅ s b
    fin_cases b <;> simp_all [djW]

variable {pen harm wA : ℝ} {hp : 0 < pen} {hh : 0 < harm}

theorem dj_badMinority : BadMinority (djC (kd := kd) (hna := hna) pen harm wA) :=
  Worlds.mk3_badMinority _ _ _

theorem djT_pG (e : Fin 3) : (djT (kd := kd) (hna := hna) pen harm wA hp hh).pG e =
    if e = 0 then 6 else if e = 1 then 2 else 1 := by
  fin_cases e <;>
    simp [Trial.pG, djT, Fintype.sum_prod_type, Fin.sum_univ_succ, djEv, recG, recI, Worlds.badJ] <;>
    norm_cast

theorem djT_pI (e : Fin 3) : (djT (kd := kd) (hna := hna) pen harm wA hp hh).pI e =
    if e = 0 then 6 else if e = 1 then 4 else 8 := by
  fin_cases e <;>
    simp [Trial.pI, djT, Fintype.sum_prod_type, Fin.sum_univ_succ, djEv, recG, recI, Worlds.badJ] <;>
    norm_cast

theorem djT_cost₁ : (djT (kd := kd) (hna := hna) pen harm wA hp hh).cost₁ id = pen := by
  simp [Trial.cost₁, djT]

theorem djT_cost₂ : (djT (kd := kd) (hna := hna) pen harm wA hp hh).cost₂ id = harm - pen := by
  simp [Trial.cost₂, Trial.cost₁, djT]

theorem djT_net (e : Fin 3) : (djT (kd := kd) (hna := hna) pen harm wA hp hh).net id e =
    (harm - pen) * (if e = 0 then 6 else if e = 1 then 2 else 1) -
      pen * (if e = 0 then 6 else if e = 1 then 4 else 8) := by
  rw [Trial.net, djT_cost₁, djT_cost₂, djT_pG, djT_pI]

theorem djT_post : (djT (kd := kd) (hna := hna) pen harm wA hp hh).post 0 = 1 / 2 ∧
    (djT (kd := kd) (hna := hna) pen harm wA hp hh).post 1 = 1 / 3 ∧
    (djT (kd := kd) (hna := hna) pen harm wA hp hh).post 2 = 1 / 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Trial.post, djT_pG, djT_pI] <;> norm_num

noncomputable abbrev dj1 := djT (kd := kd) (hna := hna) 2 5 (-3) (by norm_num) (by norm_num)

theorem dj1_severe : (dj1 (kd := kd) (hna := hna)).Severe := ⟨by norm_num [djT], by norm_num [djT]⟩

theorem dj1_tOf : (dj1 (kd := kd) (hna := hna)).tOf id = 2 / 5 := by
  rw [Trial.tOf, djT_cost₁, djT_cost₂]
  norm_num

theorem dj1_thr : (dj1 (kd := kd) (hna := hna)).thr id = {0} := by
  ext e
  fin_cases e <;> simp [Trial.thr, djT_net] <;> norm_num

theorem dj1_one_trial_justified : (djC (kd := kd) (hna := hna) 2 5 (-3)).Justified ({0} : Finset (Fin 3)) := by
  have h := (dj1 (kd := kd) (hna := hna)).threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id
    (fun e => by fin_cases e <;> rw [djT_net] <;> norm_num)
  rw [dj1_thr] at h
  exact h

theorem dj1_retry_not_justified :
    ¬ (djC (kd := kd) (hna := hna) 2 5 (-3)).Justified ({0, 1} : Finset (Fin 3)) := by
  refine retry_not_justified (dj1 (kd := kd) (hna := hna)) dj1_severe ?_ (retried := 1) (by simp) ?_ ?_
  · rw [djT_cost₂]; norm_num
  · rw [djT_pG, djT_pI]; norm_num
  · rw [dj1_tOf, djT_post.2.1]; norm_num

theorem doubleJeopardy_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (T : Trial C (Fin 3)), BadMinority C ∧ T.Severe ∧
      C.Justified (T.law {0}) ∧ ¬ C.Justified (T.law {0, 1}) ∧ T.post 1 < T.post 0 :=
  ⟨_, dj1, dj_badMinority, dj1_severe, dj1_one_trial_justified, dj1_retry_not_justified,
    by rw [djT_post.1, djT_post.2.1]; norm_num⟩

noncomputable abbrev dj2 := djT (kd := kd) (hna := hna) 2 10 (-8) (by norm_num) (by norm_num)

theorem dj2_severe : (dj2 (kd := kd) (hna := hna)).Severe := ⟨by norm_num [djT], by norm_num [djT]⟩

theorem dj2_thr : (dj2 (kd := kd) (hna := hna)).thr id = {0, 1} := by
  ext e
  fin_cases e <;> simp [Trial.thr, djT_net] <;> norm_num

theorem retrial_bar_needs_margin :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (T : Trial C (Fin 3)), BadMinority C ∧ T.Severe ∧
      C.Justified (T.law {0, 1}) ∧ ¬ C.Justified (T.law {0, 1, 2}) := by
  refine ⟨_, dj2 (kd := kd) (hna := hna), dj_badMinority, dj2_severe, ?_, fun hj => ?_⟩
  · have h := (dj2 (kd := kd) (hna := hna)).threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id
      (fun e => by fin_cases e <;> rw [djT_net] <;> norm_num)
    rw [dj2_thr] at h
    exact h
  · have := (dj2 (kd := kd) (hna := hna)).floor dj2_severe hj (e := 2) (by simp)
    rw [djT_net] at this
    norm_num at this

end ModelDJ

section Reopening

noncomputable def reopenGain (p c₁ c₂ h : ℝ) : ℝ := p * c₂ - (1 - p) * c₁ - h

noncomputable def reopenThr (c₁ c₂ h : ℝ) : ℝ := (c₁ + h) / (c₁ + c₂)

variable {p c₁ c₂ h : ℝ}

theorem reopen_iff (hc : 0 < c₁ + c₂) : 0 < reopenGain p c₁ c₂ h ↔ reopenThr c₁ c₂ h < p := by
  rw [reopenThr, div_lt_iff₀ hc, reopenGain]
  constructor <;> intro hh <;> linarith

theorem reopenThr_zero (c₁ c₂ : ℝ) : reopenThr c₁ c₂ 0 = c₁ / (c₁ + c₂) := by simp [reopenThr]

theorem tStar_lt_reopenThr (hc : 0 < c₁ + c₂) (hh : 0 < h) : c₁ / (c₁ + c₂) < reopenThr c₁ c₂ h := by
  rw [reopenThr]
  exact div_lt_div_of_pos_right (by linarith) hc

theorem reopenThr_anti_harm {c₂' : ℝ} (hc : 0 < c₁ + c₂) (hpos : 0 < c₁ + h) (hlt : c₂ < c₂') :
    reopenThr c₁ c₂' h < reopenThr c₁ c₂ h := by
  rw [reopenThr, reopenThr]
  exact div_lt_div_of_pos_left hpos hc (by linarith)

theorem reopen_never (hc₁ : 0 ≤ c₁) (hp1 : p ≤ 1) (hhc : c₂ ≤ h) (hc₂ : 0 ≤ c₂) :
    reopenGain p c₁ c₂ h ≤ 0 := by
  unfold reopenGain
  nlinarith

theorem setAside_iff (hc : 0 < c₁ + c₂) : 0 < (1 - p) * c₁ - p * c₂ ↔ p < c₁ / (c₁ + c₂) := by
  rw [← Chooser.lt_ratio_iff hc]
  constructor <;> intro h <;> linarith

theorem reopen_asymmetric (hc : 0 < c₁ + c₂) (hh : 0 < h) :
    (0 < (1 - p) * c₁ - p * c₂ ↔ p < c₁ / (c₁ + c₂)) ∧
      (0 < reopenGain p c₁ c₂ h ↔ reopenThr c₁ c₂ h < p) ∧ c₁ / (c₁ + c₂) < reopenThr c₁ c₂ h :=
  ⟨setAside_iff hc, reopen_iff hc, tStar_lt_reopenThr hc hh⟩

end Reopening

section ReopenVeil

variable {E : Type} [DecidableEq E] (T : Trial C E)

theorem keep_conviction_not_justified (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {record : E}
    (he : record ∈ r) (hp : 0 < T.pG record + T.pI record) (hlt : T.post record < T.tOf id) :
    ¬ C.Justified (T.law r) :=
  T.not_justified_of_post_lt hS h₂ he hp hlt

end ReopenVeil

section Prosecution

noncomputable def lossChecked (p m k D κ : ℝ) : ℝ := p * (1 - m * k) * D + κ

variable {p m k D κ S : ℝ}

theorem checked_lt_unchecked_iff : lossChecked p m k D κ < p * D ↔ κ < p * m * k * D := by
  unfold lossChecked
  constructor <;> intro hh <;> nlinarith

theorem checked_lt_mandatory_iff : lossChecked p m k D κ < S ↔ p * (1 - m * k) * D + κ < S := Iff.rfl

theorem lossChecked_anti_k (hp : 0 ≤ p) (hm : 0 ≤ m) (hD : 0 ≤ D) {k' : ℝ} (hk : k ≤ k') :
    lossChecked p m k' D κ ≤ lossChecked p m k D κ := by
  unfold lossChecked
  have : 0 ≤ p * m * D * (k' - k) := mul_nonneg (mul_nonneg (mul_nonneg hp hm) hD) (by linarith)
  nlinarith

theorem lossChecked_anti_m (hp : 0 ≤ p) (hk : 0 ≤ k) (hD : 0 ≤ D) {m' : ℝ} (hm : m ≤ m') :
    lossChecked p m' k D κ ≤ lossChecked p m k D κ := by
  unfold lossChecked
  have : 0 ≤ p * k * D * (m' - m) := mul_nonneg (mul_nonneg (mul_nonneg hp hk) hD) (by linarith)
  nlinarith

theorem second_holder_lowers (hp0 : 0 < p) (hp1 : p < 1) (hk0 : 0 < k) :
    p * (p + (1 - p) * (1 - k)) < p := by
  have : p + (1 - p) * (1 - k) < 1 := by nlinarith
  nlinarith

theorem private_prosecution_lowers {q : ℝ} (hp : 0 < p) (hq : 0 < q) : p * (1 - q) < p := by nlinarith

theorem dependent_prosecutor {l : C.Law} {s : C.State} {pr : W.Being} (hb : W.actor pr) (hs : C.selfish s pr)
    {prosecute drop : C.Action} (hlt : C.payoffIf l s pr prosecute < C.payoffIf l s pr drop) :
    C.act l s pr ≠ prosecute :=
  Contract.act_ne_of_lt hb hs hlt

theorem compel_superior {lD lM : C.Law} (R : Courts.Reform C lD lM) (hp : R.Progressive) (hl : R.Lowers)
    (h : R.burden < R.gain) : C.Superior lM lD :=
  R.superior hp hl h

end Prosecution

section Detention

noncomputable def detainGain (π H D : ℝ) : ℝ := π * H - (1 - π) * D

variable {π H D : ℝ}

theorem detain_iff (hDH : 0 < D + H) : 0 < detainGain π H D ↔ D / (D + H) < π := by
  unfold Lex.CriminalProcedure.detainGain
  rw [← Chooser.two_error_lt_iff hDH]
  constructor <;> intro h <;> linarith

theorem detain_needs_risk (hH : H = 0) (hD : 0 ≤ D) (hπ : π ≤ 1) : detainGain π H D ≤ 0 := by
  rw [detainGain, hH]
  nlinarith

theorem credit_le (hπ : 0 ≤ π) (hD : 0 ≤ D) : π * H - D ≤ detainGain π H D := by
  unfold detainGain
  nlinarith

theorem detThr_le_tStar_iff {c₁ c₂ : ℝ} (hDH : 0 < D + H) (hc : 0 < c₁ + c₂) :
    D / (D + H) ≤ c₁ / (c₁ + c₂) ↔ D * c₂ ≤ H * c₁ := by
  rw [Chooser.ratio_le_ratio_iff hDH hc, mul_comm c₁ H]

def Flees (F B : ℝ) : Prop := B < F

theorem bail_deters_iff {F B : ℝ} : ¬ Flees F B ↔ F ≤ B := not_lt

theorem least_bond {F B i : ℝ} (hi : 0 ≤ i) (hB : ¬ Flees F B) : i * F ≤ i * B :=
  mul_le_mul_of_nonneg_left (bail_deters_iff.1 hB) hi

def Detained (A B : ℝ) : Prop := A < B

theorem uniform_detains_poor {A₁ A₂ B₀ F : ℝ} (hpoor : A₁ < B₀) (hrich : B₀ ≤ A₂) (hF : F ≤ A₁) :
    Detained A₁ B₀ ∧ ¬ Detained A₂ B₀ ∧ ¬ Detained A₁ F ∧ ¬ Detained A₂ F ∧ ¬ Flees F F :=
  ⟨hpoor, not_lt.2 hrich, not_lt.2 hF, not_lt.2 (by linarith), lt_irrefl F⟩

theorem bond_weighs_more {φ : ℝ → ℝ} (hφ : Chooser φ) {A₁ A₂ B : ℝ} (hA : A₁ ≤ A₂) (hB : 0 ≤ B) :
    φ A₂ - φ (A₂ - B) ≤ φ A₁ - φ (A₁ - B) :=
  Contract.chooser_incr hφ (by linarith) (by linarith) (by ring)

theorem deters_poorer {φ : ℝ → ℝ} (hφ : Chooser φ) {A₁ A₂ B f : ℝ} (hA : A₁ ≤ A₂) (hB : 0 ≤ B)
    (hrich : f ≤ φ A₂ - φ (A₂ - B)) : f ≤ φ A₁ - φ (A₁ - B) :=
  hrich.trans (bond_weighs_more hφ hA hB)

theorem habeas_lowers {p r : ℝ} (hp : 0 < p) (hr : 0 < r) : p * (1 - r) < p := by nlinarith

noncomputable def wrongDays (τ T r : ℝ) : ℝ := τ + (1 - r) * (T - τ)

theorem prompt_review {τ₁ τ₂ T r : ℝ} (hr : 0 < r) (hτ : τ₁ < τ₂) : wrongDays τ₁ T r < wrongDays τ₂ T r := by
  unfold wrongDays
  nlinarith

end Detention

section DetentionVeil

open Contract (Ledger)

theorem detention_not_justified (L : Ledger C) {lBail lDet : C.Law} (hl : lBail ∈ C.feasible)
    (hact : C.act lBail = C.act lDet) (hb : ∀ s b, L.burden lBail s b ≤ L.burden lDet s b)
    (hr : ∀ s b, L.receipt lDet s b ≤ L.receipt lBail s b)
    (hlt : ∃ s b, L.burden lBail s b < L.burden lDet s b) : ¬ C.Justified lDet :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

theorem uniform_bond_not_justified (L : Ledger C) {lScaled lUniform : C.Law} (hl : lScaled ∈ C.feasible)
    (hact : C.act lScaled = C.act lUniform) (hb : ∀ s b, L.burden lScaled s b ≤ L.burden lUniform s b)
    (hr : ∀ s b, L.receipt lUniform s b ≤ L.receipt lScaled s b)
    (hlt : ∃ s b, L.burden lScaled s b < L.burden lUniform s b) : ¬ C.Justified lUniform :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

theorem habeas_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers)
    (h : R.burden < R.gain) : C.Superior l' l :=
  R.superior hp hl h

theorem compensation_superior {l l' : C.Law} (R : Courts.Transfer C l l') (hp : R.Progressive)
    (h : R.levy ≤ R.relief) (hr : 0 < R.relief) : C.Superior l' l :=
  R.superior hp h hr

end DetentionVeil

section Plea

def Pleads (P q S : ℝ) : Prop := P < q * S

variable {P g e S δ π : ℝ}

theorem screens_iff : (Pleads P g S ∧ ¬ Pleads P e S) ↔ e * S ≤ P ∧ P < g * S :=
  ⟨fun h => ⟨not_lt.1 h.2, h.1⟩, fun h => ⟨h.2, not_lt.2 h.1⟩⟩

theorem screen_exists (he : e < g) (hS : 0 < S) : ∃ P, Pleads P g S ∧ ¬ Pleads P e S :=
  ⟨e * S, screens_iff.2 ⟨le_rfl, mul_lt_mul_of_pos_right he hS⟩⟩

theorem innocent_pleads_iff (hS : 0 < S) : Pleads ((1 - δ) * S) e S ↔ 1 - e < δ := by
  unfold Pleads
  constructor
  · intro hh
    by_contra hc
    push Not at hc
    nlinarith
  · intro hh
    nlinarith

theorem trial_penalty_induces (he : 0 < e) (hS : P / e < S) : Pleads P e S := by
  unfold Pleads
  rw [div_lt_iff₀ he] at hS
  linarith

theorem cap_keeps_innocent (hS : 0 < S) (hcap : δ ≤ 1 - e) : ¬ Pleads ((1 - δ) * S) e S :=
  fun hh => absurd ((innocent_pleads_iff hS).1 hh) (not_lt.2 hcap)

theorem capped_discount_screens (hS : 0 < S) (hlo : 1 - g < δ) (hcap : δ ≤ 1 - e) :
    Pleads ((1 - δ) * S) g S ∧ ¬ Pleads ((1 - δ) * S) e S :=
  ⟨(innocent_pleads_iff hS).2 hlo, cap_keeps_innocent hS hcap⟩

theorem pooling_post : postOf π 1 = π := by simp [postOf]

theorem screening_post (hπ : 0 < π) : π * 1 / (π * 1 + (1 - π) * 0) = 1 := by
  rw [mul_zero, add_zero, div_self (by positivity)]

theorem plea_insures {φ : ℝ → ℝ} (hφ : Chooser φ) {w q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hS : 0 < S) :
    q * φ (w - S) + (1 - q) * φ w ≤ φ (w - q * S) := by
  have := Chooser.jensen2 hφ (a := w - S) (b := w) hq0 hq1
  rwa [show q * (w - S) + (1 - q) * w = w - q * S by ring] at this

theorem risk_averse_pleads {φ : ℝ → ℝ} (hφ : Chooser φ) {w : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hS : 0 < S)
    (h : Pleads P e S) : e * φ (w - S) + (1 - e) * φ w ≤ φ (w - P) :=
  (plea_insures hφ he0 he1 hS).trans (hφ.1 (by unfold Pleads at h; linarith))

theorem maximin_pleads {w : ℝ} (hP : P < S) (hS : 0 ≤ S) : min (w - S) w < w - P := by
  rw [min_eq_left (by linarith)]
  linarith

theorem basis_check_lowers {p r : ℝ} (hp : 0 < p) (hr : 0 < r) : p * (1 - r) < p := by nlinarith

end Plea

section PleaVeil

variable {E : Type} [DecidableEq E] (T : Trial C E)

theorem pooling_plea_not_justified (hS : T.Severe) (h₂ : 0 < T.cost₂ id) {r : Finset E} {plea : E}
    (he : plea ∈ r) (hp : 0 < T.pG plea + T.pI plea) {prior : ℝ} (hpool : T.post plea ≤ prior)
    (hprior : prior < T.tOf id) : ¬ C.Justified (T.law r) :=
  T.not_justified_of_post_lt hS h₂ he hp (hpool.trans_lt hprior)

end PleaVeil

section Speedy

noncomputable def errDelay (e₀ lam : ℝ) (τ : ℕ) : ℝ := e₀ + (1 / 2 - e₀) * (1 - (1 - lam) ^ τ)

variable {e₀ lam : ℝ}

theorem errDelay_zero (e₀ lam : ℝ) : errDelay e₀ lam 0 = e₀ := by simp [errDelay]

theorem errDelay_strictMono (he : e₀ < 1 / 2) (hl0 : 0 < lam) (hl1 : lam < 1) : StrictMono (errDelay e₀ lam) := by
  refine strictMono_nat_of_lt_succ fun τ => ?_
  simp only [errDelay, pow_succ]
  have hp := pow_pos (sub_pos.2 hl1) τ
  have : (1 - lam) ^ τ * (1 - lam) < (1 - lam) ^ τ := by nlinarith
  nlinarith

theorem errDelay_tendsto (hl0 : 0 < lam) (hl1 : lam ≤ 1) : Tendsto (errDelay e₀ lam) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun τ : ℕ => (1 - lam) ^ τ) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (1 / 2 - e₀) |>.const_add e₀
  show Tendsto (fun τ : ℕ => e₀ + (1 / 2 - e₀) * (1 - (1 - lam) ^ τ)) atTop (𝓝 (1 / 2))
  convert this using 2
  ring

theorem delay_cost_strictMono {d σ : ℝ} (hd : 0 ≤ d) (hσ : 0 < σ) (he : e₀ < 1 / 2) (hl0 : 0 < lam)
    (hl1 : lam < 1) : StrictMono fun τ : ℕ => d * τ + σ * errDelay e₀ lam τ := by
  intro a b hab
  have h1 : d * (a : ℝ) ≤ d * b := mul_le_mul_of_nonneg_left (by exact_mod_cast hab.le) hd
  have h2 := mul_lt_mul_of_pos_left (errDelay_strictMono he hl0 hl1 hab) hσ
  simp only
  linarith

theorem limit_met_iff {saving V : ℝ} : ¬ (V < saving) ↔ saving ≤ V := not_lt

end Speedy

section Victims

theorem victim_whole (A H : ℝ) : min A (H / 2) + (H - min A (H / 2)) = H := by ring

theorem fund_share {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    H / 2 ≤ H - min A (H / 2) ∧ H - min A (H / 2) ≤ H :=
  ⟨by linarith [min_le_right A (H / 2)], by linarith [le_min hA (by linarith : (0 : ℝ) ≤ H / 2)]⟩

open Contract (Ledger) in

theorem separate_trial_not_justified (L : Ledger C) {lAdh lSep : C.Law} (hl : lAdh ∈ C.feasible)
    (hact : C.act lAdh = C.act lSep) (hb : ∀ s b, L.burden lAdh s b ≤ L.burden lSep s b)
    (hr : ∀ s b, L.receipt lSep s b ≤ L.receipt lAdh s b)
    (hlt : ∃ s b, L.burden lAdh s b < L.burden lSep s b) : ¬ C.Justified lSep :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Victims

section Incapable

theorem exempt_undeterred {g q S : ℝ} (hg : 0 < g) (hdet : g < q * S) : g - 0 > 0 ∧ g - q * S < 0 :=
  ⟨by linarith, by linarith⟩

theorem capacity_test_iff {k εA εC σ : ℝ} : k + εC * σ < εA * σ ↔ k < (εA - εC) * σ := by
  constructor <;> intro hh <;> linarith

theorem guardian_investigates {X : Type*} (a cost : X → ℝ) {S κ : ℝ} {xG xJ : X}
    (hG : ∀ x, S * a x - cost x ≤ S * a xG - cost xG) (hJ : ∀ x, κ * a x - cost x ≤ κ * a xJ - cost xJ)
    (hκ : κ < S) : a xJ ≤ a xG :=
  Courts.stake_investigates_more a cost hG hJ hκ

open Contract (Ledger) in

theorem punish_incapable_not_justified (L : Ledger C) {lGuard lPunish : C.Law} (hl : lGuard ∈ C.feasible)
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) : ¬ C.Justified lPunish :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Incapable

section Limitation

def OpenPays (Er D H β : ℝ) (err : ℕ → ℝ) (τ : ℕ) : Prop := Er * err τ < D * H * β ^ τ

variable {Er D H β : ℝ} {err : ℕ → ℝ}

theorem openPays_mono_harm (hD : 0 ≤ D) (hβ : 0 ≤ β) {τ : ℕ} {H' : ℝ} (hH : H ≤ H') (h : OpenPays Er D H β err τ) :
    OpenPays Er D H' β err τ := by
  unfold OpenPays at *
  have : D * H * β ^ τ ≤ D * H' * β ^ τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hD) (pow_nonneg hβ τ)
  linarith

theorem limitation_exists (hβ0 : 0 ≤ β) (hβ1 : β < 1) {e₀ : ℝ} (hErr : ∀ τ, e₀ ≤ err τ) (hEr : 0 ≤ Er)
    (h0 : 0 < Er * e₀) : ∀ᶠ τ in atTop, ¬ OpenPays Er D H β err τ := by
  obtain ⟨T, hT⟩ := General.exists_mul_pow_lt (a := D * H) hβ0 hβ1 h0
  refine eventually_atTop.2 ⟨T, fun τ hτ hp => ?_⟩
  unfold OpenPays at hp
  linarith [hT τ hτ, mul_le_mul_of_nonneg_left (hErr τ) hEr]

theorem open_of_protection {Pr : ℝ} (hPr : ∀ τ, Er * err τ < Pr) (hDH : 0 ≤ D * H) (hβ : 0 ≤ β) (τ : ℕ) :
    Er * err τ < Pr + D * H * β ^ τ := by
  have := mul_nonneg hDH (pow_nonneg hβ τ)
  linarith [hPr τ]

noncomputable def sanctionAt (Lim δ : ℕ) (S : ℝ) : ℝ := if δ ≤ Lim then S else 0

theorem escapes_of_lt {Lim δ : ℕ} (S : ℝ) (h : Lim < δ) : sanctionAt Lim δ S = 0 := by
  simp [sanctionAt, not_le.2 h]

theorem power_undeterred {Lim δ : ℕ} {S g : ℝ} (h : Lim < δ) (hg : 0 < g) : sanctionAt Lim δ S < g := by
  rw [escapes_of_lt S h]
  exact hg

theorem discovery_clock (Lim δ : ℕ) (S : ℝ) : sanctionAt (δ + Lim) δ S = S := by
  simp [sanctionAt]

open Contract (Ledger) in

theorem no_limitation_not_justified (L : Ledger C) {lLim lOpen : C.Law} (hl : lLim ∈ C.feasible)
    (hact : C.act lLim = C.act lOpen) (hb : ∀ s b, L.burden lLim s b ≤ L.burden lOpen s b)
    (hr : ∀ s b, L.receipt lOpen s b ≤ L.receipt lLim s b)
    (hlt : ∃ s b, L.burden lLim s b < L.burden lOpen s b) : ¬ C.Justified lOpen :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

end Limitation

section ModelPR

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def prW (κ : ℝ) (l : Bool) (s : Fin 3 × (Bool × Bool)) (b : Fin 3) : ℝ :=
  if b = 0 then 1 - (if s.1 = 0 ∧ (s.2.1 = false ∨ (l = true ∧ s.2.2 = true)) then 1 else 0)
  else if b = 1 then -(if s.1 = 0 ∧ s.2.1 = true ∧ ¬ (l = true ∧ s.2.2 = true) then 4 else 0)
  else 1 - (if l = true then κ else 0)

noncomputable abbrev prC (κ : ℝ) : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) (Bool × Bool) Bool Unit (prW κ) (fun _ _ _ => ()) (fun _ _ => True)

open Classical in

noncomputable def prR (κ : ℝ) (hκ : 0 ≤ κ) : Courts.Reform (prC (kd := kd) (hna := hna) κ) false true where
  parties := {1}
  payers := {0, 2}
  disjoint := show Disjoint ({1} : Finset (Fin 3)) {0, 2} by decide
  t := 0
  w _ := 0
  L _ := 4
  w_le _ _ := le_rfl
  L_nonneg _ _ := by norm_num
  wrong s _ := s.1 = 0 ∧ s.2.1 = true
  wrong' s _ := s.1 = 0 ∧ s.2.1 = true ∧ s.2.2 = false
  party_l s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show prW κ false s 1 = _
    by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2.1 = true <;> simp [prW, h1, h2]
  party_l' s b hb := by
    rw [Finset.mem_singleton] at hb
    subst hb
    show prW κ true s 1 = _
    by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2.1 = true <;> by_cases h3 : s.2.2 = true <;> simp [prW, h1, h2, h3]
  cost s j := if j = 0 then (if s.1 = 0 ∧ s.2.1 = true ∧ s.2.2 = true then 1 else 0) else κ
  cost_nonneg s j := by split_ifs <;> norm_num [hκ]
  payer_l' s j hj := by
    show prW κ true s j = prW κ false s j - _
    rcases Finset.mem_insert.1 hj with rfl | hj
    · by_cases h1 : s.1 = 0 <;> by_cases h2 : s.2.1 = true <;> by_cases h3 : s.2.2 = true <;>
        simp [prW, h1, h2, h3]
    · rw [Finset.mem_singleton] at hj
      subst hj
      simp [prW]
  other s b h1 h2 := by
    exfalso
    fin_cases b <;> simp_all

variable {κ : ℝ} {hκ : 0 ≤ κ}

theorem prR_gain : (prR (kd := kd) (hna := hna) κ hκ).gain = 4 := by
  simp [Courts.Reform.gain, prR, Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [Finset.card_filter]

theorem prR_burden : (prR (kd := kd) (hna := hna) κ hκ).burden = 1 + 12 * κ := by
  simp [Courts.Reform.burden, prR]
  have : (Finset.univ.filter fun x : Fin 3 × (Bool × Bool) => x.1 = 0 ∧ x.2.1 = true ∧ x.2.2 = true).card = 1 := by
    decide
  rw [this]

theorem prR_progressive (hκ1 : κ ≤ 1) : (prR (kd := kd) (hna := hna) κ hκ).Progressive := by
  intro s j hj
  show (0 : ℝ) ≤ prW κ true s j
  rcases Finset.mem_insert.1 hj with rfl | hj
  · simp only [prW]
    split_ifs <;> norm_num
  · rw [Finset.mem_singleton] at hj
    subst hj
    simp [prW]
    linarith

theorem prR_lowers : (prR (kd := kd) (hna := hna) κ hκ).Lowers := by
  intro b hb
  change b ∈ ({1} : Finset (Fin 3)) at hb
  rw [Finset.mem_singleton] at hb
  subst hb
  simp [prR, Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three]
  norm_num [Finset.card_filter]

theorem prC_feasible : (prC (kd := kd) (hna := hna) κ).feasible = {false, true} := by
  ext l
  cases l <;> simp

theorem compel_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (l l' : C.Law) (R : Courts.Reform C l l'), BadMinority C ∧
      R.Progressive ∧ R.Lowers ∧ C.Justified l' ∧ ¬ C.Justified l := by
  have hκ : (0 : ℝ) ≤ 1 / 8 := by norm_num
  refine ⟨prC (kd := kd) (hna := hna) (1 / 8), false, true, prR (kd := kd) (hna := hna) (1 / 8) hκ, Worlds.mk3_badMinority _ _ _,
    prR_progressive (by norm_num), prR_lowers, ?_⟩
  exact (prR (kd := kd) (hna := hna) (1 / 8) hκ).justified_new prC_feasible (prR_progressive (by norm_num))
    prR_lowers (by rw [prR_burden, prR_gain]; norm_num) (by rw [prR_gain]; norm_num)

theorem compel_worth_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (l l' : C.Law) (R : Courts.Reform C l l'), BadMinority C ∧
      R.Progressive ∧ R.Lowers ∧ R.gain < R.burden ∧ C.Justified l := by
  have hκ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlt : (prR (kd := kd) (hna := hna) (1 / 2) hκ).gain < (prR (kd := kd) (hna := hna) (1 / 2) hκ).burden := by
    rw [prR_burden, prR_gain]; norm_num
  exact ⟨prC (kd := kd) (hna := hna) (1 / 2), false, true, prR (kd := kd) (hna := hna) (1 / 2) hκ, Worlds.mk3_badMinority _ _ _,
    prR_progressive (by norm_num), prR_lowers, hlt, (prR (kd := kd) (hna := hna) (1 / 2) hκ).justified_old prC_feasible hlt⟩

end ModelPR

section ModelMM

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

open Contract (Ledger)

noncomputable def mm1W (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -(1 / 2) else -2) else 0

noncomputable abbrev mm1C : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Bool mm1W (fun _ _ _ => false) (fun _ _ => True)

noncomputable def mm1L : Ledger (mm1C (kd := kd) (hna := hna)) where
  out _ _ _ := 0
  burden l s b := -(mm1W l s b)
  receipt _ _ _ := 0
  welfare_eq l s b := by
    show mm1W l s b = 0 - -mm1W l s b + 0
    ring

theorem leastMeasure_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lH lL : C.Law), BadMinority C ∧
      C.act lL = C.act lH ∧ (∀ s b, L.burden lL s b ≤ L.burden lH s b) ∧ C.Justified lL ∧ ¬ C.Justified lH := by
  have hb : ∀ s b, (mm1L (kd := kd) (hna := hna)).burden true s b ≤ (mm1L (kd := kd) (hna := hna)).burden false s b := by
    intro s b
    show -(mm1W true s b) ≤ -(mm1W false s b)
    fin_cases b <;> norm_num [mm1W]
  have hlt : ∃ s b, (mm1L (kd := kd) (hna := hna)).burden true s b <
      (mm1L (kd := kd) (hna := hna)).burden false s b :=
    ⟨((0 : Fin 3), ()), 0, by show -(mm1W true _ 0) < -(mm1W false _ 0); norm_num [mm1W]⟩
  have hsup := (mm1L (kd := kd) (hna := hna)).superior_of_same_conduct (l := true) (l' := false) rfl hb
    (fun _ _ => le_rfl) (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)
  refine ⟨mm1C, mm1L, false, true, Worlds.mk3_badMinority _ _ _, rfl, hb, ?_,
    detention_not_justified mm1L (lBail := true) (lDet := false) (Set.mem_univ _) rfl hb (fun _ _ => le_rfl) hlt⟩
  exact (Worlds.mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup)

noncomputable def mm2W (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -(1 / 2) else -2)
  else if b = 1 then (if l = true ∧ s.1 = 0 then -6 else 0) else 0

def mm2Act (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : Bool := l && decide (b = 0) && decide (s.1 = 0)

noncomputable abbrev mm2C : Contract (Worlds.pers 3 kd hna) :=
  Worlds.mk3 (kd := kd) (hna := hna) Unit Bool Bool mm2W mm2Act (fun _ _ => True)

theorem sameConduct_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lD lB : C.Law), BadMinority C ∧ C.act lB ≠ C.act lD ∧
      (∀ s, C.welfare lD s 0 < C.welfare lB s 0) ∧ C.Justified lD := by
  refine ⟨mm2C, false, true, Worlds.mk3_badMinority _ _ _, fun h => ?_, fun s => ?_, ?_⟩
  · have := congrFun (congrFun h ((0 : Fin 3), ())) 0
    simp [mm2Act] at this
  · show mm2W false s 0 < mm2W true s 0
    norm_num [mm2W]
  · refine (Worlds.mk3_justified_iff _ _ _ false).2
      (not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_))
    rw [Worlds.mk3_value, Worlds.mk3_value]
    simp [mm2W, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num

end ModelMM

@[deprecated (since := "2026-12-11")] alias conviction_below_not_justified := DueProcess.Trial.not_justified_of_post_lt

end Lex.CriminalProcedure
