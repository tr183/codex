import Lex.SocialInsurance
import Lex.Family

open Finset Filter Topology

namespace Lex.Education

open Contract (netGain Regressive)

section Returns

noncomputable def netReturn (R e : ℝ) : ℝ := R * e - e ^ 2 / 2

theorem netReturn_le (R e : ℝ) : netReturn R e ≤ netReturn R R := by
  unfold netReturn
  nlinarith [sq_nonneg (e - R)]

theorem constrained_best {R w e : ℝ} (hw : w ≤ R) (he : e ≤ w) : netReturn R e ≤ netReturn R w := by
  unfold netReturn
  nlinarith [mul_nonneg (sub_nonneg.2 he) (by linarith : (0 : ℝ) ≤ R - (w + e) / 2)]

theorem loury_loss (R w : ℝ) : netReturn R R - netReturn R w = (R - w) ^ 2 / 2 := by
  unfold netReturn
  ring

theorem loury_loss_pos {R w : ℝ} (hw : w < R) : netReturn R w < netReturn R R := by
  have h := loury_loss R w
  have : 0 < (R - w) ^ 2 / 2 := by positivity
  linarith

theorem equal_split {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f) (a b : ℝ) :
    f a + f b ≤ 2 * f ((a + b) / 2) := by
  have h := hf.2 (Set.mem_univ a) (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  linarith

theorem equal_split_strict {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ Set.univ f) {a b : ℝ} (hab : a ≠ b) :
    f a + f b < 2 * f ((a + b) / 2) := by
  have h := hf.2 (Set.mem_univ a) (Set.mem_univ b) hab (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at h
  linarith

theorem lender_rate {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < 1 + r) :
    (1 - p) * ((1 + r) / (1 - p)) = 1 + r ∧ 1 + r < (1 + r) / (1 - p) := by
  have h1 : 0 < 1 - p := by linarith
  refine ⟨by field_simp, ?_⟩
  rw [lt_div_iff₀ h1]
  nlinarith

end Returns

section Basic

variable {W : World} {C : Contract W}

theorem basic_education_superior {G : Finset W.Being} {lP lB : C.Law} {v : ℝ} (h : Contract.Pool C G lP lB v)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lP s₀ b₀ < v) : C.Superior lB lP :=
  h.superior hb₀ hlow

theorem private_not_justified {G : Finset W.Being} {lP lB : C.Law} {v : ℝ} (h : Contract.Pool C G lP lB v)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare lP s₀ b₀ < v) (hlB : lB ∈ C.feasible) :
    ¬ C.Justified lP :=
  Contract.not_justified_of_superior hlB (basic_education_superior h hb₀ hlow)

end Basic

section Loans

theorem icl_ge_mortgage {φ : ℝ → ℝ} (hφ : Chooser φ) {p q yL yH K θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (hy : yL ≤ yH) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfair : θ * (p * yL + q * yH) = (p + q) * K) :
    p * φ (yL - K) + q * φ (yH - K) ≤ p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH) := by
  have hL : θ * yL ≤ K := by
    have : (p + q) * (θ * yL) ≤ (p + q) * K := by
      rw [← hfair]; nlinarith [mul_nonneg (mul_nonneg hθ0 hq) (sub_nonneg.2 hy)]
    exact le_of_mul_le_mul_left this hpq
  have hH : K ≤ θ * yH := by
    have : (p + q) * K ≤ (p + q) * (θ * yH) := by
      rw [← hfair]; nlinarith [mul_nonneg (mul_nonneg hθ0 hp) (sub_nonneg.2 hy)]
    exact le_of_mul_le_mul_left this hpq
  have hmid : (1 - θ) * yL ≤ (1 - θ) * yH := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hθ1)
  exact Contract.two_contract hφ hp hq (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

theorem icl_gt_mortgage {φ : ℝ → ℝ} (hmono : Monotone φ) (hφ : StrictConcaveOn ℝ Set.univ φ) {p q yL yH K θ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hy : yL < yH) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hfair : θ * (p * yL + q * yH) = (p + q) * K) :
    p * φ (yL - K) + q * φ (yH - K) < p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH) := by
  have hpq : 0 < p + q := by linarith
  have hL : θ * yL < K := by
    have : (p + q) * (θ * yL) < (p + q) * K := by
      rw [← hfair]; nlinarith [mul_pos (mul_pos hθ0 hq) (sub_pos.2 hy)]
    exact lt_of_mul_lt_mul_left this hpq.le
  have hH : K < θ * yH := by
    have : (p + q) * K < (p + q) * (θ * yH) := by
      rw [← hfair]; nlinarith [mul_pos (mul_pos hθ0 hp) (sub_pos.2 hy)]
    exact lt_of_mul_lt_mul_left this hpq.le
  have hmid : (1 - θ) * yL ≤ (1 - θ) * yH := mul_le_mul_of_nonneg_left hy.le (by linarith)
  exact Contract.two_contract_strict hmono hφ hp hq (by nlinarith) hmid (by nlinarith) (by nlinarith)

theorem icl_unfair_worse {p q yL yH K θ : ℝ} (hunfair : (p + q) * K < θ * (p * yL + q * yH)) :
    p * ((1 - θ) * yL) + q * ((1 - θ) * yH) < p * (yL - K) + q * (yH - K) := by
  nlinarith

variable {W : World} {C : Contract W}

theorem freeTuition_regressive {N Gr : Finset W.Being} {lI lF : C.Law} {τ c m : ℝ}
    (hN : ∀ s, ∀ b ∈ N, C.welfare lI s b = C.welfare lF s b + τ)
    (hGr : ∀ s, ∀ b ∈ Gr, b ∉ N → C.welfare lI s b = C.welfare lF s b - c)
    (hout : ∀ s b, b ∉ N → b ∉ Gr → C.welfare lI s b = C.welfare lF s b)
    (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hNm : ∀ s, ∀ b ∈ N, C.welfare lI s b ≤ m)
    (hGm : ∀ s, ∀ b ∈ Gr, b ∉ N → m ≤ C.welfare lI s b) : Regressive C lF lI m :=
  SocialInsurance.screen_regressive (v := τ + c) (fun s b hb => by rw [hN s b hb]; ring) hGr hout
    (by linarith) hc hNm hGm

theorem freeTuition_not_justified {lI lF : C.Law} {m : ℝ} (hlI : lI ∈ C.feasible) (hR : Regressive C lF lI m)
    (hloss : ∃ s b, C.welfare lF s b < C.welfare lI s b) (hnet : ∀ᶠ T in atTop, netGain C lF lI T ≤ 0) :
    ¬ C.Justified lF :=
  Contract.not_justified_of_regressive hlI hR hloss hnet

end Loans

section Compulsory

variable {W : World} {C : Contract W}

theorem compulsory_superior {k t : W.Being} {lF lE : C.Law} (h : Contract.GuardianCheck C k t lF lE) (hk : W.actor k) :
    C.Superior lE lF :=
  h.superior hk

theorem parentalAbsolute_not_justified {k t : W.Being} {lF lE : C.Law} (h : Contract.GuardianCheck C k t lF lE)
    (hk : W.actor k) (hlE : lE ∈ C.feasible) : ¬ C.Justified lF :=
  h.not_justified hk hlE

theorem compulsory_not_paternalism {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (hb : ∀ s, ¬ compt s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l) :
    ¬ Contract.PrefersP C (Contract.judged C compt l l' b) (C.welfare l) :=
  SocialInsurance.ward_stands hb hφ h

theorem compulsion_ends_with_capacity {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ Contract.ExAnteFreedom C compt lift l :=
  Family.guardianship_ends hb hx hf hothers hgain

end Compulsory

section HomeInstruction

theorem ban_iff {p m H q g : ℝ} :
    p * (m * (-H)) + (1 - p) * (q * g) < 0 ↔ (1 - p) * (q * g) < p * (m * H) := by
  constructor <;> intro h <;> nlinarith

theorem exam_better_of_perfect {p q g H : ℝ} (hp : p < 1) (hq : 0 < q) (hg : 0 < g) :
    0 < p * (0 * (-H)) + (1 - p) * (q * g) := by
  have : 0 < (1 - p) * (q * g) := mul_pos (by linarith) (mul_pos hq hg)
  simpa using this

end HomeInstruction

section Provision

variable {W : World} {C : Contract W}

open Classical in

theorem provision_capture_test {G : Finset W.Being} {lV lP : C.Law} {base : W.Being → ℝ} {m : ℝ}
    {y : C.State → ℝ} (hR : Contract.Regulation C G lV lP base m y) (h : C.Justified lP)
    (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) :=
  hR.capture_test h hlV hG hgood hbadr

theorem provision_needs_failure {G : Finset W.Being} {lV lP : C.Law} {base : W.Being → ℝ} {m : ℝ}
    {y : C.State → ℝ} (hR : Contract.Regulation C G lV lP base m y) (h : C.Justified lP)
    (hlV : lV ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} (hr : W.actor r) {Sstar : ℝ}
    (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) : m < Sstar :=
  hR.needs_failure h hlV hG hr hle hcap

end Provision

section Sorting

theorem peer_total (aH aL β : ℝ) :
    (aH + β * ((aH + aL) / 2)) + (aL + β * ((aH + aL) / 2)) = (aH + β * aH) + (aL + β * aL) := by
  ring

theorem sorting_hurts_low {aH aL β : ℝ} (hβ : 0 < β) (ha : aL < aH) :
    aL + β * aL < aL + β * ((aH + aL) / 2) := by
  nlinarith

theorem sorting_helps_high {aH aL β : ℝ} (hβ : 0 < β) (ha : aL < aH) :
    aH + β * ((aH + aL) / 2) < aH + β * aH := by
  nlinarith

variable {W : World} {C : Contract W}

theorem selection_not_justified {lO lS : C.Law} {m : ℝ} (hlO : lO ∈ C.feasible) (hR : Regressive C lS lO m)
    (hloss : ∃ s b, C.welfare lS s b < C.welfare lO s b) (hnet : ∀ᶠ T in atTop, netGain C lS lO T ≤ 0) :
    ¬ C.Justified lS :=
  Contract.not_justified_of_regressive hlO hR hloss hnet

end Sorting

section Training

variable {W : World} {C : Contract W}

theorem training_checked {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC) (hk : W.actor k) :
    C.Superior lC lU :=
  compulsory_superior h hk

theorem training_unchecked_not_justified {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC)
    (hk : W.actor k) (hlC : lC ∈ C.feasible) : ¬ C.Justified lU :=
  parentalAbsolute_not_justified h hk hlC

theorem training_ends_with_capacity {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ Contract.ExAnteFreedom C compt lift l :=
  compulsion_ends_with_capacity hb hx hf hothers hgain

end Training

namespace Models

open Classical
open Worlds.Kinds (worldK mk mk_value mk_badMinority upto_univ)

inductive LE

  | priv

  | basic

noncomputable def wE1 : LE → Fin 3 → Fin 3 → ℝ
  | .priv, s, b => if s = b then 2 else 10
  | .basic, _, _ => 8

noncomputable abbrev cE1 : Contract worldK := mk LE Set.univ wE1

theorem e1_pool : Contract.Pool cE1 Finset.univ .priv .basic 8 := by
  refine ⟨fun s b _ => by show wE1 .basic s b = 8; rfl, ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
  show ∑ b ∈ (Finset.univ : Finset (Fin 3)), ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * 1 * (wE1 .priv s b - 8) ≤ 0
  simp [Fin.sum_univ_three, wE1]
  norm_num

theorem e1_results : cE1.Justified .basic ∧ ¬ cE1.Justified .priv ∧ BadMinority cE1 := by
  have hfl : ∀ s b, (8 : ℝ) ≤ cE1.welfare .basic s b := fun s b => by show (8 : ℝ) ≤ wE1 .basic s b; simp [wE1]
  have hlow : cE1.welfare .priv 0 0 < 8 := by show wE1 .priv 0 0 < 8; norm_num [wE1]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, mk_badMinority⟩
  · cases l' with
    | priv => exact Contract.not_superior_of_floor hfl ⟨0, 0, hlow⟩
    | basic => exact Contract.superior_irrefl _
  · exact private_not_justified e1_pool (Finset.mem_univ _) hlow (Set.mem_univ _)

noncomputable def wE2 : LE → Fin 3 → Fin 3 → ℝ
  | .priv, s, b => if s = b then 2 else 10
  | .basic, _, _ => 6

noncomputable abbrev cE2 : Contract worldK := mk LE Set.univ wE2

theorem e2_results : cE2.Justified .priv ∧ cE2.Justified .basic ∧ ¬ cE2.Superior .basic .priv ∧
    BadMinority cE2 := by
  have hu : ¬ cE2.Superior .basic .priv :=
    Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [mk_value, mk_value]
      norm_num [Fin.sum_univ_three, wE2])
  have hfl : ∀ s b, (6 : ℝ) ≤ cE2.welfare .basic s b := fun s b => by show (6 : ℝ) ≤ wE2 .basic s b; simp [wE2]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, hu, mk_badMinority⟩
  · cases l' with
    | priv => exact Contract.superior_irrefl _
    | basic => exact hu
  · cases l' with
    | priv => exact Contract.not_superior_of_floor hfl ⟨0, 0, by show wE2 .priv 0 0 < 6; norm_num [wE2]⟩
    | basic => exact Contract.superior_irrefl _

inductive LL

  | none

  | mort

  | icl

noncomputable def wL1 : LL → Fin 3 → Fin 3 → ℝ
  | .none, _, _ => 4
  | .mort, s, b => if s = b then 3 else 12
  | .icl, s, b => if s = b then 9 / 2 else 45 / 4

noncomputable abbrev cL1 : Contract worldK := mk LL Set.univ wL1

theorem l1_icl_superior : cL1.Superior .icl .mort := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, fun x => min x (9 / 2), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [mk_value, mk_value]
    have key := icl_ge_mortgage hφ (p := 1) (q := 2) (yL := 6) (yH := 15) (K := 3) (θ := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at key
    simp [Fin.sum_univ_three, wL1]
    linarith
  · rw [mk_value, mk_value]
    norm_num [Fin.sum_univ_three, wL1, min_def]

theorem l1_results : cL1.Justified .icl ∧ ¬ cL1.Justified .mort ∧ ¬ cL1.Justified .none ∧
    ¬ cL1.Superior .mort .none ∧ BadMinority cL1 := by
  have hle : ∀ s b, cL1.welfare .none s b ≤ cL1.welfare .icl s b := fun s b => by
    show wL1 .none s b ≤ wL1 .icl s b
    simp only [wL1]
    split_ifs <;> norm_num
  have hfl : ∀ s b, (4 : ℝ) ≤ cL1.welfare .none s b := fun s b => by show (4 : ℝ) ≤ wL1 .none s b; simp [wL1]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) l1_icl_superior,
    Contract.not_justified_of_better (Set.mem_univ LL.icl) hle
      ⟨0, 0, by show wL1 .none 0 0 < wL1 .icl 0 0; norm_num [wL1]⟩,
    Contract.not_superior_of_floor hfl ⟨0, 0, by show wL1 .mort 0 0 < 4; norm_num [wL1]⟩, mk_badMinority⟩
  cases l' with
  | none => exact Contract.not_superior_of_le hle
  | mort => exact Contract.superior_asymm l1_icl_superior
  | icl => exact Contract.superior_irrefl _

inductive LF

  | icl

  | free

noncomputable def wF1 : LF → Fin 3 → Fin 3 → ℝ
  | .icl, s, b => if s = b then 4 else 9
  | .free, s, b => if s = b then 2 else 10

noncomputable abbrev cF1 : Contract worldK := mk LF Set.univ wF1

theorem f1_regressive : Regressive cF1 .free .icl 4 := by
  intro s b
  show Contract.Sorted 4 (wF1 .free s b) (wF1 .icl s b)
  unfold Contract.Sorted
  simp only [wF1]
  split_ifs <;> norm_num

theorem f1_net (T : ℕ) : netGain cF1 .free .icl T ≤ 0 := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), ∑ b ∈ worldK.upto T, (1 : ℝ) * 1 * (wF1 .free s b - wF1 .icl s b) ≤ 0
  rw [upto_univ]
  simp [Fin.sum_univ_three, wF1]
  norm_num

theorem f1_results : cF1.Justified .icl ∧ ¬ cF1.Justified .free ∧ cF1.Superior .icl .free ∧ BadMinority cF1 := by
  have hloss : ∃ s b, cF1.welfare .free s b < cF1.welfare .icl s b :=
    ⟨0, 0, by show wF1 .free 0 0 < wF1 .icl 0 0; norm_num [wF1]⟩
  have hsup : cF1.Superior .icl .free :=
    (Contract.superior_iff_of_regressive f1_regressive hloss).2 (Filter.Eventually.of_forall f1_net)
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    freeTuition_not_justified (Set.mem_univ _) f1_regressive hloss (Filter.Eventually.of_forall f1_net), hsup,
    mk_badMinority⟩
  cases l' with
  | icl => exact Contract.superior_irrefl _
  | free => exact Contract.superior_asymm hsup

inductive LA

  | unchecked

  | checked

noncomputable def wA1 : LA → Fin 3 → Fin 3 → ℝ
  | .unchecked, s, b => if b = 1 then (if s = 0 then 1 else 6) else 5
  | .checked, _, b => if b = 1 then 6 else 5

noncomputable abbrev cA1 : Contract worldK := mk LA Set.univ wA1

theorem a1_check : Contract.GuardianCheck cA1 0 1 .unchecked .checked := by
  refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
  · show wA1 .unchecked s 1 ≤ wA1 .checked s 1
    simp only [wA1, ite_true]
    split_ifs <;> norm_num
  · have h0 : s = 0 := hs
    subst h0
    show wA1 .unchecked 0 1 < wA1 .checked 0 1
    norm_num [wA1]
  · show wA1 .unchecked s c ≤ wA1 .checked s c
    simp [wA1, hc]

theorem a1_results : worldK.kind 1 = .ai ∧ ¬ cA1.Justified .unchecked ∧ cA1.Justified .checked ∧
    BadMinority cA1 := by
  have hle : ∀ s b, cA1.welfare .unchecked s b ≤ cA1.welfare .checked s b := fun s b => by
    show wA1 .unchecked s b ≤ wA1 .checked s b
    simp only [wA1]
    split_ifs <;> norm_num
  refine ⟨rfl, training_unchecked_not_justified a1_check trivial (Set.mem_univ _),
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | unchecked => exact Contract.not_superior_of_le hle
  | checked => exact Contract.superior_irrefl _

inductive LV

  | prov

  | selective

  | openAd

noncomputable def wV1 : LV → Fin 3 → Fin 3 → ℝ
  | .prov, s, b => if s = 2 then (if s = b then 2 else 8) else (if s = b then 5 else 11)
  | .selective, s, b => if s = b then 3 else 12
  | .openAd, s, b => if s = b then 5 else 11

noncomputable abbrev cV1 : Contract worldK := mk LV Set.univ wV1

theorem v1_regressive : Regressive cV1 .selective .openAd 5 := by
  intro s b
  show Contract.Sorted 5 (wV1 .selective s b) (wV1 .openAd s b)
  unfold Contract.Sorted
  simp only [wV1]
  split_ifs <;> norm_num

theorem v1_net (T : ℕ) : netGain cV1 .selective .openAd T ≤ 0 := by
  show ∑ s ∈ (Finset.univ : Finset (Fin 3)), ∑ b ∈ worldK.upto T,
    (1 : ℝ) * 1 * (wV1 .selective s b - wV1 .openAd s b) ≤ 0
  rw [upto_univ]
  simp [Fin.sum_univ_three, wV1]
  norm_num

theorem v1_results : cV1.Justified .openAd ∧ ¬ cV1.Justified .selective ∧ ¬ cV1.Justified .prov ∧
    BadMinority cV1 := by
  have hloss : ∃ s b, cV1.welfare .selective s b < cV1.welfare .openAd s b :=
    ⟨0, 0, by show wV1 .selective 0 0 < wV1 .openAd 0 0; norm_num [wV1]⟩
  have hsup : cV1.Superior .openAd .selective :=
    (Contract.superior_iff_of_regressive v1_regressive hloss).2 (Filter.Eventually.of_forall v1_net)
  have hle : ∀ s b, cV1.welfare .prov s b ≤ cV1.welfare .openAd s b := fun s b => by
    show wV1 .prov s b ≤ wV1 .openAd s b
    simp only [wV1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    selection_not_justified (Set.mem_univ _) v1_regressive hloss (Filter.Eventually.of_forall v1_net),
    Contract.not_justified_of_better (Set.mem_univ LV.openAd) hle
      ⟨2, 0, by show wV1 .prov 2 0 < wV1 .openAd 2 0; norm_num [wV1]⟩, mk_badMinority⟩
  cases l' with
  | prov => exact Contract.not_superior_of_le hle
  | selective => exact Contract.superior_asymm hsup
  | openAd => exact Contract.superior_irrefl _

inductive LP

  | vouchers

  | prov

noncomputable def wV2 : LP → Fin 3 → Fin 3 → ℝ
  | .vouchers, _, _ => 6
  | .prov, s, _ => if s = 2 then 4 else 8

noncomputable abbrev cV2 : Contract worldK := mk LP Set.univ wV2

theorem v2_regulation :
    Contract.Regulation cV2 Finset.univ .vouchers .prov (fun _ => 0) 6 (fun s => if s = 2 then 4 else 8) :=
  ⟨fun s b _ => by show wV2 .vouchers s b = 0 + 6; norm_num [wV2],
   fun s b _ => by show wV2 .prov s b = 0 + (if s = 2 then 4 else 8); simp [wV2],
   fun s b hb => absurd (Finset.mem_univ b) hb⟩

theorem v2_results : cV2.Justified .prov ∧ cV2.Justified .vouchers ∧ BadMinority cV2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | vouchers =>
      exact Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wV2])
    | prov => exact Contract.superior_irrefl _
  · cases l' with
    | vouchers => exact Contract.superior_irrefl _
    | prov =>
      exact Contract.not_superior_of_lt (chooser_min 6) (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wV2, min_def])

theorem v2_test_premises : cV2.Justified .prov ∧
    (∀ s, ¬ cV2.bad s 2 → (if s = 2 then (4 : ℝ) else 8) = 8 - 0) ∧
    (∀ s, cV2.bad s 2 → (if s = 2 then (4 : ℝ) else 8) = 8 - 4) :=
  ⟨v2_results.1, fun s hs => by
    have h : s ≠ 2 := fun h => hs h
    simp [h], fun s hs => by
    have h : s = 2 := hs
    simp [h]; norm_num⟩

noncomputable def wV3 : LP → Fin 3 → Fin 3 → ℝ
  | .vouchers, _, _ => 6
  | .prov, s, _ => if s = 2 then 0 else 8

noncomputable abbrev cV3 : Contract worldK := mk LP Set.univ wV3

theorem v3_results : ¬ cV3.Justified .prov ∧ cV3.Justified .vouchers ∧ BadMinority cV3 := by
  have hreg : Contract.Regulation cV3 Finset.univ .vouchers .prov (fun _ => 0) 6
      (fun s => if s = 2 then 0 else 8) :=
    ⟨fun s b _ => by show wV3 .vouchers s b = 0 + 6; norm_num [wV3],
     fun s b _ => by show wV3 .prov s b = 0 + (if s = 2 then 0 else 8); simp [wV3],
     fun s b hb => absurd (Finset.mem_univ b) hb⟩
  have hnot : ¬ cV3.Justified .prov := by
    intro hj
    have h := provision_capture_test hreg hj (Set.mem_univ _) Finset.univ_nonempty (r := 2) (Sstar := 8)
      (Rgood := 0) (Rbad := 8) (fun s hs => by
        have h : s ≠ 2 := fun h => hs h
        simp [h]) (fun s hs => by
        have h : s = 2 := hs
        simp [h])
    simp only [Finset.sum_filter, Fin.sum_univ_three] at h
    norm_num at h
  have hfl : ∀ s b, (6 : ℝ) ≤ cV3.welfare .vouchers s b := fun s b => by
    show (6 : ℝ) ≤ wV3 .vouchers s b; simp [wV3]
  refine ⟨hnot, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | vouchers => exact Contract.superior_irrefl _
  | prov => exact Contract.not_superior_of_floor hfl ⟨2, 0, by show wV3 .prov 2 0 < 6; norm_num [wV3]⟩

end Models

namespace SchoolModels

open Classical

inductive LS

  | free

  | exam

  | school

noncomputable def childS1 : LS → Worlds.Small.S → ℝ
  | .free, s => if s.1 = 0 then 1 else if s.2 = 1 then 9 else 7
  | .exam, s => if s.1 = 0 then 7 else if s.2 = 1 then 9 else 7
  | .school, _ => 7

noncomputable def wS1 (l : LS) (s : Worlds.Small.S) (b : Worlds.Small.B) : ℝ := if b = 3 then childS1 l s else 5

noncomputable abbrev cS1 : Contract Worlds.Small.world := Worlds.Small.mk LS Set.univ wS1 (fun _ _ _ => True)

theorem s1_check : Contract.GuardianCheck cS1 0 3 .free .exam := by
  refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
  · show wS1 .free s 3 ≤ wS1 .exam s 3
    simp only [wS1, ite_true, childS1]
    split_ifs <;> norm_num
  · change Worlds.Small.bad s 0 at hs
    obtain ⟨i, j⟩ := s
    show wS1 .free (i, j) 3 < wS1 .exam (i, j) 3
    fin_cases i <;> fin_cases j <;> simp_all [Worlds.Small.bad, wS1, childS1]
  · show wS1 .free s c ≤ wS1 .exam s c
    simp [wS1, hc]

theorem s1_results : cS1.Justified .exam ∧ ¬ cS1.Justified .free ∧ ¬ cS1.Justified .school ∧ BadMinority cS1 := by
  have hfree : ∀ s b, cS1.welfare .free s b ≤ cS1.welfare .exam s b := fun s b => by
    show wS1 .free s b ≤ wS1 .exam s b
    simp only [wS1, childS1]
    split_ifs <;> norm_num
  have hschool : ∀ s b, cS1.welfare .school s b ≤ cS1.welfare .exam s b := fun s b => by
    show wS1 .school s b ≤ wS1 .exam s b
    simp only [wS1, childS1]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩,
    parentalAbsolute_not_justified s1_check (by decide) (Set.mem_univ _),
    Contract.not_justified_of_better (Set.mem_univ LS.exam) hschool
      ⟨((1 : Fin 3), (1 : Fin 2)), 3, by show wS1 .school _ 3 < wS1 .exam _ 3; norm_num [wS1, childS1]⟩,
    Worlds.Small.badMinority_mk⟩
  cases l' with
  | free => exact Contract.not_superior_of_le hfree
  | exam => exact Contract.superior_irrefl _
  | school => exact Contract.not_superior_of_le hschool

noncomputable def childS2 : LS → Worlds.Small.S → ℝ
  | .free, s => if s.1 = 0 then 1 else if s.2 = 1 then 11 else 7
  | .exam, s => if s.1 = 0 then (if s.2 = 1 then 7 else 1) else if s.2 = 1 then 11 else 7
  | .school, _ => 7

noncomputable def wS2 (l : LS) (s : Worlds.Small.S) (b : Worlds.Small.B) : ℝ := if b = 3 then childS2 l s else 5

noncomputable abbrev cS2 : Contract Worlds.Small.world := Worlds.Small.mk LS Set.univ wS2 (fun _ _ _ => True)

theorem s2_results : cS2.Justified .exam ∧ cS2.Justified .school ∧ ¬ cS2.Justified .free ∧
    BadMinority cS2 := by
  have hfree : ∀ s b, cS2.welfare .free s b ≤ cS2.welfare .exam s b := fun s b => by
    show wS2 .free s b ≤ wS2 .exam s b
    simp only [wS2, childS2]
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    Contract.not_justified_of_better (Set.mem_univ LS.exam) hfree
      ⟨((0 : Fin 3), (1 : Fin 2)), 3, by show wS2 .free _ 3 < wS2 .exam _ 3; norm_num [wS2, childS2]⟩,
    Worlds.Small.badMinority_mk⟩
  · cases l' with
    | free => exact Contract.not_superior_of_le hfree
    | exam => exact Contract.superior_irrefl _
    | school =>
      refine Worlds.Small.not_superior_mk ⟨id, chooser_id, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2]
      norm_num
  · cases l' with
    | free =>
      refine Worlds.Small.not_superior_mk ⟨fun x => min x 7, chooser_min 7, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2, min_def]
      norm_num
    | exam =>
      refine Worlds.Small.not_superior_mk ⟨fun x => min x 7, chooser_min 7, ?_⟩
      unfold Worlds.Small.V
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wS2, childS2, min_def]
      norm_num
    | school => exact Contract.superior_irrefl _

end SchoolModels

end Lex.Education
