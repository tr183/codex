import Lex.Securities
import Lex.Obligations
import Lex.Bottlenecks
import Lex.Litigation
import Lex.SharesGain

open Finset Filter

namespace Lex.SecuritiesII

open Contract (Alloc gated Burns)

section PrivateEnforcement

variable {ι : Type*}

def inflationPaid (δ : ℝ) (n : ι → ℝ) (i : ι) : ℝ := δ * n i

theorem inflation_sum (S : Finset ι) {δ N : ℝ} {n : ι → ℝ} (hN : ∑ i ∈ S, n i = N) :
    ∑ i ∈ S, inflationPaid δ n i = δ * N := by
  unfold inflationPaid
  rw [← Finset.mul_sum, hN]

theorem secondary_zero_sum (S : Finset ι) {δ : ℝ} {n : ι → ℝ} (hN : ∑ i ∈ S, n i = 0) :
    ∑ i ∈ S, inflationPaid δ n i = 0 := by
  rw [inflation_sum S hN, mul_zero]

theorem issuer_gain_eq (S : Finset ι) {δ N : ℝ} {n : ι → ℝ} (hN : ∑ i ∈ S, n i = N) :
    ∑ i ∈ S, inflationPaid δ n i - δ * N = 0 := by
  rw [inflation_sum S hN, sub_self]

theorem loss_indep_of_reading (V δ n : ℝ) (read : Bool) :
    (fun _ : Bool => ((V + δ) - V) * n) read = δ * n := by
  simp only
  ring

theorem price_drop_decomp (V₀ V₁ δ₀ δ₁ : ℝ) : (V₀ + δ₀) - (V₁ + δ₁) = (V₀ - V₁) + (δ₀ - δ₁) := by ring

def classNet (h b : ι → ℝ) (D L : ℝ) (i : ι) : ℝ := b i * D - h i * (D + L)

theorem classNet_sum (S : Finset ι) {h b : ι → ℝ} {D L : ℝ} (hh : ∑ i ∈ S, h i = 1) (hb : ∑ i ∈ S, b i = 1) :
    ∑ i ∈ S, classNet h b D L i = -L := by
  unfold classNet
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hh, hb]
  ring

theorem classNet_diversified {h b : ι → ℝ} {D L : ℝ} {i : ι} (hbi : b i = h i) :
    classNet h b D L i = -(h i * L) := by
  unfold classNet
  rw [hbi]
  ring

theorem classNet_diversified_neg {h b : ι → ℝ} {D L : ℝ} {i : ι} (hbi : b i = h i) (hpos : 0 < h i) (hL : 0 < L) :
    classNet h b D L i < 0 := by
  rw [classNet_diversified hbi]
  have := mul_pos hpos hL
  linarith

theorem issuer_deters_iff {g q α D : ℝ} (hq : 0 < q) (hα : 0 < α) : g ≤ q * (α * D) ↔ g / (q * α) ≤ D := by
  rw [div_le_iff₀ (mul_pos hq hα)]
  constructor <;> intro h <;> linarith

theorem individual_deters_iff {g q F : ℝ} (hq : 0 < q) : g ≤ q * F ↔ g / q ≤ F := by
  rw [div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem issuer_damages_eq (g q α : ℝ) : g / (q * α) = (g / q) / α := by
  rw [div_div]

theorem issuer_damages_gt {g q α : ℝ} (hq : 0 < q) (hg : 0 < g) (hα : 0 < α) (hα1 : α < 1) :
    g / q < g / (q * α) := by
  rw [issuer_damages_eq]
  exact lt_div_iff₀ hα |>.2 (by nlinarith [div_pos hg hq])

theorem circular_not_justified_of_sharesGain {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {L : C.State → ℝ} (h : Contract.Burns C G lX lE L) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  h.not_justified_of_sharesGain hS

theorem circular_not_justified {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law}
    {L : C.State → ℝ} (h : Burns C G lX lE L) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  circular_not_justified_of_sharesGain h (hT.sharesGain hf h.waste.le)

theorem private_exceeds_social (J Δ cp cd cs : ℝ) :
    Litigation.privateGain J cp - Litigation.socialValue Δ cp cd cs = J + cd + cs - Δ :=
  Litigation.private_sub_social J Δ cp cd cs

theorem selfish_misstates {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action}
    {p g : ℝ} (h : Contract.Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  h.takes hb hs hg

theorem liable_refrains {W : World} {C : Contract W} {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action}
    {p g : ℝ} (h : Contract.Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) :
    C.act l s b ≠ a :=
  h.declines hb hs hg

end PrivateEnforcement

section Offerings

theorem register_iff {ι c S : ℝ} (hι : 0 < ι) : c ≤ ι * S ↔ c / ι ≤ S := by
  rw [div_le_iff₀ hι, mul_comm]

theorem cap_bounds_loss {x κ loss : ℝ} (hloss : loss ≤ min x κ) : loss ≤ κ :=
  hloss.trans (min_le_right x κ)

theorem cap_share_bounds_loss {x θ w loss : ℝ} (hloss : loss ≤ min x (θ * w)) : loss ≤ θ * w :=
  cap_bounds_loss hloss

theorem issuer_choice_errs_iff {V₁ V₂ e₁ e₂ : ℝ} : V₁ - e₁ < V₂ - e₂ ↔ V₁ - V₂ < e₁ - e₂ := by
  constructor <;> intro h <;> linarith

theorem issuer_choice_right {V₁ V₂ e : ℝ} (h : V₂ ≤ V₁) : V₂ - e ≤ V₁ - e := by linarith

variable {W : World} {C : Contract W} {G : Finset W.Being} {lP lT : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

theorem proxy_not_justified_of_sharesGain {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ}
    {lP lT : C.Law} {Rich Able : ι → Prop}
    (hP : Contract.Alloc C G lP I base v fun _ i => Rich i) (hTt : Contract.Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hable : ∀ s, ∀ i ∈ I, Able i → 0 ≤ v s i) (hunable : ∀ s, ∀ i ∈ I, ¬ Able i → v s i ≤ 0)
    (herr : ∃ s, ∃ i ∈ I, (Rich i ∧ ¬ Able i ∧ v s i < 0) ∨ (Able i ∧ ¬ Rich i ∧ 0 < v s i))
    (hS : Contract.SharesGain C G lP lT) : ¬ C.Justified lP :=
  Contract.Alloc.not_justified_of_corrects_sharesGain hP hTt hout (fun s i hi _ hA => hunable s i hi hA)
    (fun s i hi hA _ => hable s i hi hA) herr hS

theorem proxy_not_justified {Rich Able : ι → Prop}
    (hP : Alloc C G lP I base v fun _ i => Rich i) (hTt : Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hable : ∀ s, ∀ i ∈ I, Able i → 0 ≤ v s i) (hunable : ∀ s, ∀ i ∈ I, ¬ Able i → v s i ≤ 0)
    (herr : ∃ s, ∃ i ∈ I, (Rich i ∧ ¬ Able i ∧ v s i < 0) ∨ (Able i ∧ ¬ Rich i ∧ 0 < v s i))
    (hT : Contract.Transfers C G) (hf : lT ∈ C.feasible) : ¬ C.Justified lP :=
  proxy_not_justified_of_sharesGain hP hTt hout hable hunable herr (hT.sharesGain hf
    (Alloc.waste_of hP hTt hout (fun s i hi _ hA => hunable s i hi hA) (fun s i hi hA _ => hable s i hi hA) herr).le)

end Offerings

section Auditors

theorem slip_independent {p e : ℝ} (hp : 0 ≤ p) (he : e ≤ 1) : p * e ≤ p := by nlinarith

theorem slip_independent_lt {p e : ℝ} (hp : 0 < p) (he : e < 1) : p * e < p := by nlinarith

def slip (p ρ e : ℝ) : ℝ := p * (ρ + (1 - ρ) * e)

theorem slip_common_mono {p e ρ ρ' : ℝ} (hp : 0 ≤ p) (he : e ≤ 1) (hρ : ρ ≤ ρ') : slip p ρ e ≤ slip p ρ' e := by
  unfold slip
  have : (ρ + (1 - ρ) * e) ≤ (ρ' + (1 - ρ') * e) := by nlinarith
  exact mul_le_mul_of_nonneg_left this hp

theorem slip_captured (p e : ℝ) : slip p 1 e = p := by
  unfold slip
  ring

theorem acquiesce_pays_iff {A N q L : ℝ} : 0 < A + N - q * L ↔ q * L < A + N := sub_pos

theorem gatekeeper_deters {A N q L : ℝ} (hq : 0 < q) (hL : (A + N) / q ≤ L) : A + N - q * L ≤ 0 := by
  rw [div_le_iff₀ hq] at hL
  linarith [mul_comm L q]

theorem nonaudit_raises_bar (A N q : ℝ) : (A + N) / q = A / q + N / q := add_div A N q

noncomputable def tenureError (a b t : ℝ) : ℝ := a / t + b * t

theorem rotation_gap {a b s t : ℝ} (ht : 0 < t) (hsa : b * s ^ 2 = a) :
    tenureError a b t - tenureError a b s = b * (t - s) ^ 2 / t := by
  unfold tenureError
  rw [← hsa]
  field_simp
  ring

theorem rotation_optimal {a b s t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hsa : b * s ^ 2 = a) :
    tenureError a b s ≤ tenureError a b t := by
  have h := rotation_gap ht hsa
  have : 0 ≤ b * (t - s) ^ 2 / t := div_nonneg (mul_nonneg hb (sq_nonneg _)) ht.le
  linarith

theorem rotation_strict {a b s t : ℝ} (hb : 0 < b) (ht : 0 < t) (hsa : b * s ^ 2 = a) (hts : t ≠ s) :
    tenureError a b s < tenureError a b t := by
  have h := rotation_gap ht hsa
  have : 0 < b * (t - s) ^ 2 / t := div_pos (mul_pos hb (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hts))))) ht
  linarith

variable {W : World} {C : Contract W} {G : Finset W.Being} {lK lI : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

theorem captured_audit_not_justified_of_sharesGain {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
    {v : C.State → ι → ℝ} {lK lI : C.Law} {Made Missed : C.State → ι → Prop}
    (hK : Contract.Alloc C G lK I base v fun s i => Made s i)
    (hI : Contract.Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b) (hv : ∀ s, ∀ i ∈ I, v s i ≤ 0)
    (hcatch : ∃ s, ∃ i ∈ I, Made s i ∧ ¬ Missed s i ∧ v s i < 0) (hS : Contract.SharesGain C G lK lI) :
    ¬ C.Justified lK := by
  refine Contract.Alloc.not_justified_of_corrects_sharesGain hK hI hout (fun s i hi _ _ => hv s i hi)
    (fun s i _ h hn => absurd h.1 hn) ?_ hS
  obtain ⟨s, i, hi, hm, hn, hlt⟩ := hcatch
  exact ⟨s, i, hi, Or.inl ⟨hm, fun h => hn h.2, hlt⟩⟩

theorem captured_audit_not_justified {Made Missed : C.State → ι → Prop}
    (hK : Alloc C G lK I base v fun s i => Made s i) (hI : Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b) (hv : ∀ s, ∀ i ∈ I, v s i ≤ 0)
    (hcatch : ∃ s, ∃ i ∈ I, Made s i ∧ ¬ Missed s i ∧ v s i < 0)
    (hT : Contract.Transfers C G) (hf : lI ∈ C.feasible) : ¬ C.Justified lK  := by
  refine captured_audit_not_justified_of_sharesGain hK hI hout hv hcatch (hT.sharesGain hf ?_)
  refine (Alloc.waste_of hK hI hout (fun s i hi _ _ => hv s i hi) (fun s i _ h hn => absurd h.1 hn) ?_).le
  obtain ⟨s, i, hi, hm, hn, hlt⟩ := hcatch
  exact ⟨s, i, hi, Or.inl ⟨hm, fun h => hn h.2, hlt⟩⟩

end Auditors

section Funds

theorem fee_compounds {f₁ f₂ : ℝ} {T : ℕ} (h12 : f₂ < f₁) (h1 : f₁ < 1) (hT : T ≠ 0) :
    (1 - f₁) ^ T < (1 - f₂) ^ T :=
  pow_lt_pow_left₀ (by linarith) (by linarith) hT

theorem shrouded_naive_pays (c θ a : ℝ) : (c - θ * a) + a - c = (1 - θ) * a := by ring

theorem shrouded_soph_gains (c θ a : ℝ) : c - (c - θ * a) = θ * a := by ring

theorem shrouded_zero_sum (c θ a : ℝ) :
    θ * ((c - θ * a) + a - c) - (1 - θ) * (c - (c - θ * a)) = 0 ∧ (c - θ * a) + θ * a = c := by
  constructor <;> ring

variable {W : World} {C : Contract W}

theorem shrouded_not_justified {G : Finset W.Being} {lS lA : C.Law} {m : ℝ} (hA : lA ∈ C.feasible)
    (hR : Contract.Regressive C lS lA m) (hloss : ∃ s b, C.welfare lS s b < C.welfare lA s b)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lA s b)
    (hG : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lA s b) ≤ 0) : ¬ C.Justified lS :=
  Contract.not_justified_of_regressive hA hR hloss (Contract.netGain_nonpos hout hG)

theorem sure_ge_risky {φ : ℝ → ℝ} (hφ : Chooser φ) (a b : ℝ) : (φ a + φ b) / 2 ≤ φ ((a + b) / 2) := by
  have h := Contract.jensen2 hφ (a := a) (b := b) (p := 1 / 2) (by norm_num) (by norm_num)
  calc (φ a + φ b) / 2 = 1 / 2 * φ a + (1 - 1 / 2) * φ b := by ring
    _ ≤ φ (1 / 2 * a + (1 - 1 / 2) * b) := h
    _ = φ ((a + b) / 2) := by congr 1; ring

theorem hedge_sure (A : Bool → ℝ) (k : ℝ) (s : Bool) : (A s + (k - A s)) / 2 = k / 2 := by ring

theorem hedge_spread (A : Bool → ℝ) (k : ℝ) : |(k - A true) - (k - A false)| = |A true - A false| := by
  rw [show (k - A true) - (k - A false) = -(A true - A false) by ring, abs_neg]

def approvalValue (π g d e₁ e₂ : ℝ) : ℝ := π * (1 - e₁) * g - (1 - π) * e₂ * d

theorem approval_beats_ban_iff {π g d e₁ e₂ : ℝ} :
    0 < approvalValue π g d e₁ e₂ ↔ (1 - π) * e₂ * d < π * (1 - e₁) * g := by
  unfold approvalValue
  exact sub_pos

theorem self_approval_worse {π g d e₁ e₂ : ℝ} (hπ : π ≤ 1) (hd : 0 ≤ d) (he : e₂ ≤ 1) :
    approvalValue π g d e₁ 1 ≤ approvalValue π g d e₁ e₂ := by
  unfold approvalValue
  have : (1 - π) * e₂ * d ≤ (1 - π) * 1 * d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by linarith)) hd
  linarith

theorem insured_plan_risk_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) :
    0 < Finance.riskGain θ Rh Rs k ↔ k < Finance.kStar θ Rh Rs :=
  Finance.riskGain_pos_iff hθ

theorem funded_plan_deters {θ Rh Rs k : ℝ} (hθ : θ < 1) :
    Finance.riskGain θ Rh Rs k ≤ 0 ↔ Finance.kStar θ Rh Rs ≤ k :=
  Finance.riskGain_nonpos_iff hθ

end Funds

section Derivatives

variable {ι κ : Type*}

theorem ccp_le_bilateral (J : Finset ι) (K : Finset κ) (x : ι → κ → ℝ) :
    |∑ j ∈ J, ∑ k ∈ K, x j k| ≤ ∑ j ∈ J, |∑ k ∈ K, x j k| :=
  Finset.abs_sum_le_sum_abs _ _

theorem ccp_le_classes (J : Finset ι) (K : Finset κ) (x : ι → κ → ℝ) :
    |∑ j ∈ J, ∑ k ∈ K, x j k| ≤ ∑ k ∈ K, |∑ j ∈ J, x j k| := by
  rw [Finset.sum_comm]
  exact Finset.abs_sum_le_sum_abs _ _

theorem class_ccp_can_raise : |(1 : ℝ) + -1| < |(1 : ℝ)| + |(-1 : ℝ)| := by norm_num

variable {W : World} {C : Contract W} {G : Finset W.Being} {I : Finset ι} {base : C.State → ℝ}

theorem voluntary_clearing_not_justified_of_sharesGain {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : Alloc C G lV I base (fun s i => priv s i + ext s i - cost s i) fun s i => cost s i < priv s i)
    (hM : Alloc C G lM I base (fun s i => priv s i + ext s i - cost s i)
      fun s i => 0 < priv s i + ext s i - cost s i)
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lM s b)
    (herr : ∃ s, ∃ i ∈ I, priv s i ≤ cost s i ∧ cost s i < priv s i + ext s i)
    (hS : Contract.SharesGain C G lV lM) : ¬ C.Justified lV := by
  refine Contract.Alloc.not_justified_of_sharesGain hV hM hout ?_ hS
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact ⟨s, i, hi, Or.inr ⟨not_lt.2 h1, by linarith⟩⟩

theorem voluntary_clearing_not_justified {lV lM : C.Law} {priv ext cost : C.State → ι → ℝ}
    (hV : Alloc C G lV I base (fun s i => priv s i + ext s i - cost s i) fun s i => cost s i < priv s i)
    (hM : Alloc C G lM I base (fun s i => priv s i + ext s i - cost s i)
      fun s i => 0 < priv s i + ext s i - cost s i)
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lM s b)
    (herr : ∃ s, ∃ i ∈ I, priv s i ≤ cost s i ∧ cost s i < priv s i + ext s i)
    (hT : Contract.Transfers C G) (hf : lM ∈ C.feasible) : ¬ C.Justified lV  := by
  have herr' : ∃ s, ∃ i ∈ I, (cost s i < priv s i ∧ priv s i + ext s i - cost s i < 0) ∨
      (¬ cost s i < priv s i ∧ 0 < priv s i + ext s i - cost s i) := by
    obtain ⟨s, i, hi, h1, h2⟩ := herr
    exact ⟨s, i, hi, Or.inr ⟨not_lt.2 h1, by linarith⟩⟩
  exact voluntary_clearing_not_justified_of_sharesGain hV hM hout herr
    (hT.sharesGain hf (Alloc.waste hV hM hout herr').le)

theorem blanket_mandate_not_justified_of_sharesGain {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : Alloc C G lB I base v fun _ _ => True) (hM : Alloc C G lM I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lM s b) (herr : ∃ s, ∃ i ∈ I, v s i < 0)
    (hS : Contract.SharesGain C G lB lM) : ¬ C.Justified lB := by
  refine Contract.Alloc.not_justified_of_sharesGain hB hM hout ?_ hS
  obtain ⟨s, i, hi, h⟩ := herr
  exact ⟨s, i, hi, Or.inl ⟨trivial, h⟩⟩

theorem blanket_mandate_not_justified {lB lM : C.Law} {v : C.State → ι → ℝ}
    (hB : Alloc C G lB I base v fun _ _ => True) (hM : Alloc C G lM I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lM s b) (herr : ∃ s, ∃ i ∈ I, v s i < 0)
    (hT : Contract.Transfers C G) (hf : lM ∈ C.feasible) : ¬ C.Justified lB  := by
  have herr' : ∃ s, ∃ i ∈ I, (True ∧ v s i < 0) ∨ (¬ True ∧ 0 < v s i) := by
    obtain ⟨s, i, hi, h⟩ := herr
    exact ⟨s, i, hi, Or.inl ⟨trivial, h⟩⟩
  exact blanket_mandate_not_justified_of_sharesGain hB hM hout herr
    (hT.sharesGain hf (Alloc.waste hB hM hout herr').le)

theorem margin_deters_iff {θ Rh Rs k : ℝ} (hθ : θ < 1) :
    Finance.riskGain θ Rh Rs k ≤ 0 ↔ Finance.kStar θ Rh Rs ≤ k :=
  Finance.riskGain_nonpos_iff hθ

theorem split_clearing {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k k' : ℕ} (hk : 0 < k)
    (hkk : k < k') {p : ℝ} (hp : 0 < p) : (k' : ℝ) * (p * h (1 / k')) < k * (p * h (1 / k)) :=
  Bottlenecks.split_operators hT hk hkk hp

noncomputable def bcsSpread (lI lJ π J : ℝ) : ℝ := lJ * π * J / (lI + lJ * π)

theorem bcs_breakeven {lI lJ π J : ℝ} (hI : 0 < lI) (hJ : 0 ≤ lJ) (hπ : 0 ≤ π) :
    lI * bcsSpread lI lJ π J = lJ * π * (J - bcsSpread lI lJ π J) := by
  have hd : 0 < lI + lJ * π := by nlinarith
  unfold bcsSpread
  field_simp
  ring

theorem bcs_spread_pos {lI lJ π J : ℝ} (hI : 0 < lI) (hJ : 0 < lJ) (hπ : 0 < π) (hJump : 0 < J) :
    0 < bcsSpread lI lJ π J := by
  unfold bcsSpread
  have : 0 < lJ * π := mul_pos hJ hπ
  exact div_pos (mul_pos this hJump) (by linarith)

theorem batch_spread_zero (lI lJ J : ℝ) : bcsSpread lI lJ 0 J = 0 := by
  simp [bcsSpread]

theorem race_dissipates {N R c : ℝ} (hN : 0 < N) (h : R / N - c = 0) : N * c = R := by
  have : R / N = c := by linarith
  rw [← this]
  field_simp

theorem race_not_justified_of_sharesGain {lC lB : C.Law} {L : C.State → ℝ} (h : Contract.Burns C G lC lB L)
    (hS : Contract.SharesGain C G lC lB) : ¬ C.Justified lC :=
  h.not_justified_of_sharesGain hS

theorem race_not_justified {lC lB : C.Law} {L : C.State → ℝ} (h : Burns C G lC lB L)
    (hT : Contract.Transfers C G) (hf : lB ∈ C.feasible) : ¬ C.Justified lC :=
  race_not_justified_of_sharesGain h (hT.sharesGain hf h.waste.le)

end Derivatives

namespace Models

open Insolvency.Models (B mk3u mkT mkT_transfers mkT_zero_feasible mk3u_badMinority TLaw)
open Securities.Models (gated_pos gated_neg)

noncomputable def baseC : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, s, b => if s = 0 ∧ b = 0 then 9 else 10

noncomputable def costC : Fin 3 → ℝ := fun s => if s = 0 then 1 else 0

theorem burns_consistent :
    Burns (mkT baseC) Finset.univ (false, 0) (true, 0) costC ∧ Contract.Transfers (mkT baseC) Finset.univ ∧
    ¬ (mkT baseC).Justified (false, 0) ∧ BadMinority (mkT baseC) := by
  have hB : Burns (mkT baseC) Finset.univ (false, 0) (true, 0) costC := by
    refine ⟨fun _ b hb => absurd (Finset.mem_univ b) hb, fun s => ?_, fun s => ?_, ⟨0, ?_⟩⟩
    · show ∑ b, (baseC false s b + (0 : Fin 3 → B → ℝ) s b) =
        ∑ b, (baseC true s b + (0 : Fin 3 → B → ℝ) s b) - costC s
      fin_cases s <;> norm_num [baseC, costC, Fin.sum_univ_three]
    · unfold costC
      split_ifs <;> norm_num
    · norm_num [costC]
  exact ⟨hB, mkT_transfers baseC, circular_not_justified hB (mkT_transfers baseC) (mkT_zero_feasible baseC true),
    mk3u_badMinority⟩

theorem burns_cost_needed :
    (∀ s, Contract.total (mkT Securities.Models.baseA0) Finset.univ (false, 0) s =
      Contract.total (mkT Securities.Models.baseA0) Finset.univ (true, 0) s - 0) ∧
    Contract.Transfers (mkT Securities.Models.baseA0) Finset.univ ∧
    (mkT Securities.Models.baseA0).Justified (false, 0) ∧ BadMinority (mkT Securities.Models.baseA0) := by
  refine ⟨fun s => ?_, mkT_transfers _, Securities.Models.alloc_needed.2.2.1, mk3u_badMinority⟩
  show ∑ b, (Securities.Models.baseA0 false s b + (0 : Fin 3 → B → ℝ) s b) =
    ∑ b, (Securities.Models.baseA0 true s b + (0 : Fin 3 → B → ℝ) s b) - 0
  simp [Securities.Models.baseA0]

noncomputable def vP : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then -3 else 0

noncomputable def baseP : Bool → Fin 3 → B → ℝ
  | true, _, _ => 10
  | false, s, b => if s = 0 ∧ b = 0 then 7 else 10

theorem proxy_consistent :
    Alloc (mkT baseP) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP (fun _ _ => True) ∧
    Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP (fun _ _ => False) ∧
    ¬ (mkT baseP).Justified (false, 0) ∧ BadMinority (mkT baseP) := by
  have hP : Alloc (mkT baseP) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => True) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseP false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated True (vP s i)
    fin_cases s <;> simp +decide [baseP, vP, gated, Fin.sum_univ_three] <;> norm_num
  have hT : Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => False) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseP true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated False (vP s i)
    simp [baseP, gated]
    norm_num
  refine ⟨hP, hT, ?_, mk3u_badMinority⟩
  refine proxy_not_justified (Rich := fun _ => True) (Able := fun _ => False) hP hT
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (fun _ _ _ h => h.elim) (fun s _ _ _ => ?_)
    ⟨0, (), Finset.mem_univ _, Or.inl ⟨trivial, not_false, by norm_num [vP]⟩⟩ (mkT_transfers baseP)
    (mkT_zero_feasible baseP true)
  unfold vP
  split_ifs <;> norm_num

theorem audit_consistent :
    Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => True ∧ False) ∧
    ¬ (mkT baseP).Justified (false, 0) ∧ BadMinority (mkT baseP) := by
  have hI : Alloc (mkT baseP) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30) vP
      (fun _ _ => True ∧ False) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseP true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (True ∧ False) (vP s i)
    simp [baseP, gated]
    norm_num
  refine ⟨hI, captured_audit_not_justified (Made := fun _ _ => True) (Missed := fun _ _ => False)
    proxy_consistent.1 hI (fun _ b hb => absurd (Finset.mem_univ b) hb) (fun s _ _ => ?_)
    ⟨0, (), Finset.mem_univ _, trivial, not_false, by norm_num [vP]⟩ (mkT_transfers baseP)
    (mkT_zero_feasible baseP true), mk3u_badMinority⟩
  unfold vP
  split_ifs <;> norm_num

noncomputable def privC : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 1 else 0

noncomputable def extC : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 3 else 0

noncomputable def costCl : Fin 3 → Unit → ℝ := fun s _ => if s = 0 then 2 else 0

noncomputable def baseCl : Bool → Fin 3 → B → ℝ
  | true, s, b => if s = 0 ∧ b = 0 then 12 else 10
  | false, _, _ => 10

theorem clearing_consistent :
    Alloc (mkT baseCl) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => costCl s i < privC s i) ∧
    Alloc (mkT baseCl) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => 0 < privC s i + extC s i - costCl s i) ∧
    ¬ (mkT baseCl).Justified (false, 0) ∧ BadMinority (mkT baseCl) := by
  have hV : Alloc (mkT baseCl) Finset.univ (false, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => costCl s i < privC s i) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseCl false s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit), gated (costCl s i < privC s i) (privC s i + extC s i - costCl s i)
    fin_cases s <;> norm_num [baseCl, privC, costCl, gated]
  have hM : Alloc (mkT baseCl) Finset.univ (true, 0) (Finset.univ : Finset Unit) (fun _ => 30)
      (fun s i => privC s i + extC s i - costCl s i) (fun s i => 0 < privC s i + extC s i - costCl s i) := by
    refine ⟨fun s => ?_⟩
    show ∑ b, (baseCl true s b + (0 : Fin 3 → B → ℝ) s b) =
      30 + ∑ i ∈ (Finset.univ : Finset Unit),
        gated (0 < privC s i + extC s i - costCl s i) (privC s i + extC s i - costCl s i)
    fin_cases s <;> simp +decide [baseCl, privC, extC, costCl, gated, Fin.sum_univ_three] <;> norm_num
  refine ⟨hV, hM, voluntary_clearing_not_justified hV hM (fun _ b hb => absurd (Finset.mem_univ b) hb)
    ⟨0, (), Finset.mem_univ _, by norm_num [privC, costCl], by norm_num [privC, extC, costCl]⟩
    (mkT_transfers baseCl) (mkT_zero_feasible baseCl true), mk3u_badMinority⟩

noncomputable def wSH : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 6 else if b = 1 then 4 else 5
  | false, _, b => if b = 0 then 7 else if b = 1 then 3 else 5

noncomputable abbrev cSH : Contract Finance.Models.world := mk3u Bool Set.univ wSH

theorem shrouded_consistent : Contract.Regressive cSH false true 5 ∧ ¬ cSH.Justified false ∧
    cSH.Justified true ∧ BadMinority cSH := by
  have hR : Contract.Regressive cSH false true 5 := by
    intro s b
    show Contract.Sorted 5 (wSH false s b) (wSH true s b)
    unfold Contract.Sorted
    fin_cases b <;> norm_num [wSH]
  refine ⟨hR, shrouded_not_justified (G := Finset.univ) (Set.mem_univ _) hR
    ⟨0, 1, by show wSH false 0 1 < wSH true 0 1; norm_num [wSH]⟩
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (fun s => ?_), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk3u_badMinority⟩
  · show ∑ b, (1 : ℝ) * (wSH false s b - wSH true s b) ≤ 0
    norm_num [wSH, Fin.sum_univ_three]
  · cases l'
    · refine Contract.not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (4 : ℝ) ≤ wSH true s b
        fin_cases b <;> norm_num [wSH]
      · show wSH false 0 1 < 4
        norm_num [wSH]
    · exact Contract.superior_irrefl _

noncomputable def wSH0 : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 0 then 4 else if b = 1 then 6 else 5
  | false, _, _ => 5

noncomputable abbrev cSH0 : Contract Finance.Models.world := mk3u Bool Set.univ wSH0

theorem shrouded_needed : ¬ Contract.Regressive cSH0 false true 5 ∧ cSH0.Justified false ∧ BadMinority cSH0 := by
  refine ⟨fun hR => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk3u_badMinority⟩
  · have h := (hR 0 1).2
    have h1 : wSH0 false 0 1 < wSH0 true 0 1 := by norm_num [wSH0]
    have h2 := h h1
    norm_num [wSH0] at h2
  · cases l'
    · exact Contract.superior_irrefl _
    · refine Contract.not_superior_of_floor (t := 5) (fun s b => ?_) ⟨0, 0, ?_⟩
      · show (5 : ℝ) ≤ wSH0 false s b
        norm_num [wSH0]
      · show wSH0 true 0 0 < 5
        norm_num [wSH0]

end Models

@[deprecated (since := "2026-12-11")] alias Burns := Contract.Burns
@[deprecated (since := "2026-12-11")] alias Burns.waste := Contract.Burns.waste
@[deprecated (since := "2026-12-11")] alias Burns.not_justified := Contract.Burns.not_justified
@[deprecated (since := "2026-12-11")] alias Burns.not_superior := Contract.Burns.not_superior

end Lex.SecuritiesII
