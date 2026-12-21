import Lex.Insurance
import Lex.Family
import Lex.Lineages
import Lex.Insolvency
import Lex.SharesGain

open Finset Filter

namespace Lex.ContractsII

open Contract (PairNoBetter prefers_of_pair superior_of_pair sum_pair_le eventually_mem_pair total mass Transfers
  Redistributable not_justified_of_superior superior_of_paretoBetter exists_bad expect_le_of_floor superior_of_expect'
  expect_eq_lot cut_lt_min superior_asymm superior_irrefl not_justified_of_better sum_pair_lt_rest superior_of_pair_rest
  not_justified_of_insurable JointCost stands_of_harm exAnteFreedomStrict_of_harm)
open Lineages (ban_fails ban_not_in_order)
open Torts (bearerCost bearerCost_le bearerCost_lt by_control)

section Formation

def mailboxCost (ρ d q K : ℝ) : ℝ := ρ * d + q * K

def receiptCost (ρ d : ℝ) : ℝ := ρ * d + ρ * (2 * d)

theorem receipt_sub_mailbox (ρ d q K : ℝ) : receiptCost ρ d - mailboxCost ρ d q K = 2 * ρ * d - q * K := by
  unfold receiptCost mailboxCost; ring

theorem mailbox_le_iff {ρ d q K : ℝ} : mailboxCost ρ d q K ≤ receiptCost ρ d ↔ q * K ≤ 2 * ρ * d := by
  have h := receipt_sub_mailbox ρ d q K
  constructor <;> intro h' <;> linarith

theorem mailbox_lt_iff {ρ d q K : ℝ} : mailboxCost ρ d q K < receiptCost ρ d ↔ q * K < 2 * ρ * d := by
  have h := receipt_sub_mailbox ρ d q K
  constructor <;> intro h' <;> linarith

theorem mailbox_far {ρ q K : ℝ} (hρ : 0 < ρ) :
    ∃ d₀, ∀ d, d₀ < d → mailboxCost ρ d q K < receiptCost ρ d := by
  refine ⟨q * K / (2 * ρ), fun d hd => mailbox_lt_iff.2 ?_⟩
  rw [div_lt_iff₀ (by linarith)] at hd
  nlinarith

end Formation

section Disclosure

noncomputable def infoNet (R V k : ℝ) : ℝ := if k < R then V - k else 0

theorem infoNet_efficient_iff {R V : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V) :
    (∀ k, 0 ≤ k → infoNet R V k = infoNet V V k) ↔ R = V := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e := h R hR
      unfold infoNet at e
      rw [ite_eq_right (lt_irrefl R), ite_eq_left hlt] at e
      linarith
    · have e := h ((V + R) / 2) (by linarith)
      unfold infoNet at e
      rw [ite_eq_left (by linarith : (V + R) / 2 < R), ite_eq_right (not_lt.2 (by linarith))] at e
      linarith
  · rintro rfl _ _
    rfl

theorem kronman {V k : ℝ} (hk : 0 < k) (hkV : k < V) : infoNet 0 V k < infoNet V V k := by
  unfold infoNet
  rw [ite_eq_right (not_lt.2 hk.le), ite_eq_left hkV]
  linarith

theorem redistributive_waste {T k : ℝ} (hk : 0 < k) (hkT : k < T) : infoNet T 0 k < infoNet 0 0 k := by
  unfold infoNet
  rw [ite_eq_left hkT, ite_eq_right (not_lt.2 hk.le)]
  linarith

theorem seller_noDuty_inefficient {V T : ℝ} (hV : 0 ≤ V) (hT : 0 < T) :
    ∃ k, 0 ≤ k ∧ infoNet (V + T) V k < infoNet V V k := by
  refine ⟨V + T / 2, by linarith, ?_⟩
  unfold infoNet
  rw [ite_eq_left (by linarith : V + T / 2 < V + T), ite_eq_right (not_lt.2 (by linarith))]
  linarith

variable {W : World} {C : Contract W} {x y : W.Being}

structure KnownMistake (C : Contract W) (x y : W.Being) (lE lV : C.Law) (t : C.State → ℝ) : Prop where
  knower : ∀ s, C.welfare lV s x = C.welfare lE s x - t s
  mistaken : ∀ s, C.welfare lV s y = C.welfare lE s y + t s
  nonneg : ∀ s, 0 ≤ t s
  means : ∀ s, C.welfare lE s y ≤ C.welfare lE s x - t s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lE s b ≤ C.welfare lV s b
  occurs : ∃ s, 0 < t s ∧ C.welfare lE s y + t s ≤ C.welfare lE s x - t s

theorem KnownMistake.superior {lE lV : C.Law} {t : C.State → ℝ} (h : KnownMistake C x y lE lV t) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) : C.Superior lV lE :=
  Contract.transfer_superior hxy hch h.knower h.mistaken h.nonneg h.means h.rest h.occurs

theorem KnownMistake.not_justified {lE lV : C.Law} {t : C.State → ℝ} (h : KnownMistake C x y lE lV t)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hf : lV ∈ C.feasible) : ¬ C.Justified lE :=
  not_justified_of_superior hf (h.superior hxy hch)

structure LossyTransfer (C : Contract W) (x y : W.Being) (lE lV : C.Law) (when : C.State → Prop) : Prop where
  loser : ∀ s, when s → C.welfare lE s y ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  loss : ∀ s, when s → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y
  other : ∀ s, ¬ when s → C.welfare lE s x ≤ C.welfare lV s x ∧ C.welfare lE s y ≤ C.welfare lV s y
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lE s b ≤ C.welfare lV s b
  occurs : ∃ s, when s

theorem LossyTransfer.superior {lE lV : C.Law} {when : C.State → Prop} (h : LossyTransfer C x y lE lV when)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) : C.Superior lV lE := by
  classical
  refine superior_of_pair hxy hch (fun s => ?_) h.rest ?_
  · by_cases hs : when s
    · exact Or.inr ⟨Or.inl (h.loser s hs), (h.loss s hs).le⟩
    · exact Or.inl (h.other s hs)
  · obtain ⟨s, hs⟩ := h.occurs
    exact ⟨s, h.loss s hs⟩

theorem LossyTransfer.not_justified {lE lV : C.Law} {when : C.State → Prop} (h : LossyTransfer C x y lE lV when)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hf : lV ∈ C.feasible) : ¬ C.Justified lE :=
  not_justified_of_superior hf (h.superior hxy hch)

end Disclosure

section Inalienability

theorem vote_market_externality {m n : ℕ} {h : ℝ} (hmn : m < n) (hh : 0 < h) :
    ∃ g p : ℝ, h ≤ p ∧ (m : ℝ) * p ≤ g ∧ g - n * h < 0 := by
  refine ⟨m * h, h, le_rfl, le_rfl, ?_⟩
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  nlinarith

theorem breakEven_lt_of_lt {p p' ρ : ℝ} (hρ : ρ < 1) (hpp : p < p') (hp' : p' < 1) :
    Insolvency.breakEven p ρ < Insolvency.breakEven p' ρ := by
  unfold Insolvency.breakEven
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - p' := by linarith
  have h3 : (1 - p * ρ) / (1 - p) < (1 - p' * ρ) / (1 - p') := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [mul_pos (sub_pos.2 hpp) (sub_pos.2 hρ)]
  linarith

theorem cap_refuses_riskier {p p' ρ r : ℝ} (hρ : ρ < 1) (hpp : p < p') (hp' : p' < 1)
    (href : r < Insolvency.breakEven p ρ) : r < Insolvency.breakEven p' ρ :=
  href.trans (breakEven_lt_of_lt hρ hpp hp')

variable {W : World} {C : Contract W}

structure ThirdPartyHarm (C : Contract W) (x y z k : W.Being) (lT lV : C.Law) : Prop where
  pair : ∀ s, PairNoBetter C lT lV x y s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lT s b ≤ C.welfare lV s b
  harm : ∀ s, C.bad s k → C.welfare lT s z < C.welfare lV s z

variable {x y z k : W.Being} {lT lV : C.Law}

theorem ThirdPartyHarm.superior (h : ThirdPartyHarm C x y z k lT lV) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hch : C.chance x = C.chance y) (hk : W.actor k) : C.Superior lV lT := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hk
  exact superior_of_pair_rest hxy hzx hzy hch h.pair h.rest (h.harm s hs)

theorem ThirdPartyHarm.not_justified (h : ThirdPartyHarm C x y z k lT lV) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) (hch : C.chance x = C.chance y) (hk : W.actor k) (hf : lV ∈ C.feasible) : ¬ C.Justified lT :=
  not_justified_of_superior hf (h.superior hxy hzx hzy hch hk)

structure CapRations (C : Contract W) (b : W.Being) (lC lF : C.Law) : Prop where
  le : ∀ s c, C.welfare lC s c ≤ C.welfare lF s c
  gain : ∃ s, C.welfare lC s b < C.welfare lF s b

theorem CapRations.not_justified {b : W.Being} {lC lF : C.Law} (h : CapRations C b lC lF) (hf : lF ∈ C.feasible) :
    ¬ C.Justified lC := by
  obtain ⟨s, hs⟩ := h.gain
  exact not_justified_of_better hf h.le ⟨s, b, hs⟩

end Inalienability

section Remedies

theorem penalty_signals {qL qH S v : ℝ} (hq : qL < qH) (hS : v < S) :
    ∃ Δ, qL * (S - v) < Δ ∧ Δ < qH * (S - v) := by
  refine ⟨(qL + qH) / 2 * (S - v), ?_, ?_⟩ <;> nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hS)]

theorem expectation_blocks_none {P d cI cE : ℝ} (hd : d ≤ P - cI) (hE : cE < cI) : cE ≤ P - d := by linarith

theorem penalty_blocks {P d cI : ℝ} (hd : P - cI < d) : ∃ cE, cE < cI ∧ P - d < cE :=
  ⟨(P - d + cI) / 2, by linarith, by linarith⟩

end Remedies

section Impossibility

variable {W : World} {C : Contract W}

theorem superiorRiskBearer_of_sharesSure {G : Finset W.Being} {lY lX : C.Law} {y : W.Being}
    (hS : Contract.SharesSure C G lY lX) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  hS.not_justified_of_risk hout hy hrisk

theorem superiorRiskBearer {G : Finset W.Being} {lY lX : C.Law} {τ : ℝ} {y : W.Being} (hT : Transfers C G)
    (hf : lX ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hsure : ∀ s, total C G lX s = τ) (hmean : ∑ s ∈ C.states, C.prob s * total C G lY s ≤ mass C * τ)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY := by
  have : Nonempty C.State := ⟨s₁⟩
  exact superiorRiskBearer_of_sharesSure (hT.sharesSure hf hsure hmean) hout hy hrisk

end Impossibility

section Defaults

theorem majoritarian {μ k : ℝ} (hk : 0 ≤ k) (hμ : 1 / 2 ≤ μ) : (1 - μ) * k ≤ μ * k := by nlinarith

theorem pooling_loss {θ Lh Ll eh el : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {p : ℝ → ℝ}
    (heh : ∀ a, eh ≤ a + p a * Lh) (hel : ∀ a, el ≤ a + p a * Ll) (a : ℝ) :
    θ * eh + (1 - θ) * el ≤ a + p a * (θ * Lh + (1 - θ) * Ll) := by
  have e : a + p a * (θ * Lh + (1 - θ) * Ll) = θ * (a + p a * Lh) + (1 - θ) * (a + p a * Ll) := by ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left (heh a) h0
  have h3 := mul_le_mul_of_nonneg_left (hel a) (by linarith : (0 : ℝ) ≤ 1 - θ)
  linarith

theorem hadley_le_of_free {θ Lh Ll eh el : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {p : ℝ → ℝ}
    (heh : ∀ a, eh ≤ a + p a * Lh) (hel : ∀ a, el ≤ a + p a * Ll) (a : ℝ) {cd : ℝ}
    (hcd : θ * cd ≤ a + p a * (θ * Lh + (1 - θ) * Ll) - (θ * eh + (1 - θ) * el)) :
    θ * eh + (1 - θ) * el + θ * cd ≤ a + p a * (θ * Lh + (1 - θ) * Ll) ∧
      θ * eh + (1 - θ) * el + θ * 0 ≤ a + p a * (θ * Lh + (1 - θ) * Ll) := by
  have := pooling_loss h0 h1 heh hel a
  constructor <;> linarith

variable {W : World} {C : Contract W}

theorem unlimited_hides {l : C.Law} {s : C.State} {b : W.Being} {tell hide : C.Action} {p cd : ℝ}
    (h : Contract.Choice C l s b tell hide p (-cd)) (hb : W.actor b) (hs : C.selfish s b) (hcd : 0 < cd) :
    C.act l s b ≠ tell :=
  h.declines hb hs (by linarith)

theorem hadley_tells {l : C.Law} {s : C.State} {b : W.Being} {tell hide : C.Action} {p cd G : ℝ}
    (h : Contract.Choice C l s b tell hide p (G - cd)) (hb : W.actor b) (hs : C.selfish s b) (hG : cd < G) :
    C.act l s b ≠ hide :=
  h.takes hb hs (by linarith)

end Defaults

section Modification

noncomputable def relSurplus (adapt share G k : ℝ) : ℝ := adapt + if k ≤ share * G then G - k else 0

theorem holdup_underinvests {β G k A : ℝ} (hk : (1 - β) * G < k) (hkG : k < G) :
    relSurplus A (1 - β) G k < relSurplus A 1 G k := by
  unfold relSurplus
  rw [ite_eq_right (not_le.2 hk), ite_eq_left (by linarith : k ≤ 1 * G)]
  linarith

theorem duress_test_best {β G k A : ℝ} (hβ : 0 ≤ β) (hG : 0 ≤ G) (hA : 0 ≤ A) :
    relSurplus A (1 - β) G k ≤ relSurplus A 1 G k ∧ relSurplus 0 1 G k ≤ relSurplus A 1 G k := by
  constructor
  · unfold relSurplus
    have hle : (1 - β) * G ≤ 1 * G := by nlinarith [mul_nonneg hβ hG]
    split_ifs <;> linarith
  · unfold relSurplus
    linarith

theorem duress_test_strict {β G k A : ℝ} (hk : (1 - β) * G < k) (hkG : k < G) (hA : 0 < A) :
    relSurplus A (1 - β) G k < relSurplus A 1 G k ∧ relSurplus 0 1 G k < relSurplus A 1 G k := by
  refine ⟨holdup_underinvests hk hkG, ?_⟩
  unfold relSurplus
  linarith

end Modification

section Gifts

theorem form_option {u0 α R e h f : ℝ} :
    u0 ≤ max u0 (u0 + α * R - e * h - f) ∧ (f < α * R - e * h → u0 < max u0 (u0 + α * R - e * h - f)) :=
  ⟨le_max_left _ _, fun hlt => lt_max_of_lt_right (by linarith)⟩

theorem reliance_minimal {w0 r g : ℝ} (hr : 0 < r) (hrg : r ≤ g) :
    w0 - r < w0 ∧ w0 - r + r = w0 ∧ w0 - r + r ≤ w0 - r + g :=
  ⟨by linarith, by ring, by linarith⟩

end Gifts

section Payments

theorem finality_cheaper_iff {ε e φ F r : ℝ} :
    -(ε * e) + (φ * F + (ε + φ) * r) ≥ 0 ↔ ε * e ≤ φ * F + (ε + φ) * r := by
  constructor <;> intro h <;> linarith

end Payments

namespace Models

open Worlds.Kinds (B worldK mkF mkF_badMinority mkF_expect mkF_valueP mkF_value PLaw pW mkP mkP_transfers)

noncomputable def vW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 0 then (if b = 0 then -2 else if b = 1 then 1 else -1) else 0

def freeBut (who : B) (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ b ≠ who

noncomputable abbrev cV : Contract worldK := mkF Bool Set.univ vW (freeBut 1)

theorem eq_of_not_freeBut {who b : B} (h : ¬ freeBut who false b ()) : b = who := by
  by_contra hb
  exact h (Or.inr hb)

theorem votes_model :
    ThirdPartyHarm cV 0 1 2 0 true false ∧ cV.Superior false true ∧ ¬ cV.Justified true ∧ cV.Justified false ∧
      cV.ExAnteFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false ∧ BadMinority cV := by
  have hT : ThirdPartyHarm cV 0 1 2 0 true false := by
    refine ⟨fun s => ?_, fun s b hb0 hb1 => ?_, fun s hs => ?_⟩
    · show (vW true s 0 ≤ vW false s 0 ∧ vW true s 1 ≤ vW false s 1) ∨
        ((vW true s 1 ≤ vW false s 0 ∧ vW true s 1 ≤ vW false s 1 ∨
          vW true s 0 ≤ vW false s 0 ∧ vW true s 0 ≤ vW false s 1) ∧
          vW true s 0 + vW true s 1 ≤ vW false s 0 + vW false s 1)
      fin_cases s <;> norm_num [vW]
    · show vW true s b ≤ vW false s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      fin_cases s <;> norm_num [vW]
    · have hs0 : s = 0 := hs
      subst hs0
      show vW true 0 2 < vW false 0 2
      norm_num [vW]
  have hsup : cV.Superior false true := hT.superior (by decide) (by decide) (by decide) rfl trivial
  refine ⟨hT, hsup, not_justified_of_superior (Set.mem_univ _) hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact superior_asymm hsup
  · refine exAnteFreedomStrict_of_harm (t := 0) (fun s c => ?_) (fun b u hu _ => ?_)
    · show (0 : ℝ) ≤ vW false s c
      simp [vW]
    · have hb : b = 1 := eq_of_not_freeBut hu
      subst hb
      exact ⟨0, 2, Or.inl (by decide), by show vW true 0 2 < 0; norm_num [vW]⟩

noncomputable def vW2 : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 0 ∧ b ≠ 2 then 1 else 0

noncomputable abbrev cV2 : Contract worldK := mkF Bool Set.univ vW2 (freeBut 1)

theorem votes_no_harm : ¬ ThirdPartyHarm cV2 0 1 2 0 true false ∧ ¬ cV2.Justified false ∧ BadMinority cV2 := by
  refine ⟨fun h => ?_, not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩,
    mkF_badMinority⟩
  · have := h.harm 0 rfl
    revert this
    show ¬ vW2 true 0 2 < vW2 false 0 2
    norm_num [vW2]
  · show vW2 false s b ≤ vW2 true s b
    simp only [vW2]
    split_ifs <;> norm_num
  · show vW2 false 0 0 < vW2 true 0 0
    norm_num [vW2]

noncomputable def oW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if b = 0 then (if s = 1 then -3 else 1) else 0

noncomputable abbrev cO : Contract worldK := mkF Bool Set.univ oW (freeBut 0)

def oLib (compt : Fin 3 → B → Prop) : Liberties cO where
  lift _ _ _ := true
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  competent := compt
  exact l b x hx _ :=
    { frees := Or.inl rfl
      free_else := fun c y hc => iff_of_true (Or.inl rfl)
        (Or.inr fun e => hx (Or.inr fun e' => hc ⟨e.trans e'.symm, Subsingleton.elim _ _⟩))
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _

def noSur : Bool → B → Unit → Prop := fun _ _ _ => False

theorem organs_veil : cO.Superior false true := by
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ⟨0, ?_⟩
  · by_cases hb : b = 0
    · subst hb
      refine expect_le_of_floor (x := 0) (fun s => ?_) ?_ hφ
      · show (0 : ℝ) ≤ oW false s 0
        simp [oW]
      · show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * oW true s 0 ≤
          (∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * 0
        norm_num [oW, Fin.sum_univ_three]
    · rw [mkF_expect, mkF_expect]
      apply le_of_eq
      simp [oW, hb]
  · rw [mkF_expect, mkF_expect]
    norm_num [oW, Fin.sum_univ_three]

theorem organs_rules_override_veil :
    Lineages.ProtectsNoOne cO (fun _ _ => True) false true 0 ∧ cO.Justified false ∧ ¬ cO.Justified true ∧
      false ∉ Contract.PaternalismRules cO (oLib fun _ _ => True) noSur noSur ∧
      cO.JustifiedWithin (Contract.PaternalismRules cO (oLib fun _ _ => True) noSur noSur) true ∧
      BadMinority cO := by
  have hP0 : Lineages.ProtectsNoOne cO (fun _ _ => True) false true 0 := by
    refine ⟨fun s c hc => ?_, fun s hs => absurd trivial hs⟩
    show oW false s c ≤ oW true s c
    simp [oW, hc]
  have hout : false ∉ Contract.PaternalismRules cO (oLib fun _ _ => True) noSur noSur :=
    Lineages.not_mem_paternalismRules (oLib fun _ _ => True) (l := false) (b := 0) (x := ())
      (fun h => by rcases h with h | h <;> simp_all) (Set.mem_univ _) hP0
  refine ⟨hP0, ⟨Set.mem_univ _, fun l' _ => ?_⟩, not_justified_of_superior (Set.mem_univ _) organs_veil, hout,
    ⟨Set.mem_univ _, Contract.mem_paternalismRules_of_free _ (fun _ _ => Or.inl rfl), fun l' _ hl' => ?_⟩,
    mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact superior_asymm organs_veil
  · cases l'
    · exact absurd hl' hout
    · exact superior_irrefl _

def noSoft : Fin 3 → B → Prop := fun s b => ¬ (b = 0 ∧ s = 1)

theorem organs_soft_needed :
    ¬ Lineages.ProtectsNoOne cO noSoft false true 0 ∧
      false ∈ Contract.PaternalismRules cO (oLib noSoft) noSur noSur := by
  refine ⟨fun h => ?_, ⟨?_, fun _ _ _ h => h.elim⟩⟩
  · have h1 := h.2 1 (by simp [noSoft])
    revert h1
    show ¬ oW false 1 0 ≤ oW true 1 0
    norm_num [oW]
  · refine exAnteFreedomStrict_of_harm (t := 0) (fun s c => ?_) (fun b u hu _ => ?_)
    · show (0 : ℝ) ≤ oW false s c
      simp [oW]
    · have hb : b = 0 := eq_of_not_freeBut hu
      subst hb
      exact ⟨1, 0, Or.inr (by show ¬ noSoft 1 0; simp [noSoft]), by show oW true 1 0 < 0; norm_num [oW]⟩

noncomputable def uW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, _, b => if b = 0 then 1 else 0

noncomputable abbrev cU : Contract worldK := mkF Bool Set.univ uW (freeBut 0)

theorem usury_model :
    CapRations cU 0 false true ∧ ¬ cU.Justified false ∧
      (¬ cU.WeighedFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false ∧
        ¬ cU.ExAnteFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false) ∧ BadMinority cU := by
  have hC : CapRations cU 0 false true := by
    refine ⟨fun s c => ?_, ⟨0, ?_⟩⟩
    · show uW false s c ≤ uW true s c
      simp only [uW]
      split_ifs <;> norm_num
    · show uW false 0 0 < uW true 0 0
      norm_num [uW]
  refine ⟨hC, hC.not_justified (Set.mem_univ _),
    ban_fails (b := 0) (z := ()) (fun h => by rcases h with h | h <;> simp_all) (Set.mem_univ _)
      ⟨fun s c _ => hC.le s c, fun s hs => absurd trivial hs⟩, mkF_badMinority⟩

noncomputable def mW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 1 then (if b = 0 then 1 else if b = 1 then -2 else 0) else 0

noncomputable abbrev cM : Contract worldK := mkF Bool Set.univ mW (freeBut 0)

theorem manipulation_model :
    LossyTransfer cM 0 1 true false (fun s => s = 1) ∧ cM.Superior false true ∧ ¬ cM.Justified true ∧
      cM.Justified false ∧ cM.ExAnteFreedomStrict (fun _ _ => True) (fun _ _ _ => true) false ∧
      BadMinority cM := by
  have hL : LossyTransfer cM 0 1 true false (fun s => s = 1) := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b hb0 hb1 => ?_, ⟨1, rfl⟩⟩
    · subst hs
      show mW true 1 1 ≤ mW false 1 0 ∧ mW true 1 1 ≤ mW false 1 1
      norm_num [mW]
    · subst hs
      show mW true 1 0 + mW true 1 1 < mW false 1 0 + mW false 1 1
      norm_num [mW]
    · show mW true s 0 ≤ mW false s 0 ∧ mW true s 1 ≤ mW false s 1
      simp [mW, hs]
    · show mW true s b ≤ mW false s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      fin_cases s <;> norm_num [mW]
  have hsup : cM.Superior false true := hL.superior (by decide) rfl
  refine ⟨hL, hsup, not_justified_of_superior (Set.mem_univ _) hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_, mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · exact superior_asymm hsup
  · refine exAnteFreedomStrict_of_harm (t := 0) (fun s c => ?_) (fun b u hu _ => ?_)
    · show (0 : ℝ) ≤ mW false s c
      simp [mW]
    · have hb : b = 0 := eq_of_not_freeBut hu
      subst hb
      exact ⟨1, 1, Or.inl (by decide), by show mW true 1 1 < 0; norm_num [mW]⟩

noncomputable def mW2 : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 1 ∧ b ≠ 2 then 1 else 0

noncomputable abbrev cM2 : Contract worldK := mkF Bool Set.univ mW2 (freeBut 0)

theorem manipulation_informs :
    ¬ LossyTransfer cM2 0 1 true false (fun s => s = 1) ∧ ¬ cM2.Justified false ∧ BadMinority cM2 := by
  refine ⟨fun h => ?_, not_justified_of_better (l' := true) (Set.mem_univ _) (fun s b => ?_) ⟨1, 0, ?_⟩,
    mkF_badMinority⟩
  · have h1 := h.loss 1 rfl
    revert h1
    show ¬ mW2 true 1 0 + mW2 true 1 1 < mW2 false 1 0 + mW2 false 1 1
    norm_num [mW2]
  · show mW2 false s b ≤ mW2 true s b
    simp only [mW2]
    split_ifs <;> norm_num
  · show mW2 false 1 0 < mW2 true 1 0
    norm_num [mW2]

noncomputable def kW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if s = 0 then (if b = 0 then 1 else if b = 1 then -1 else 0) else 0

noncomputable def kt : Fin 3 → ℝ := fun s => if s = 0 then 1 else 0

noncomputable abbrev cK : Contract worldK := mkF Bool Set.univ kW fun _ _ _ => True

theorem mistake_model :
    KnownMistake cK 0 1 true false kt ∧ cK.Superior false true ∧ ¬ cK.Justified true ∧ BadMinority cK := by
  have hK : KnownMistake cK 0 1 true false kt := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, ⟨0, ?_, ?_⟩⟩
    · show kW false s 0 = kW true s 0 - kt s
      fin_cases s <;> norm_num [kW, kt]
    · show kW false s 1 = kW true s 1 + kt s
      fin_cases s <;> norm_num [kW, kt]
    · show (0 : ℝ) ≤ if s = 0 then 1 else 0
      split_ifs <;> norm_num
    · show kW true s 1 ≤ kW true s 0 - kt s
      fin_cases s <;> norm_num [kW, kt]
    · show kW true s b ≤ kW false s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      fin_cases s <;> norm_num [kW]
    · show (0 : ℝ) < kt 0
      norm_num [kt]
    · show kW true 0 1 + kt 0 ≤ kW true 0 0 - kt 0
      norm_num [kW, kt]
  have hsup : cK.Superior false true := hK.superior (by decide) rfl
  exact ⟨hK, hsup, not_justified_of_superior (Set.mem_univ _) hsup, mkF_badMinority⟩

noncomputable def kW2 : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then -2 else if b = 1 then 5 else 0
  | true, s, b => if b = 0 then (if s = 0 then -1 else -2) else if b = 1 then (if s = 0 then 4 else 5) else 0

noncomputable abbrev cK2 : Contract worldK := mkF Bool Set.univ kW2 fun _ _ _ => True

theorem mistake_richer :
    ¬ KnownMistake cK2 0 1 true false kt ∧ ¬ cK2.Superior false true ∧ BadMinority cK2 := by
  refine ⟨fun h => ?_, ?_, mkF_badMinority⟩
  · have h1 := h.means 0
    revert h1
    show ¬ kW2 true 0 1 ≤ kW2 true 0 0 - kt 0
    norm_num [kW2, kt]
  · refine Contract.not_superior_of_lt (chooser_min (-1)) (Filter.Eventually.of_forall fun T => ?_)
    rw [mkF_value, mkF_value]
    norm_num [Fin.sum_univ_three, kW2, min_def]

noncomputable def hBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 4 else if b = 1 then 3 else 0
  | true, _, b => if b = 0 then 4 else if b = 1 then 4 else 0

theorem hadley_model :
    JointCost (mkP hBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 2) ∧
      ¬ (mkP hBase).Justified (false, 0) ∧ BadMinority (mkP hBase) := by
  have hJ : JointCost (mkP hBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW hBase (false, 0) s 0 + pW hBase (false, 0) s 1 = 10 - 3
      norm_num [pW, hBase]
    · show pW hBase (true, 0) s 0 + pW hBase (true, 0) s 1 = 10 - 2
      norm_num [pW, hBase]
    · show pW hBase (false, 0) s b ≤ pW hBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, hBase]
  exact ⟨hJ, hJ.not_justified (by decide) (mkP_transfers hBase) (Set.mem_univ _) (fun _ => by norm_num)
    ⟨0, by norm_num⟩, Worlds.Kinds.mk_badMinority⟩

noncomputable def hnW : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 2 then 0 else 7 / 2
  | true, _, b => if b = 0 then 8 else 0

noncomputable abbrev cHN : Contract worldK := mkF Bool Set.univ hnW fun _ _ _ => True

theorem hadley_no_transfers :
    JointCost cHN 0 1 false true (fun _ => 10) (fun _ => 3) (fun _ => 2) ∧ cHN.Justified false ∧
      cHN.Justified true ∧ BadMinority cHN := by
  have hJ : JointCost cHN 0 1 false true (fun _ => 10) (fun _ => 3) (fun _ => 2) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show hnW false s 0 + hnW false s 1 = 10 - 3
      norm_num [hnW]
    · show hnW true s 0 + hnW true s 1 = 10 - 2
      norm_num [hnW]
    · show hnW false s b ≤ hnW true s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [hnW]
  refine ⟨hJ, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · refine Contract.not_superior_of_floorOn (G := {0, 1}) (t := 7 / 2) (fun s b hb => ?_) (fun s b hb => ?_)
        ⟨0, 1, by simp, ?_⟩
      · have hb2 : b = 2 := by
          fin_cases b <;> simp_all
        subst hb2
        show hnW true s 2 = hnW false s 2
        norm_num [hnW]
      · show (7 / 2 : ℝ) ≤ hnW false s b
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> norm_num [hnW]
      · show hnW true 0 1 < 7 / 2
        norm_num [hnW]
  · cases l'
    · exact hJ.not_superior (by decide) rfl (fun _ => by norm_num) ⟨0, by norm_num⟩
    · exact superior_irrefl _

noncomputable def fBase : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 2 then 0 else if s = 0 then 2 else 5
  | true, _, b => if b = 0 then 5 else if b = 1 then 4 else 0

noncomputable def fCost (s : Fin 3) : ℝ := if s = 0 then 6 else 0

theorem form_model :
    JointCost (mkP fBase) 0 1 (false, 0) (true, 0) (fun _ => 10) fCost (fun _ => 1) ∧
      ¬ (mkP fBase).Justified (false, 0) ∧ BadMinority (mkP fBase) := by
  have hJ : JointCost (mkP fBase) 0 1 (false, 0) (true, 0) (fun _ => 10) fCost
      (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW fBase (false, 0) s 0 + pW fBase (false, 0) s 1 = 10 - fCost s
      fin_cases s <;> norm_num [pW, fBase, fCost]
    · show pW fBase (true, 0) s 0 + pW fBase (true, 0) s 1 = 10 - 1
      norm_num [pW, fBase]
    · show pW fBase (false, 0) s b ≤ pW fBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, fBase]
  refine ⟨hJ, hJ.not_justified_of_mean (by decide) (mkP_transfers fBase) (Set.mem_univ _) (k := 10)
    (fun _ => rfl) (fun _ => rfl) ?_, Worlds.Kinds.mk_badMinority⟩
  show (∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * 1 <
    ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * fCost s
  norm_num [Fin.sum_univ_three, fCost]

noncomputable def rBase : Bool → Fin 3 → B → ℝ
  | true, _, b => if b = 2 then 0 else 5
  | false, s, b => if b = 0 then 5 else if b = 1 then (if s = 0 then 3 else 6) else 0

theorem risk_model : ¬ (mkP rBase).Justified (false, 0) ∧ BadMinority (mkP rBase) := by
  refine ⟨superiorRiskBearer (G := {0, 1}) (τ := 10) (y := 1) (s₁ := 0) (s₂ := 1) (mkP_transfers rBase)
    (lX := (true, 0)) (Set.mem_univ _) (fun s b hb => ?_) (fun s => ?_) ?_ (by simp) ?_,
    Worlds.Kinds.mk_badMinority⟩
  · have hb2 : b = 2 := by
      fin_cases b <;> simp_all
    subst hb2
    show pW rBase (false, 0) s 2 ≤ pW rBase (true, 0) s 2
    norm_num [pW, rBase]
  · show ∑ b ∈ ({0, 1} : Finset B), pW rBase (true, 0) s b = 10
    rw [Finset.sum_pair (by decide : (0 : B) ≠ 1)]
    norm_num [pW, rBase]
  · show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * ∑ b ∈ ({0, 1} : Finset B), pW rBase (false, 0) s b ≤
      (∑ _s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ)) * 10
    simp only [Finset.sum_pair (by decide : (0 : B) ≠ 1), Fin.sum_univ_three]
    norm_num [pW, rBase]
  · show pW rBase (false, 0) 0 1 ≠ pW rBase (false, 0) 1 1
    norm_num [pW, rBase]

@[deprecated (since := "2026-12-11")] alias mkF := Worlds.Kinds.mkF
@[deprecated (since := "2026-12-11")] alias mkF_badMinority := Worlds.Kinds.mkF_badMinority
@[deprecated (since := "2026-12-11")] alias mkF_expect := Worlds.Kinds.mkF_expect
@[deprecated (since := "2026-12-11")] alias mkF_valueP := Worlds.Kinds.mkF_valueP
@[deprecated (since := "2026-12-11")] alias mkF_value := Worlds.Kinds.mkF_value
@[deprecated (since := "2026-12-11")] alias PLaw := Worlds.Kinds.PLaw
@[deprecated (since := "2026-12-11")] alias pW := Worlds.Kinds.pW
@[deprecated (since := "2026-12-11")] alias mkP := Worlds.Kinds.mkP
@[deprecated (since := "2026-12-11")] alias mkP_transfers := Worlds.Kinds.mkP_transfers

end Models

@[deprecated (since := "2026-12-11")] alias sum_pair_lt_rest := Contract.sum_pair_lt_rest
@[deprecated (since := "2026-12-11")] alias superior_of_pair_rest := Contract.superior_of_pair_rest
@[deprecated (since := "2026-12-11")] alias not_justified_of_insurable := Contract.not_justified_of_insurable
@[deprecated (since := "2026-12-11")] alias JointCost := Contract.JointCost
@[deprecated (since := "2026-12-11")] alias JointCost.not_justified := Contract.JointCost.not_justified
@[deprecated (since := "2026-12-11")] alias JointCost.not_superior := Contract.JointCost.not_superior
@[deprecated (since := "2026-12-11")] alias JointCost.not_justified_of_mean := Contract.JointCost.not_justified_of_mean
@[deprecated (since := "2026-12-11")] alias stands_of_harm := Contract.stands_of_harm
@[deprecated (since := "2026-12-11")] alias exAnteFreedomStrict_of_harm := Contract.exAnteFreedomStrict_of_harm
@[deprecated (since := "2026-12-11")] alias ban_fails := Lineages.ban_fails
@[deprecated (since := "2026-12-11")] alias ban_not_in_order := Lineages.ban_not_in_order
@[deprecated (since := "2026-12-11")] alias bearerCost := Torts.bearerCost
@[deprecated (since := "2026-12-11")] alias bearerCost_le := Torts.bearerCost_le
@[deprecated (since := "2026-12-11")] alias bearerCost_lt := Torts.bearerCost_lt
@[deprecated (since := "2026-12-11")] alias by_control := Torts.by_control

end Lex.ContractsII
