import Lex.Worlds
import Lex.GeneralTheorems
import Lex.General.Cascade

open Finset

namespace Lex.Remedies

def errGrant (p Hd : ℝ) : ℝ := (1 - p) * Hd

def errDeny (p Hp : ℝ) : ℝ := p * Hp

theorem lp_threshold_iff {p Hp Hd : ℝ} (hs : 0 < Hp + Hd) :
    errGrant p Hd < errDeny p Hp ↔ Hd / (Hp + Hd) < p := by
  unfold Lex.Remedies.errGrant Lex.Remedies.errDeny
  rw [add_comm Hp Hd]
  exact Chooser.two_error_lt_iff (by linarith)

noncomputable def lpErr (p Hp Hd : ℝ) : ℝ :=
  if errGrant p Hd < errDeny p Hp then errGrant p Hd else errDeny p Hp

theorem lpErr_le (p Hp Hd : ℝ) (grant : Bool) :
    lpErr p Hp Hd ≤ if grant then errGrant p Hd else errDeny p Hp := by
  unfold lpErr
  split_ifs <;> linarith

theorem reparable_deny {p Hd : ℝ} (hp : p < 1) (hd : 0 < Hd) : errDeny p 0 < errGrant p Hd := by
  unfold errDeny errGrant
  have : 0 < (1 - p) * Hd := mul_pos (by linarith) hd
  linarith

theorem likelihood_rule_errs :
    (1 / 3 : ℝ) < 1 / 2 ∧ errGrant (1 / 3) 1 < errDeny (1 / 3) 3 := by
  unfold errGrant errDeny
  constructor <;> norm_num

theorem likely_rule_errs :
    (1 / 2 : ℝ) < 2 / 3 ∧ (0 : ℝ) < 1 ∧ errDeny (2 / 3) 1 < errGrant (2 / 3) 3 := by
  unfold errGrant errDeny
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem lp_every_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) {p Hp Hd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 ≤ Hd) (hdp : Hd ≤ Hp) (hlp : errGrant p Hd ≤ errDeny p Hp) :
    (p * φ (-Hp) + (1 - p) * φ 0) + φ 0 ≤ φ 0 + ((1 - p) * φ (-Hd) + p * φ 0) := by
  have := Contract.err_le hφ (by linarith) hp0 hd hdp hlp
  nlinarith [this]

theorem lp_deny_every_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) {p Hp Hd : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpo : 0 ≤ Hp) (hpd : Hp ≤ Hd) (hlp : errDeny p Hp ≤ errGrant p Hd) :
    φ 0 + ((1 - p) * φ (-Hd) + p * φ 0) ≤ (p * φ (-Hp) + (1 - p) * φ 0) + φ 0 := by
  have := Contract.err_le hφ hp0 (by linarith) hpo hpd hlp
  nlinarith [this]

def splitφ (x : ℝ) : ℝ := min x (3 * x + 2)

theorem splitφ_chooser : Chooser splitφ := by
  have hA : ConcaveOn ℝ Set.univ (fun x : ℝ => 3 * x + 2) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have e : a * (3 * x + 2) + b * (3 * y + 2) = 3 * (a * x + b * y) + 2 := by linear_combination 2 * hab
    linarith [e]
  exact ⟨fun x y h => min_le_min h (by linarith), (concaveOn_id convex_univ).inf hA⟩

theorem lp_split :
    errGrant (2 / 3) (3 / 2) < errDeny (2 / 3) 1 ∧
      splitφ 0 + ((1 - 2 / 3) * splitφ (-(3 / 2)) + 2 / 3 * splitφ 0) <
        (2 / 3 * splitφ (-1) + (1 - 2 / 3) * splitφ 0) + splitφ 0 := by
  unfold errGrant errDeny splitφ
  refine ⟨by norm_num, ?_⟩
  rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 3 * 0 + 2), min_eq_right (by norm_num : 3 * (-(3 / 2) : ℝ) + 2 ≤ -(3 / 2)),
    min_eq_left (by norm_num : (-1 : ℝ) ≤ 3 * -1 + 2)]
  norm_num

def privateNet (p Hp c L : ℝ) : ℝ := p * Hp - (1 - p) * L - c

def socialNet (p Hp Hd c : ℝ) : ℝ := p * Hp - (1 - p) * Hd - c

theorem full_liability_aligns (p Hp Hd c : ℝ) : privateNet p Hp c Hd = socialNet p Hp Hd c := rfl

theorem undercap_overapplies {p Hp Hd L : ℝ} (hp : p < 1) (hL : L < Hd) :
    ∃ c, 0 < privateNet p Hp c L ∧ socialNet p Hp Hd c < 0 := by
  have hgap : 0 < (1 - p) * (Hd - L) := mul_pos (by linarith) (by linarith)
  refine ⟨(p * Hp - (1 - p) * L + (p * Hp - (1 - p) * Hd)) / 2, ?_, ?_⟩
  · unfold privateNet; nlinarith [hgap]
  · unfold socialNet; nlinarith [hgap]

theorem least_security (A Hd : ℝ) :
    min Hd (A + max 0 (Hd - A)) = Hd ∧ ∀ S, 0 ≤ S → min Hd (A + S) = Hd → max 0 (Hd - A) ≤ S := by
  refine ⟨min_eq_left (by linarith [le_max_right 0 (Hd - A)]), fun S hS h => max_le hS ?_⟩
  have : Hd ≤ A + S := by rw [← h]; exact min_le_right _ _
  linarith

theorem protection_threshold {q D H : ℝ} (hs : 0 < H + D) :
    errGrant q D < errDeny q H ↔ D / (H + D) < q := by
  unfold Lex.Remedies.errGrant Lex.Remedies.errDeny
  rw [add_comm H D]
  exact Chooser.two_error_lt_iff (by linarith)

def measureCost (q D e H : ℝ) : ℝ := (1 - q) * D + q * (1 - e) * H

theorem lighter_dominates {q D₁ D₂ e₁ e₂ H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hD : D₁ ≤ D₂)
    (he : e₂ ≤ e₁) : measureCost q D₁ e₁ H ≤ measureCost q D₂ e₂ H := by
  unfold measureCost
  have h1 : (1 - q) * D₁ ≤ (1 - q) * D₂ := mul_le_mul_of_nonneg_left hD (by linarith)
  have h2 : q * (1 - e₁) * H ≤ q * (1 - e₂) * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hq0) hH
  linarith

theorem monitoring_example : measureCost (1 / 2) 1 (9 / 10) 10 < measureCost (1 / 2) 6 1 10 := by
  unfold measureCost
  norm_num

def Complies (q f g : ℝ) : Prop := g ≤ q * f

theorem least_fine {q g : ℝ} (hq : 0 < q) : Complies q (g / q) g ∧ ∀ f, Complies q f g → g / q ≤ f := by
  refine ⟨by unfold Complies; rw [mul_div_cancel₀ _ hq.ne'], fun f hf => ?_⟩
  unfold Complies at hf
  rw [div_le_iff₀ hq]
  linarith

theorem fine_fails_iff {q A g : ℝ} (hq : 0 ≤ q) : (∀ f, ¬ g ≤ q * min f A) ↔ q * A < g := by
  constructor
  · intro h
    by_contra hc
    exact h A (by rw [min_self]; linarith)
  · intro h f hf
    have : q * min f A ≤ q * A := mul_le_mul_of_nonneg_left (min_le_right _ _) hq
    linarith

noncomputable def post (π₀ ρ : ℝ) (t : ℕ) : ℝ := π₀ * (1 - ρ) ^ t / (π₀ * (1 - ρ) ^ t + (1 - π₀))

theorem post_le {π₀ ρ : ℝ} (h0 : 0 ≤ π₀) (h1 : π₀ < 1) (hρ1 : ρ ≤ 1) (t : ℕ) :
    post π₀ ρ t ≤ π₀ * (1 - ρ) ^ t / (1 - π₀) := by
  unfold post
  have hp : 0 ≤ (1 - ρ) ^ t := pow_nonneg (by linarith) t
  have hn : 0 ≤ π₀ * (1 - ρ) ^ t := mul_nonneg h0 hp
  exact div_le_div_of_nonneg_left hn (by linarith) (by linarith)

theorem coercion_ends {π₀ ρ V D : ℝ} (h0 : 0 ≤ π₀) (h1 : π₀ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hV : 0 ≤ V)
    (hD : 0 < D) : ∃ T : ℕ, ∀ t, T ≤ t → post π₀ ρ t * ρ * V < D := by
  obtain ⟨T, hT⟩ := General.exists_mul_pow_lt (a := π₀ / (1 - π₀) * ρ * V)
    (by linarith : (0 : ℝ) ≤ 1 - ρ) (by linarith : 1 - ρ < 1) hD
  refine ⟨T, fun t ht => lt_of_le_of_lt ?_ (hT t ht)⟩
  calc post π₀ ρ t * ρ * V ≤ π₀ * (1 - ρ) ^ t / (1 - π₀) * ρ * V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (post_le h0 h1 hρ1 t) hρ0.le) hV
    _ = π₀ / (1 - π₀) * ρ * V * (1 - ρ) ^ t := by ring

theorem inability_never {π₀ V D : ℝ} (hD : 0 < D) (t : ℕ) : post π₀ 0 t * 0 * V - D < 0 := by
  simp only [mul_zero, zero_mul, zero_sub, neg_lt_zero]
  exact hD

theorem nonPurgeable_neutral (uc un s : ℝ) : (uc - s) - (un - s) = uc - un := by ring

theorem purgeable_coerces (uc un s : ℝ) : un - s ≤ uc ↔ un - uc ≤ s := by
  constructor <;> intro h <;> linarith

theorem payee_creditor_iff (F ℓ : ℝ) : 0 < F - ℓ ↔ ℓ < F := sub_pos

theorem astreinte_obstructs {q g ℓ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hℓ : 0 < ℓ) (hg : ℓ ≤ g) : ℓ < g / q := by
  rw [lt_div_iff₀ hq0]
  nlinarith

theorem payee_neutral {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (uc un F : ℝ) :
    (uc - (un - F) = uc - (un - F)) ∧ -ℓ ≤ 0 := ⟨rfl, by linarith⟩

theorem sure_beats_noisy {φ : ℝ → ℝ} (hφ : Chooser φ) {v e : ℝ} (he : 0 ≤ e) :
    (φ (v + e) + φ (v - e)) / 2 ≤ φ v := by
  have := Chooser.jensen2 hφ (p := 1 / 2) (a := v + e) (b := v - e) (by norm_num) (by norm_num)
  rw [show 1 / 2 * (v + e) + (1 - 1 / 2) * (v - e) = v by ring] at this
  linarith

noncomputable def declValue (q x y : ℝ) : ℝ := q * max 0 x + (1 - q) * max 0 y - max 0 (q * x + (1 - q) * y)

theorem declValue_nonneg {q x y : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ declValue q x y := by
  unfold declValue
  have hx := le_max_right 0 x
  have hy := le_max_right 0 y
  have hx0 := le_max_left 0 x
  have hy0 := le_max_left 0 y
  have : max 0 (q * x + (1 - q) * y) ≤ q * max 0 x + (1 - q) * max 0 y := by
    refine max_le ?_ ?_
    · exact add_nonneg (mul_nonneg h0 hx0) (mul_nonneg (by linarith) hy0)
    · exact add_le_add (mul_le_mul_of_nonneg_left hx h0) (mul_le_mul_of_nonneg_left hy (by linarith))
  linarith

theorem declValue_pos {q x y : ℝ} (h0 : 0 < q) (h1 : q < 1) (hx : 0 < x) (hy : y < 0) : 0 < declValue q x y := by
  unfold declValue
  rw [max_eq_right hx.le, max_eq_left hy.le]
  have : max 0 (q * x + (1 - q) * y) < q * x + (1 - q) * 0 := by
    refine max_lt (by nlinarith) ?_
    have : (1 - q) * y < 0 := mul_neg_of_pos_of_neg (by linarith) hy
    linarith
  linarith

theorem declValue_certain (x y : ℝ) : declValue 1 x y = 0 ∧ declValue 0 x y = 0 := by
  unfold declValue
  constructor <;> simp

theorem declValue_sameSign {q x y : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ((0 ≤ x ∧ 0 ≤ y) → declValue q x y = 0) ∧ ((x ≤ 0 ∧ y ≤ 0) → declValue q x y = 0) := by
  unfold declValue
  constructor
  · rintro ⟨hx, hy⟩
    have : 0 ≤ q * x + (1 - q) * y := add_nonneg (mul_nonneg h0 hx) (mul_nonneg (by linarith) hy)
    rw [max_eq_right hx, max_eq_right hy, max_eq_right this]
    ring
  · rintro ⟨hx, hy⟩
    have : q * x + (1 - q) * y ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 hx) (mul_nonpos_of_nonneg_of_nonpos (by linarith) hy)
    rw [max_eq_left hx, max_eq_left hy, max_eq_left this]
    ring

theorem common_estimate_settles {p J cP cD : ℝ} (hP : 0 ≤ cP) (hD : 0 ≤ cD) : p * J - cP ≤ p * J + cD := by
  linarith

theorem optimism_blocks {pP pD J cP cD : ℝ} (h : cP + cD < (pP - pD) * J) : pD * J + cD < pP * J - cP := by
  nlinarith

section General

variable {W : World} {C : Contract W}

structure Burdens (C : Contract W) (l l' : C.Law) : Prop where
  no_better : ∀ s b, C.welfare l' s b ≤ C.welfare l s b
  some_worse : ∃ s b, C.welfare l' s b < C.welfare l s b

theorem Burdens.not_justified {l l' : C.Law} (hp : Burdens C l l') (hl : l ∈ C.feasible) : ¬ C.Justified l' :=
  Contract.not_justified_of_superior hl (Contract.superior_of_paretoBetter ⟨hp.no_better, hp.some_worse⟩)

theorem Burdens.superior {l l' : C.Law} (hp : Burdens C l l') : C.Superior l l' :=
  Contract.superior_of_paretoBetter ⟨hp.no_better, hp.some_worse⟩

end General

namespace M

open Lex.Worlds

noncomputable abbrev mk (σ : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract (humans 3) :=
  buildOneBad (n := 3) (by norm_num) Bool Unit σ hσ (fun _ _ _ => ())
    (fun l s b _ => -σ l s b) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => by simp)
    (fun _ _ _ _ => le_rfl)

theorem badMinority_mk (σ : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : BadMinority (mk σ hσ) :=
  oneBad_badMinority (by norm_num) le_rfl

theorem value_mk (σ : Bool → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (T : ℕ) (φ : ℝ → ℝ) (l : Bool) :
    (mk σ hσ).value T φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

theorem justified_of_superior {σ : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {l : Bool}
    (h : (mk σ hσ).Superior l (!l)) : (mk σ hσ).Justified l :=
  General.Cascade.justified_of_superior_pair (fun k _ => General.Cascade.bool_cover l k) (Set.mem_univ _) h

theorem superior_mk {σ : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {l l' : Bool}
    (h : ∀ φ, Chooser φ → ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l' s b) ≤ ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b))
    (hid : ∑ s : Fin 3, ∑ b : Fin 3, -σ l' s b < ∑ s : Fin 3, ∑ b : Fin 3, -σ l s b) :
    (mk σ hσ).Superior l l' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_mk, value_mk]; exact h φ hφ
  · rw [value_mk, value_mk]; exact hid

theorem not_superior_mk {σ : Bool → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b} {l l' : Bool} {φ : ℝ → ℝ}
    (hφ : Chooser φ)
    (h : ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b) < ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l' s b)) :
    ¬ (mk σ hσ).Superior l l' := by
  intro hs
  obtain ⟨T, hT⟩ := (hs.1.apply φ hφ).exists
  rw [value_mk, value_mk] at hT
  linarith

def lowσ (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 1 ∧ s ≠ 1 then 1 else 0) else (if b = 0 ∧ s = 1 then 3 else 0)

theorem lowσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ lowσ l s b := by
  unfold lowσ; split_ifs <;> norm_num

noncomputable abbrev lowP : Contract (humans 3) := mk lowσ lowσ_nonneg

theorem lowP_grant : BadMinority lowP ∧ lowP.Superior true false ∧ lowP.Justified true ∧ ¬ lowP.Justified false := by
  have hs : lowP.Superior true false := by
    refine superior_mk (fun φ hφ => ?_) ?_
    · have lr := Contract.loss_ratio hφ (a := 1) (b := 3) (by norm_num) (by norm_num)
      have hm : φ (-3) ≤ φ 0 := hφ.1 (by norm_num)
      simp only [Fin.sum_univ_three]
      norm_num [lowσ]
      linarith
    · simp only [Fin.sum_univ_three]
      norm_num [lowσ]
  exact ⟨badMinority_mk _ _, hs, justified_of_superior hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

noncomputable def splitσ (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 1 ∧ s = 0 then 3 / 2 else 0) else (if b = 0 ∧ s ≠ 0 then 1 else 0)

theorem splitσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ splitσ l s b := by
  unfold splitσ; split_ifs <;> norm_num

noncomputable abbrev split : Contract (humans 3) := mk splitσ splitσ_nonneg

theorem split_needed : BadMinority split ∧ ¬ split.Superior true false ∧ ¬ split.Superior false true ∧
    split.Justified true ∧ split.Justified false := by
  have h1 : ¬ split.Superior true false := by
    refine not_superior_mk splitφ_chooser ?_
    simp only [Fin.sum_univ_three]
    norm_num [splitφ, splitσ, min_def]
  have h2 : ¬ split.Superior false true := by
    refine not_superior_mk chooser_id ?_
    simp only [Fin.sum_univ_three]
    norm_num [splitσ]
  refine ⟨badMinority_mk _ _, h1, h2, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩⟩
  · cases l'
    · exact h2 hs
    · exact Contract.superior_irrefl _ hs
  · cases l'
    · exact Contract.superior_irrefl _ hs
    · exact h1 hs

def bondσ (l : Bool) (s b : Fin 3) : ℝ := if l then 0 else (if s = 0 ∧ b = 1 then 1 else 0)

theorem bondσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ bondσ l s b := by
  unfold bondσ; split_ifs <;> norm_num

noncomputable abbrev bond : Contract (humans 3) := mk bondσ bondσ_nonneg

theorem bond_superior : BadMinority bond ∧ Burdens bond true false ∧ bond.Superior true false ∧
    bond.Justified true ∧ ¬ bond.Justified false := by
  have hB : Burdens bond true false := by
    refine ⟨fun s b => ?_, ⟨0, 1, ?_⟩⟩
    · have key : ∀ s b : Fin 3, -bondσ false s b ≤ -bondσ true s b := by
        intro s b; fin_cases s <;> fin_cases b <;> norm_num [bondσ]
      exact key s b
    · show -bondσ false 0 1 < -bondσ true 0 1
      norm_num [bondσ]
  exact ⟨badMinority_mk _ _, hB, hB.superior, justified_of_superior hB.superior,
    hB.not_justified (Set.mem_univ _)⟩

noncomputable def bond2σ (l : Bool) (_s b : Fin 3) : ℝ := if l ∧ b = 0 then 1 / 2 else 0

theorem bond2σ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ bond2σ l s b := by
  unfold bond2σ; split_ifs <;> norm_num

noncomputable abbrev bond2 : Contract (humans 3) := mk bond2σ bond2σ_nonneg

theorem bond_needed : BadMinority bond2 ∧ Burdens bond2 false true ∧ bond2.Justified false ∧
    ¬ bond2.Justified true := by
  have hB : Burdens bond2 false true := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · have key : ∀ s b : Fin 3, -bond2σ true s b ≤ -bond2σ false s b := by
        intro s b; fin_cases s <;> fin_cases b <;> norm_num [bond2σ]
      exact key s b
    · show -bond2σ true 0 0 < -bond2σ false 0 0
      norm_num [bond2σ]
  exact ⟨badMinority_mk _ _, hB, justified_of_superior hB.superior, hB.not_justified (Set.mem_univ _)⟩

def capσ (l : Bool) (_s b : Fin 3) : ℝ := if b = 1 then 1 else if b = 0 ∧ l = false then 1 else 0

theorem capσ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ capσ l s b := by
  unfold capσ; split_ifs <;> norm_num

noncomputable abbrev cap : Contract (humans 3) := mk capσ capσ_nonneg

theorem cap_superior : BadMinority cap ∧ Burdens cap true false ∧ cap.Justified true ∧ ¬ cap.Justified false := by
  have hB : Burdens cap true false := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · have key : ∀ s b : Fin 3, -capσ false s b ≤ -capσ true s b := by
        intro s b; fin_cases s <;> fin_cases b <;> norm_num [capσ]
      exact key s b
    · show -capσ false 0 0 < -capσ true 0 0
      norm_num [capσ]
  exact ⟨badMinority_mk _ _, hB, justified_of_superior hB.superior, hB.not_justified (Set.mem_univ _)⟩

def cap2σ (l : Bool) (_s b : Fin 3) : ℝ := if l then (if b = 1 then 2 else 0) else (if b = 0 then 1 else 0)

theorem cap2σ_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ cap2σ l s b := by
  unfold cap2σ; split_ifs <;> norm_num

noncomputable abbrev cap2 : Contract (humans 3) := mk cap2σ cap2σ_nonneg

theorem cap_needed : BadMinority cap2 ∧ cap2.Superior false true ∧ cap2.Justified false ∧ ¬ cap2.Justified true := by
  have hs : cap2.Superior false true := by
    refine superior_mk (fun φ hφ => ?_) ?_
    · have h1 : φ (-2) ≤ φ (-1) := hφ.1 (by norm_num)
      have h2 : φ (-1) ≤ φ 0 := hφ.1 (by norm_num)
      simp only [Fin.sum_univ_three]
      norm_num [cap2σ]
      linarith
    · simp only [Fin.sum_univ_three]
      norm_num [cap2σ]
  exact ⟨badMinority_mk _ _, hs, justified_of_superior hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

end M

@[deprecated (since := "2026-12-11")] alias loss_ratio := Contract.loss_ratio
@[deprecated (since := "2026-12-11")] alias err_le := Contract.err_le

end Lex.Remedies
