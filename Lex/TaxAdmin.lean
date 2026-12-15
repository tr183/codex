import Lex.Sanctions
import Lex.Speech

open Finset Filter

namespace Lex.TaxAdmin

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger)
open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

section Evasion

noncomputable def yN (y τ e : ℝ) : ℝ := y - τ * y + τ * e

noncomputable def yC (y τ θ e : ℝ) : ℝ := y - τ * y - θ * τ * e

noncomputable def eu (u : ℝ → ℝ) (p y τ θ e : ℝ) : ℝ := (1 - p) * u (yN y τ e) + p * u (yC y τ θ e)

theorem gain_neutral (p y τ θ e : ℝ) : eu id p y τ θ e - eu id p y τ θ 0 = τ * e * (1 - p * (1 + θ)) := by
  unfold eu yN yC; simp only [id]; ring

theorem evasion_pays_iff {p y τ θ e : ℝ} (hτ : 0 < τ) (he : 0 < e) :
    eu id p y τ θ 0 < eu id p y τ θ e ↔ p * (1 + θ) < 1 := by
  have h := gain_neutral p y τ θ e
  have hτe : 0 < τ * e := mul_pos hτ he
  constructor
  · intro hlt
    by_contra hc
    have : τ * e * (1 - p * (1 + θ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτe.le (by linarith)
    linarith
  · intro hlt
    have : 0 < τ * e * (1 - p * (1 + θ)) := mul_pos hτe (by linarith)
    linarith

theorem deters_iff_hp {p θ h : ℝ} (hp : 0 < p) : h ≤ p * ((1 + θ) * h) ↔ h / p ≤ (1 + θ) * h := by
  rw [div_le_iff₀ hp]; constructor <;> intro hh <;> linarith

theorem least_penalty_anti {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') : 1 / p' - 1 ≤ 1 / p - 1 := by
  have := one_div_le_one_div_of_le hp hpp
  linarith

theorem audit_floor {p θ θmax : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ θmax) (hθ0 : 0 ≤ θ) (hd : 1 ≤ p * (1 + θ)) :
    1 / (1 + θmax) ≤ p := by
  have h1 : 0 < 1 + θmax := by linarith
  rw [div_le_iff₀ h1]
  nlinarith

theorem more_audits_less_evasion {u : ℝ → ℝ} (hu : Monotone u) {p p' y τ θ e e' : ℝ} (hτ : 0 ≤ τ) (hθ : 0 ≤ θ)
    (hee : e ≤ e') (hpp : p ≤ p') :
    eu u p' y τ θ e' - eu u p' y τ θ e ≤ eu u p y τ θ e' - eu u p y τ θ e := by
  have hA : u (yN y τ e) ≤ u (yN y τ e') := hu (by unfold yN; nlinarith)
  have hB : u (yC y τ θ e') ≤ u (yC y τ θ e) := hu (by unfold yC; nlinarith [mul_nonneg hθ hτ])
  have key : 0 ≤ (p' - p) * ((u (yN y τ e') - u (yN y τ e)) - (u (yC y τ θ e') - u (yC y τ θ e))) :=
    mul_nonneg (by linarith) (by linarith)
  unfold eu
  nlinarith [key]

theorem higher_penalty_less_evasion {u : ℝ → ℝ} (hu : Chooser u) {p y τ θ θ' e e' : ℝ} (hp : 0 ≤ p) (hτ : 0 ≤ τ)
    (hθ : 0 ≤ θ) (hθθ : θ ≤ θ') (he : 0 ≤ e) (hee : e ≤ e') :
    eu u p y τ θ' e' - eu u p y τ θ' e ≤ eu u p y τ θ e' - eu u p y τ θ e := by
  have hτe' : 0 ≤ τ * e' := mul_nonneg hτ (he.trans hee)
  have h1 : yC y τ θ' e' ≤ yC y τ θ e' := by
    unfold yC; nlinarith [mul_nonneg (sub_nonneg.2 hθθ) hτe']
  have hd : 0 ≤ yC y τ θ e - yC y τ θ e' := by
    unfold yC; nlinarith [mul_nonneg (mul_nonneg hθ hτ) (sub_nonneg.2 hee)]
  have hinc := Contract.chooser_incr hu (a := yC y τ θ' e') (b := yC y τ θ' e' + (yC y τ θ e - yC y τ θ e'))
    (c := yC y τ θ e') (d := yC y τ θ e) h1 (by linarith) (by ring)
  have hmono : u (yC y τ θ' e' + (yC y τ θ e - yC y τ θ e')) ≤ u (yC y τ θ' e) := by
    apply hu.1
    unfold yC
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hθθ) hτ) (sub_nonneg.2 hee)]
  have key : u (yC y τ θ' e') - u (yC y τ θ' e) ≤ u (yC y τ θ e') - u (yC y τ θ e) := by linarith
  have hk := mul_le_mul_of_nonneg_left key hp
  unfold eu
  nlinarith [hk]

end Evasion

section ThirdParty

theorem thirdParty_deters {θ : ℝ} (hθ : 0 ≤ θ) : (1 : ℝ) ≤ 1 * (1 + θ) := by linarith

theorem selfReported_evaded {p θ θmax : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ θmax) (hlow : p < 1 / (1 + θmax))
    (hθm : 0 ≤ θmax) : p * (1 + θ) < 1 := by
  have h1 : 0 < 1 + θmax := by linarith
  rw [lt_div_iff₀ h1] at hlow
  nlinarith

theorem collusion_detection_mono {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    1 - (1 - ρ) ^ n ≤ 1 - (1 - ρ) ^ (n + 1) := by
  have : (1 - ρ) ^ (n + 1) ≤ (1 - ρ) ^ n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by linarith) n) (by linarith)
  linarith

theorem collusion_detection_tendsto {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    Tendsto (fun n : ℕ => 1 - (1 - ρ) ^ n) atTop (nhds 1) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ρ) (by linarith)).const_sub 1
  simpa using this

theorem withholding_final_same (T w : ℝ) : w + (T - w) = T := by ring

variable {W : World} {C : Contract W}

theorem cheaper_enforcement_superior (L : Ledger C) {l3 lA : C.Law} {extra : C.State → W.Being → ℝ}
    (h : Contract.Excess L l3 lA extra) (hpos : ∃ s b, 0 < extra s b) : C.Superior l3 lA :=
  h.superior hpos

theorem costlier_not_justified (L : Ledger C) {l3 lA : C.Law} {extra : C.State → W.Being → ℝ}
    (h : Contract.Excess L l3 lA extra) (hl : l3 ∈ C.feasible) (hpos : ∃ s b, 0 < extra s b) : ¬ C.Justified lA :=
  h.not_justified hl hpos

theorem honest_error_penalty_not_justified (L : Ledger C) {lI lP : C.Law} {pen : C.State → W.Being → ℝ}
    (h : Contract.Excess L lI lP pen) (hl : lI ∈ C.feasible) (hpos : ∃ s b, 0 < pen s b) : ¬ C.Justified lP :=
  h.not_justified hl hpos

end ThirdParty

section Secrecy

variable {W : World} {C : Contract W}

theorem exposure_not_justified {lE lS : C.Law} {a d : W.Being} (hf : lS ∈ C.feasible)
    (he : Speech.Exposure C lE lS a d) (hD : Speech.DirectHarmOnly C lE lS d ∅) : ¬ C.Justified lE :=
  Speech.not_justified_exposure hf he hD

theorem publication_test_iff {G X : ℝ} : 0 < G - X ↔ X < G := sub_pos

theorem case_by_case_uniform {ι : Type*} (R : Finset ι) (g x : ι → ℝ) (h : ∀ r ∈ R, g r ≤ x r) :
    R.filter (fun r => x r < g r) = ∅ := by
  ext r
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
  exact h r

end Secrecy

section Audits

variable {W : World} {C : Contract W}

structure Discretion (C : Contract W) (lD lR : C.Law) (k t : W.Being) : Prop where
  auditor_actor : W.actor k
  target_never_worse : ∀ s, C.welfare lD s t ≤ C.welfare lR s t
  bad_auditor_harms : ∀ s, C.bad s k → C.welfare lD s t < C.welfare lR s t
  others : ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ lD c ≤ C.expect φ lR c

theorem others_of_le {lD lR : C.Law} {t : W.Being} (h : ∀ s c, c ≠ t → C.welfare lD s c ≤ C.welfare lR s c) :
    ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ lD c ≤ C.expect φ lR c :=
  fun _ hφ c hc => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s c hc)) (C.prob_pos s).le

theorem Discretion.superior {lD lR : C.Law} {k t : W.Being} (h : Discretion C lD lR k t) : C.Superior lR lD :=
  Contract.superior_of_bad_harm h.auditor_actor h.target_never_worse h.bad_auditor_harms h.others

theorem discretion_not_justified {lD lR : C.Law} {k t : W.Being} (h : Discretion C lD lR k t)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lD :=
  fun hj => hj.2 lR hf h.superior

theorem audit_by_kind_misjudges (κ : Kind) {b : W.Being} (hb : W.actor b) :
    ∃ s, (W.kind b = κ ∧ ¬ C.bad s b) ∨ (¬ W.kind b = κ ∧ C.bad s b) :=
  DueProcess.provision_misjudges (C := C) (fun x => W.kind x = κ) hb

theorem risk_overstates {α mS mR : ℝ} (hα1 : α ≤ 1) (hS : mR ≤ mS) : α * mS + (1 - α) * mR ≤ mS := by
  nlinarith

theorem risk_bias_zero_iff {α mS mR : ℝ} : α * mS + (1 - α) * mR = mS ↔ α = 1 ∨ mS = mR := by
  constructor
  · intro h
    have : (1 - α) * (mR - mS) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

end Audits

section Disclosure

noncomputable def disclosure (p θ te : ℝ) : ℝ := p * (1 + θ) * te

theorem disclosure_ge_tax {p θ te : ℝ} (hd : 1 ≤ p * (1 + θ)) (hte : 0 ≤ te) : te ≤ disclosure p θ te := by
  unfold disclosure; nlinarith

theorem disclosure_eq_tax_iff {p θ te : ℝ} (hte : 0 < te) : disclosure p θ te = te ↔ p * (1 + θ) = 1 := by
  unfold disclosure
  constructor
  · intro h
    have : (p * (1 + θ) - 1) * te = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · intro h; rw [h, one_mul]

theorem surcharge_eq (p θ te : ℝ) : disclosure p θ te - te = (p * (1 + θ) - 1) * te := by
  unfold disclosure; ring

theorem late_disclosure_pays {p θ te : ℝ} (hp1 : p < 1) (hexact : p * (1 + θ) = 1) (hte : 0 < te) :
    p * disclosure p θ te < te := by
  unfold disclosure
  rw [hexact, one_mul]
  nlinarith

theorem signal_lowers_cost (p σ θ te r : ℝ) :
    σ * r + (p - σ) * ((1 + θ) * te) = p * ((1 + θ) * te) - σ * ((1 + θ) * te - r) := by ring

theorem exemption_deters_less {p σ θ te : ℝ} (hσ : 0 ≤ σ) (hd : 1 ≤ p * (1 + θ)) (hte : 0 ≤ te) :
    σ * te + (p - σ) * ((1 + θ) * te) ≤ σ * disclosure p θ te + (p - σ) * ((1 + θ) * te) := by
  have := disclosure_ge_tax hd hte
  nlinarith

variable {W : World} {C : Contract W}

theorem disclosure_superior {lN lV : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare lV s o = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' o) / Contract.mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lV s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare lN s b < C.welfare lV s b) : C.Superior lV lN :=
  Sanctions.selfReport_superior ho hrest hgain

end Disclosure

section Whistle

theorem insider_detection {p ρ : ℝ} (hp : p ≤ 1) (hρ : 0 ≤ ρ) : p ≤ p + (1 - p) * ρ := by nlinarith

theorem insider_lowers_penalty {p ρ : ℝ} (hp0 : 0 < p) (hp : p ≤ 1) (hρ : 0 ≤ ρ) :
    1 / (p + (1 - p) * ρ) - 1 ≤ 1 / p - 1 :=
  least_penalty_anti hp0 (insider_detection hp hρ)

theorem false_report_unprofitable_iff {R e q P : ℝ} : R * e - q * P ≤ 0 ↔ R * e ≤ q * P := sub_nonpos

end Whistle

section Avoidance

theorem specific_rules_leak {c : ℕ → ℝ} {S : ℝ} (F : Finset ℕ) {n : ℕ} (hn : n ∉ F) (hc : c n < S) :
    ∃ m, m ∉ F ∧ c m < S := ⟨n, hn, hc⟩

theorem no_finite_list_suffices {c : ℕ → ℝ} {S : ℝ} (hsub : ∀ N, ∃ n, N ≤ n ∧ c n < S) (F : Finset ℕ) :
    ∃ m, m ∉ F ∧ c m < S := by
  obtain ⟨n, hn, hc⟩ := hsub (F.sup id + 1)
  refine ⟨n, fun hF => ?_, hc⟩
  have : n ≤ F.sup id := Finset.le_sup (f := id) hF
  omega

theorem standard_eventually_cheaper {Pr Ps ar as n : ℝ} (hPr : 0 < Pr) :
    ∃ k : ℕ, Ps + n * as < k * Pr + n * ar := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((Ps + n * as - n * ar) / Pr)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ hPr] at hk
  linarith

theorem gaar_deters_iff {c : ℕ → ℝ} {S π : ℝ} : (∀ n, ¬ c n < (1 - π) * S) ↔ ∀ n, (1 - π) * S ≤ c n :=
  forall_congr' fun _ => not_lt

theorem concurrence_cuts {p q : ℝ} (hp : 0 < p) (hq : q < 1) : p * q < p := by nlinarith

end Avoidance

section Amnesty

noncomputable def amnestyCost (α a p θ te : ℝ) : ℝ := α * (a * te) + (1 - α) * (p * (1 + θ) * te)

theorem amnesty_cost_anti {a p θ te α α' : ℝ} (hlt : a < p * (1 + θ)) (hte : 0 ≤ te) (hαα : α ≤ α') :
    amnestyCost α' a p θ te ≤ amnestyCost α a p θ te := by
  unfold amnestyCost
  nlinarith [mul_nonneg (sub_nonneg.2 hαα) (mul_nonneg (sub_nonneg.2 hlt.le) hte)]

theorem anticipated_amnesty_pays {a p θ te α : ℝ} (hexact : p * (1 + θ) = 1) (ha : a < 1) (hα : 0 < α)
    (hte : 0 < te) : amnestyCost α a p θ te < te := by
  unfold amnestyCost
  rw [hexact]
  nlinarith [mul_pos hα (mul_pos (sub_pos.2 ha) hte)]

theorem disclosure_not_amnesty (α p θ te : ℝ) : amnestyCost α (p * (1 + θ)) p θ te = p * (1 + θ) * te := by
  unfold amnestyCost; ring

end Amnesty

section Limitation

theorem assessment_pays_earlier {V K : ℕ → ℝ} (hV : Antitone V) (hK : Monotone K) {m n : ℕ} (hmn : m ≤ n)
    (h : K n ≤ V n) : K m ≤ V m :=
  (hK hmn).trans (h.trans (hV hmn))

theorem period_mono {Vev Verr K : ℕ → ℝ} (h : ∀ n, Verr n ≤ Vev n) {n : ℕ} (hn : K n ≤ Verr n) : K n ≤ Vev n :=
  hn.trans (h n)

theorem act_clock_concealment {L D S : ℝ} (hD : L < D) : (if D ≤ L then S else 0) = 0 := by
  simp [not_le.2 hD]

theorem discovery_clock_keeps {F : ℝ → ℝ} (hF : Monotone F) {L Λ S : ℝ} (hL : L ≤ Λ) (hS : 0 ≤ S) :
    F L * S ≤ F Λ * S :=
  mul_le_mul_of_nonneg_right (hF hL) hS

end Limitation

section Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wTP (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 0, 0] else ![-1, 0, 0]

theorem thirdParty_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (l3 lA : C.Law) (extra : C.State → Fin 3 → ℝ),
      BadMinority C ∧ Contract.Excess L l3 lA extra ∧ C.Superior l3 lA ∧ C.Justified l3 ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wTP (fun _ _ _ => ()) (fun _ _ => True)
  let L := Contract.Ledger.trivial C
  have hE : Contract.Excess L true false (fun s b => wTP true s b - wTP false s b) := by
    refine ⟨rfl, fun _ _ => rfl, fun s b => ?_, fun s b => ?_⟩
    · show -wTP false s b = -wTP true s b + (wTP true s b - wTP false s b)
      ring
    · fin_cases b <;> norm_num [wTP]
  have hpos : ∃ s b, 0 < (fun s b => wTP true s b - wTP false s b) s b :=
    ⟨((0 : Fin 3), ()), 0, by norm_num [wTP]⟩
  have hsup : C.Superior true false := cheaper_enforcement_superior L hE hpos
  exact ⟨C, L, true, false, _, mk3_badMinority _ _ _, hE, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    costlier_not_justified L hE (Set.mem_univ _) hpos⟩

noncomputable def wAU (c : ℝ) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![-c, 0, 0] else (if s.1 = 2 then ![0, -6, 0] else ![0, 0, 0])

theorem audit_lot_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lD lR : C.Law), BadMinority C ∧ Discretion C lD lR 2 1 ∧
      C.Superior lR lD ∧ C.Justified lR ∧ ¬ C.Justified lD := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAU 0) (fun _ _ _ => ()) (fun _ _ => True)
  have hD : Discretion C false true 2 1 := by
    refine ⟨trivial, fun s => ?_, fun s hs => ?_, others_of_le fun s c hc => ?_⟩
    · show wAU 0 false s 1 ≤ wAU 0 true s 1
      by_cases h : s.1 = 2 <;> simp [wAU, h]
    · have h2 : s.1 = 2 := (show (2 : Fin 3) = s.1 from hs).symm
      show wAU 0 false s 1 < wAU 0 true s 1
      simp [wAU, h2]
    · show wAU 0 false s c ≤ wAU 0 true s c
      fin_cases c
      · by_cases h : s.1 = 2 <;> simp [wAU, h]
      · exact absurd rfl hc
      · by_cases h : s.1 = 2 <;> simp [wAU, h]
  have hsup := hD.superior
  exact ⟨C, false, true, mk3_badMinority _ _ _, hD, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), discretion_not_justified hD (Set.mem_univ _)⟩

theorem audit_cost_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lD lR : C.Law), BadMinority C ∧ C.Justified lD ∧
      (∀ T, C.value T id lR < C.value T id lD) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAU 3) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wAU]
    norm_num
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid⟩

noncomputable def wPB (g x : ℝ) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then (if s.1 = 2 then ![g - x, g - x, g] else ![g, g, g]) else ![0, 0, 0]

theorem secrecy_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lP : C.Law), BadMinority C ∧ C.Superior lS lP ∧
      C.Justified lS ∧ ¬ C.Justified lP := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPB 0 1) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior false true := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((2 : Fin 3), ()), 0, ?_⟩⟩
    · show wPB 0 1 true s b ≤ wPB 0 1 false s b
      fin_cases b <;> by_cases h : s.1 = 2 <;> simp [wPB, h]
    · show wPB 0 1 true ((2 : Fin 3), ()) 0 < wPB 0 1 false ((2 : Fin 3), ()) 0
      norm_num [wPB]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup⟩

theorem publication_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lP : C.Law), BadMinority C ∧ C.Justified lS ∧ C.Justified lP ∧
      (∀ T, C.value T id lS < C.value T id lP) ∧
      (∀ T, C.value T (fun x => min x 0) lP < C.value T (fun x => min x 0) lS) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPB 1 2) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
    norm_num
  have hmin : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPB]
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid, hmin⟩

noncomputable def wWB (comp : Bool) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then (if s.1 = 2 then (if comp then ![0, 0, 0] else ![1, -1, 0]) else ![1, 0, 0]) else ![0, 0, 0]

theorem whistle_compensated_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lR : C.Law), BadMinority C ∧ C.Superior lR lN ∧
      C.Justified lR ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wWB true) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · show wWB true false s b ≤ wWB true true s b
      fin_cases b <;> by_cases h : s.1 = 2 <;> simp [wWB, h]
    · show wWB true false ((0 : Fin 3), ()) 0 < wWB true true ((0 : Fin 3), ()) 0
      norm_num [wWB]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

theorem whistle_uncompensated_split :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lR : C.Law), BadMinority C ∧ C.Justified lN ∧ C.Justified lR ∧
      (∀ T, C.value T id lN < C.value T id lR) ∧
      (∀ T, C.value T (fun x => min x 0) lR < C.value T (fun x => min x 0) lN) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wWB false) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wWB]
  have hmin : ∀ T, C.value T (fun x => min x 0) true < C.value T (fun x => min x 0) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wWB]
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall hmin)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid, hmin⟩

noncomputable def wGA (U : ℝ) (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, -U, 0] else ![-3, 0, 2]

theorem gaar_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lG : C.Law), BadMinority C ∧ C.Superior lG lS ∧
      C.Justified lG ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wGA (1 / 2)) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      have hs := Contract.spread_le hφ (a := 0) (b := -1 / 2) (a' := -3) (b' := 2) (by norm_num) (by norm_num)
        (by norm_num)
      simp [wGA]
      linarith
    · rw [mk3_value, mk3_value]
      simp [wGA]
      norm_num
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

theorem gaar_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lG : C.Law), BadMinority C ∧ C.Justified lS ∧ C.Justified lG ∧
      (∀ T, C.value T id lG < C.value T id lS) ∧
      (∀ T, C.value T (fun x => min x (-2)) lS < C.value T (fun x => min x (-2)) lG) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wGA 2) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp [wGA]
    norm_num
  have hmin : ∀ T, C.value T (fun x => min x (-2)) false < C.value T (fun x => min x (-2)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp [wGA]
    norm_num
  exact ⟨C, false, true, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hmin)),
    hid, hmin⟩

noncomputable def wAM (d : ℝ) (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-d, 1, 0] else ![0, 0, 0]

theorem amnesty_bar_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lA : C.Law), BadMinority C ∧ C.Superior lB lA ∧
      C.Justified lB ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAM 3) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior false true := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      have hs := Contract.spread_le hφ (a := 0) (b := 0) (a' := -3) (b' := 1) (by norm_num) (by norm_num)
        (by norm_num)
      simp [wAM]
      linarith
    · rw [mk3_value, mk3_value]
      simp [wAM]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup⟩

theorem oneoff_amnesty_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lA : C.Law), BadMinority C ∧ C.Superior lA lB ∧
      C.Justified lA ∧ ¬ C.Justified lB := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wAM 0) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 1, ?_⟩⟩
    · show wAM 0 false s b ≤ wAM 0 true s b
      fin_cases b <;> norm_num [wAM]
    · show wAM 0 false ((0 : Fin 3), ()) 1 < wAM 0 true ((0 : Fin 3), ()) 1
      norm_num [wAM]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

end Models

end Lex.TaxAdmin
