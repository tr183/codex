import Lex.ContractsII
import Lex.PublicDebt
import Lex.International
import Lex.SharesGain

open Finset Filter

namespace Lex.Treaties

open Contract (expect_mono Harms nets_of_finite mean_split)

variable {W : World} {C : Contract W}

section Consent

structure Defect (C : Contract W) (perp victim : W.Being) (lE lV : C.Law) (m : ℝ) : Prop where
  regressive : Contract.Regressive C lE lV m
  loses : ∀ s, C.bad s perp → C.welfare lE s victim < C.welfare lV s victim
  nets : ∀ᶠ T in atTop, Contract.netGain C lE lV T ≤ 0

theorem Defect.superior {perp victim : W.Being} {lE lV : C.Law} {m : ℝ} (h : Defect C perp victim lE lV m)
    (hp : W.actor perp) : C.Superior lV lE := by
  obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) hp
  exact (Contract.superior_iff_of_regressive h.regressive ⟨s, victim, h.loses s hs⟩).2 h.nets

theorem Defect.not_justified {perp victim : W.Being} {lE lV : C.Law} {m : ℝ} (h : Defect C perp victim lE lV m)
    (hp : W.actor perp) (hlV : lV ∈ C.feasible) : ¬ C.Justified lE :=
  fun hj => hj.2 lV hlV (h.superior hp)

end Consent

section Breach

theorem breach_iff {p c v : ℝ} :
    Contracts.sellerPay p c v 0 true < Contracts.sellerPay p c v 0 false ↔ v < c :=
  Contracts.efficient_breach

theorem damages_unique {v D : ℝ} : (∀ c, Contracts.joint v c D = Contracts.joint v c v) ↔ D = v :=
  Contracts.expectation_unique

structure Breach (C : Contract W) (P : Finset W.Being) (lS lB : C.Law) (c v : C.State → ℝ) : Prop where
  polity : ∀ s b, b ∈ P → C.welfare lB s b = C.welfare lS s b + max (c s - v s) 0
  others : ∀ s b, b ∉ P → C.welfare lS s b ≤ C.welfare lB s b

variable {P : Finset W.Being} {lS lB : C.Law} {c v : C.State → ℝ}

theorem Breach.paretoBetter (h : Breach C P lS lB c v) (hP : P.Nonempty) (hc : ∃ s, v s < c s) :
    C.ParetoBetter lB lS := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ P
    · rw [h.polity s b hb]
      linarith [le_max_right (c s - v s) 0]
    · exact h.others s b hb
  · obtain ⟨s, hs⟩ := hc
    obtain ⟨b, hb⟩ := hP
    refine ⟨s, b, ?_⟩
    rw [h.polity s b hb]
    linarith [le_max_left (c s - v s) 0]

theorem Breach.superior (h : Breach C P lS lB c v) (hP : P.Nonempty) (hc : ∃ s, v s < c s) :
    C.Superior lB lS :=
  Contract.superior_of_paretoBetter (h.paretoBetter hP hc)

theorem Breach.not_justified (h : Breach C P lS lB c v) (hP : P.Nonempty) (hc : ∃ s, v s < c s)
    (hlB : lB ∈ C.feasible) : ¬ C.Justified lS :=
  fun hj => hj.2 lB hlB (h.superior hP hc)

end Breach

section Escape

theorem rigid_kept_iff {θ d K : ℝ} : 0 ≤ -(θ * d) + K ↔ θ * d ≤ K := by
  constructor <;> intro h <;> linarith

theorem rigid_depth {θ d K : ℝ} (hθ : 0 < θ) : θ * d ≤ K ↔ d ≤ K / θ := by
  rw [le_div_iff₀ hθ, mul_comm]

theorem escape_kept {θ d K p : ℝ} (hp : p ≤ K) : 0 ≤ max (-(θ * d) + K) (-p + K) :=
  le_max_of_le_right (by linarith)

theorem escape_deeper {θ d K p : ℝ} (hθ : 0 < θ) (hd : K / θ < d) (hp : p ≤ K) :
    -(θ * d) + K < 0 ∧ 0 ≤ -p + K := by
  refine ⟨?_, by linarith⟩
  have h1 := (div_lt_iff₀ hθ).1 hd
  have h2 : θ * d = d * θ := mul_comm θ d
  linarith

structure Escape (C : Contract W) (lR lE : C.Law) (high : C.State → Prop) (n : W.Being → ℝ) : Prop where
  collapse : ∀ s, high s → ∀ b, C.welfare lR s b = n b
  survives : ∀ s, high s → ∀ b, n b ≤ C.welfare lE s b
  normal : ∀ s, ¬ high s → ∀ b, C.welfare lR s b ≤ C.welfare lE s b

theorem Escape.paretoBetter {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ} (h : Escape C lR lE high n)
    (hg : ∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) : C.ParetoBetter lE lR := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hs : high s
    · rw [h.collapse s hs b]; exact h.survives s hs b
    · exact h.normal s hs b
  · obtain ⟨s, hs, b, hb⟩ := hg
    exact ⟨s, b, by rw [h.collapse s hs b]; exact hb⟩

theorem Escape.not_justified {lR lE : C.Law} {high : C.State → Prop} {n : W.Being → ℝ} (h : Escape C lR lE high n)
    (hg : ∃ s, high s ∧ ∃ b, n b < C.welfare lE s b) (hlE : lE ∈ C.feasible) : ¬ C.Justified lR :=
  fun hj => hj.2 lE hlE (Contract.superior_of_paretoBetter (h.paretoBetter hg))

end Escape

section Withdrawal

theorem perpetual_breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {lP : C.Law}
    {b : W.Being} {x : W.Liberty} (hcur : ¬ C.free lP b x) (hby : bySurrender lP b x)
    (hirr : irreversible lP b x) : ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lP :=
  fun h => h b x hcur hby hirr

theorem perpetual_not_justified {F : Finset W.Being} {lP lW : C.Law} {c v : C.State → ℝ} (h : Breach C F lP lW c v)
    (hF : F.Nonempty) (hc : ∃ s, v s < c s) (hlW : lW ∈ C.feasible) : C.Superior lW lP ∧ ¬ C.Justified lP :=
  ⟨h.superior hF hc, h.not_justified hF hc hlW⟩

theorem protective_binds (Q : WeightedSupermajority.WVote C) (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b)
    (hbF : Q.b ≤ Q.F₁) (hharm : Q.b * Q.tot < Q.m * Q.F₁) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : ¬ Q.pass θ s :=
  Q.unamendable hF₂ ha hb hbF hharm hnever hfeas hJ s

end Withdrawal

theorem change_of_circumstances_of_sharesSure {G : Finset W.Being} {lY lX : C.Law} {y : W.Being}
    (hS : Contract.SharesSure C G lY lX) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  hS.not_justified_of_risk hout hy hrisk

theorem change_of_circumstances {G : Finset W.Being} {lY lX : C.Law} {τ : ℝ} {y : W.Being}
    (hT : Contract.Transfers C G) (hf : lX ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hsure : ∀ s, Contract.total C G lX s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * Contract.total C G lY s ≤ Contract.mass C * τ) (hy : y ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  haveI : Nonempty C.State := ⟨s₁⟩
  change_of_circumstances_of_sharesSure (hT.sharesSure hf hsure hmean) hout hy hrisk

section Tribunal

variable {holder : C.Office → W.Being} {l l' : C.Law}

theorem tribunal_superior (R : Checks.Remedy C holder l l') (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.superior hp hw

theorem self_judging_not_superior (R : Checks.Remedy C holder l l') (h : holder R.checking = holder R.acting) :
    ¬ C.Superior l' l :=
  R.same_holder_not_superior h

theorem purposive_reading {g h : ℝ} : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g :=
  Contracts.informed_agree

theorem second_verifier_superior (R : Checks.Remedy C holder l l') (hp : R.Progressive) (hw : R.Worth) :
    C.Superior l' l :=
  R.superior hp hw

end Tribunal

theorem self_veto {k t : W.Being} {lV lR : C.Law} (h : Harms C k t lV lR) (hk : W.actor k) (hlR : lR ∈ C.feasible) :
    C.Superior lR lV ∧ ¬ C.Justified lV :=
  ⟨h.superior hk, h.not_justified hk hlR⟩

theorem dependent_secretariat [Nonempty C.State] {G : Finset W.Being} {lN lD : C.Law} {κ : ℝ}
    (hD : ∀ s, ∀ b ∈ G, C.welfare lD s b = C.welfare lN s b - κ)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lN s b) (hκ : 0 < κ) (hG : G.Nonempty)
    (hlN : lN ∈ C.feasible) : ¬ C.Justified lD :=
  PublicDebt.dependent_audit_not_justified hD hout hκ hG hlN

section Folk

theorem grim_iff {R Tm P δ : ℝ} (hδ1 : δ < 1) :
    Tm + δ * P / (1 - δ) ≤ R / (1 - δ) ↔ Tm - R ≤ δ * (Tm - P) := by
  have h : 0 < 1 - δ := by linarith
  rw [le_div_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  constructor <;> intro x <;> linarith

theorem self_enforcing_iff {τ Δ δ : ℝ} (hδ1 : δ < 1) : τ ≤ δ / (1 - δ) * Δ ↔ (1 - δ) * τ ≤ δ * Δ := by
  have h : 0 < 1 - δ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h, mul_comm τ]

theorem patience_mono {τ Δ δ δ' : ℝ} (hΔ : 0 ≤ Δ) (hδ : δ ≤ δ') (h1 : δ' < 1) (h : τ ≤ δ / (1 - δ) * Δ) :
    τ ≤ δ' / (1 - δ') * Δ := by
  have a : 0 < 1 - δ := by linarith
  have b : 0 < 1 - δ' := by linarith
  have key : δ / (1 - δ) ≤ δ' / (1 - δ') := by
    rw [div_le_div_iff₀ a b]
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right key hΔ)

theorem depth_limit {κ β δ d : ℝ} (hκ : 0 < κ) (hδ1 : δ < 1) (hd : 0 < d) :
    (1 - δ) * (κ * d ^ 2) ≤ δ * (β * d) ↔ d ≤ δ * β / ((1 - δ) * κ) := by
  have h : 0 < (1 - δ) * κ := mul_pos (by linarith) hκ
  rw [le_div_iff₀ h]
  constructor
  · intro h'
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hd
    nlinarith
  · intro h'
    have := mul_le_mul_of_nonneg_right h' hd.le
    nlinarith

end Folk

section Countermeasures

theorem proportionate_breach_iff {π g h : ℝ} (hπ : 0 < π) : 0 < g - π * (h / π) ↔ h < g := by
  have e : π * (h / π) = h := by field_simp
  rw [e]
  constructor <;> intro x <;> linarith

theorem excess_deters_efficient {π h k : ℝ} (hπ : 0 < π) (hk : h / π < k) : ∃ g, h < g ∧ g - π * k < 0 := by
  have h1 := (div_lt_iff₀ hπ).1 hk
  refine ⟨(h + k * π) / 2, by linarith, ?_⟩
  have h2 : π * k = k * π := mul_comm π k
  linarith

theorem deficient_misses {π h k : ℝ} (hπ : 0 < π) (hk : k < h / π) : ∃ g, g < h ∧ 0 < g - π * k := by
  have h1 := (lt_div_iff₀ hπ).1 hk
  refine ⟨(k * π + h) / 2, by linarith, ?_⟩
  have h2 : π * k = k * π := mul_comm π k
  linarith

theorem proportionate_unique {π h k : ℝ} (hπ : 0 < π) : (∀ g, 0 < g - π * k ↔ h < g) ↔ k = h / π :=
  Lex.countermeasure_breach hπ

theorem countermeasure_excess {k t : W.Being} {lX lK : C.Law} (h : Harms C k t lX lK) (hk : W.actor k)
    (hlK : lK ∈ C.feasible) : C.Superior lK lX ∧ ¬ C.Justified lX :=
  ⟨h.superior hk, h.not_justified hk hlK⟩

theorem targeted_countermeasure [Nonempty C.State] {H R : Finset W.Being} {lP lT : C.Law} {σ : ℝ}
    (hP : ∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ)
    (hsame : ∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) (hσ : 0 < σ)
    (hne : ∃ b ∈ H, b ∉ R) (hlT : lT ∈ C.feasible) : C.Superior lT lP ∧ ¬ C.Justified lP :=
  PublicDebt.targeted_sanction_superior hP hsame hσ hne hlT

end Countermeasures

section Captured

variable {e : W.Being} {lN lT : C.Law} {nv gv cv : W.Being → ℝ}

theorem capture_lower {p q gv cv : ℝ} (hq : q ≤ p) (hcg : cv ≤ gv) :
    (1 - p) * gv + p * cv ≤ (1 - q) * gv + q * cv := by
  nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hcg)]

theorem indep_lower {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : p * p < p := by
  nlinarith

end Captured

section Climate

variable {ι : Type*} [Fintype ι] {E : International.Economy ι} {pol : W.Being → Option ι}

structure ClimateCaptured (C : Contract W) (E : International.Economy ι) (pol : W.Being → Option ι) (e : W.Being)
    (lN lT : C.Law) (cv : ι → ℝ) : Prop where
  nash : ∀ s b i, pol b = some i → C.welfare lN s b = E.U E.aN i
  honest : ∀ s b i, pol b = some i → ¬ C.bad s e → C.welfare lT s b = E.U E.aE i + E.τ i
  captured : ∀ s b i, pol b = some i → C.bad s e → C.welfare lT s b = cv i
  outside : ∀ s b, pol b = none → C.welfare lT s b = C.welfare lN s b

variable {e : W.Being} {lN lT : C.Law} {cv : ι → ℝ}

theorem ClimateCaptured.of_climateLaws (h : International.ClimateLaws C E pol lN lT) (e : W.Being) :
    ClimateCaptured C E pol e lN lT fun i => E.U E.aE i + E.τ i :=
  ⟨h.nash, fun s b i hp _ => h.treaty s b i hp, fun s b i hp _ => h.treaty s b i hp, h.outside⟩

theorem ClimateCaptured.paretoBetter [Nonempty ι] (h : ClimateCaptured C E pol e lN lT cv) (he : W.actor e)
    (hspill : ∃ i, E.n i * E.β i < E.B) (hcv : ∀ i, E.U E.aN i ≤ cv i) (hb : ∃ b i, pol b = some i) :
    C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · cases hp : pol b with
    | none => rw [h.outside s b hp]
    | some i =>
      rw [h.nash s b i hp]
      by_cases hs : C.bad s e
      · rw [h.captured s b i hp hs]; exact hcv i
      · rw [h.honest s b i hp hs]; exact (E.τ_gain hspill i).le
  · obtain ⟨s, hs⟩ := Contract.exists_good (C := C) he
    obtain ⟨b, i, hp⟩ := hb
    exact ⟨s, b, by rw [h.nash s b i hp, h.honest s b i hp hs]; exact E.τ_gain hspill i⟩

theorem ClimateCaptured.rejected (h : ClimateCaptured C E pol e lN lT cv)
    (hle : ∀ i, Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) ≤
      Contract.mass C * E.U E.aN i)
    (hlt : ∃ b i, pol b = some i ∧ Contract.pBad C e * cv i +
      (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) < Contract.mass C * E.U E.aN i) :
    C.Superior lN lT := by
  have hmean : ∀ b i, pol b = some i → ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) := fun b i hp =>
    mean_split (fun s hs => h.captured s b i hp hs) (fun s hs => h.honest s b i hp hs)
  have hN : ∀ b i, pol b = some i → C.expect id lN b = Contract.mass C * E.U E.aN i := fun b i hp => by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * E.U E.aN i
    simp only [id, fun s => h.nash s b i hp, Contract.mass, Finset.sum_mul]
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ?_
  · cases hp : pol b with
    | none => exact le_of_eq (by simp only [Contract.expect, fun s => h.outside s b hp])
    | some i =>
      exact Contract.expect_le_of_floor (fun s => (h.nash s b i hp).ge) ((hmean b i hp).trans_le (hle i)) hφ
  · obtain ⟨b, i, hp, hb⟩ := hlt
    refine ⟨b, ?_⟩
    have e1 : C.expect id lT b = ∑ s ∈ C.states, C.prob s * C.welfare lT s b := rfl
    rw [e1, hN b i hp, hmean b i hp]
    exact hb

theorem ClimateCaptured.util_not_beaten (h : ClimateCaptured C E pol e lN lT cv)
    (hge : ∀ i, Contract.mass C * E.U E.aN i ≤
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i))
    (hgt : ∃ b i, pol b = some i ∧ Contract.mass C * E.U E.aN i <
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i)) :
    ¬ C.Superior lN lT := by
  have hmean : ∀ b i, pol b = some i → ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.pBad C e * cv i + (Contract.mass C - Contract.pBad C e) * (E.U E.aE i + E.τ i) := fun b i hp =>
    mean_split (fun s hs => h.captured s b i hp hs) (fun s hs => h.honest s b i hp hs)
  have hN : ∀ b i, pol b = some i → C.expect id lN b = Contract.mass C * E.U E.aN i := fun b i hp => by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * E.U E.aN i
    simp only [id, fun s => h.nash s b i hp, Contract.mass, Finset.sum_mul]
  have e1 : ∀ b, C.expect id lT b = ∑ s ∈ C.states, C.prob s * C.welfare lT s b := fun _ => rfl
  refine Contract.not_superior_of_util (fun b => ?_) ?_
  · cases hp : pol b with
    | none => exact le_of_eq (by simp only [Contract.expect, fun s => h.outside s b hp])
    | some i => rw [hN b i hp, e1, hmean b i hp]; exact hge i
  · obtain ⟨b, i, hp, hb⟩ := hgt
    exact ⟨b, by rw [hN b i hp, e1, hmean b i hp]; exact hb⟩

end Climate

section Rank

theorem not_able_of_reach {j : C.Level} {t : C.Task} {b : W.Being} (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) :
    ¬ C.able j t :=
  fun h => hj (C.able_scope j t h hb)

theorem treaty_ranks_above {l : C.Law} (hP4 : C.Subsidiary l) {t : C.Task} {j : C.Level} {b : W.Being}
    (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : C.assigned l t ≠ j := by
  intro he
  have h := (hP4 t).1
  rw [he] at h
  exact not_able_of_reach hb hj h

theorem treaty_ranks_above_v2 (V : Levels C) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task}
    {j : C.Level} {b : W.Being} (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : C.assigned l t ≠ j := by
  intro he
  have h := (hP4 t).1.1
  rw [he] at h
  exact hj (h hb)

theorem override_not_subsidiary (V : Levels C) (l : C.Law) {t : C.Task} {j : C.Level} {b : W.Being}
    (hb : b ∈ C.affected t) (hj : b ∉ C.scope j) : ¬ C.Subsidiary (V.move l t j) := fun h =>
  treaty_ranks_above h hb hj (V.move_assigned l t j)

end Rank

section Immunities

theorem envoy_sent_iff {p N H : ℝ} : 0 ≤ (1 - p) * N - p * H ↔ p * (N + H) ≤ N := by
  constructor <;> intro h <;> linarith

theorem hostage_blocks {p N : ℝ} (hp : 0 < p) : ∃ H, (1 - p) * N - p * H < 0 := by
  refine ⟨(1 - p) * N / p + 1, ?_⟩
  have e : p * ((1 - p) * N / p) = (1 - p) * N := by field_simp
  have e2 : p * ((1 - p) * N / p + 1) = (1 - p) * N + p := by rw [mul_add, e, mul_one]
  linarith

theorem immunity_sends {p N : ℝ} (hp1 : p ≤ 1) (hN : 0 ≤ N) : 0 ≤ (1 - p) * N - p * 0 := by
  nlinarith

theorem functional_immunity {k t : W.Being} {lF lU : C.Law} (h : Harms C k t lF lU) (hk : W.actor k)
    (hlU : lU ∈ C.feasible) : C.Superior lU lF ∧ ¬ C.Justified lF :=
  ⟨h.superior hk, h.not_justified hk hlU⟩

theorem restrictive_immunity {bu se : W.Being} {v p c : ℝ} {dmg : C.Law → ℝ} {μ : C.Law → C.State → ℝ}
    {trust : C.Law → Bool} {perf : C.Law → C.State → Bool} {lA lR : C.Law}
    (hA : Contracts.Trade C bu se v p c dmg μ trust perf lA) (hR : Contracts.Trade C bu se v p c dmg μ trust perf lR)
    (hlR : lR ∈ C.feasible) (hse : W.actor se) (hc : 0 < c) (hcp : c < p) (hpv : p < v)
    (hμ : ∀ s, 0 ≤ μ lA s) (hμg : ∀ s, ¬ C.bad s se → μ lR s = 0) (hdA : dmg lA = 0) (hdR : dmg lR = p)
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare lA s b ≤ C.welfare lR s b) : ¬ C.Justified lA :=
  Contracts.not_justified_no_enforcement hA hR hlR hse hc hcp hpv hμ hμg hdA hdR hrest

theorem immunity_undeters {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  Lex.zero_chance_pays hg

end Immunities

namespace Models

open Worlds.Tab3 (mk3 welfare_mk3 bad_mk3 chance_mk3 prob_mk3 badMinority_mk3 mass_mk3 value_mk3
  justified_bool)

def wD (l : Bool) (s b : Fin 3) : ℝ :=
  if l = true ∧ s = 0 ∧ b = 0 then 0 else if l = true ∧ s = 0 ∧ b = 1 then -3 else if b = 0 then -1 else -2

theorem wD_le (l : Bool) (s b : Fin 3) : wD l s b ≤ 0 := by
  unfold wD; split_ifs <;> norm_num

theorem defect_model :
    Defect (mk3 Bool wD wD_le) 0 1 true false (-1) ∧ ¬ (mk3 Bool wD wD_le).Justified true := by
  have h : Defect (mk3 Bool wD wD_le) 0 1 true false (-1) := by
    refine ⟨fun s b => ?_, fun s hs => ?_,
      nets_of_finite Finset.univ (fun s b hb => absurd (Finset.mem_univ b) hb) fun s => ?_⟩
    · rw [welfare_mk3, welfare_mk3]
      fin_cases s <;> fin_cases b <;> norm_num [Contract.Sorted, wD]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]
      norm_num [wD]
    · simp only [one_mul]
      fin_cases s <;> norm_num [Fin.sum_univ_three, wD]
  exact ⟨h, h.not_justified trivial (Set.mem_univ _)⟩

def wP (l : Bool) (s b : Fin 3) : ℝ :=
  if l = true ∧ s = 1 ∧ (b = 0 ∨ b = 1) then -2 else if b = 0 then -1 else if b = 1 then -3 else -2

theorem wP_le (l : Bool) (s b : Fin 3) : wP l s b ≤ 0 := by
  unfold wP; split_ifs <;> norm_num

theorem defect_needs_regressive :
    (∀ s, (mk3 Bool wP wP_le).bad s 1 →
      (mk3 Bool wP wP_le).welfare true s 0 < (mk3 Bool wP wP_le).welfare false s 0) ∧
    (∀ᶠ T in atTop, Contract.netGain (mk3 Bool wP wP_le) true false T ≤ 0) ∧
    (mk3 Bool wP wP_le).Justified true := by
  refine ⟨fun s hs => ?_, nets_of_finite Finset.univ (fun s b hb => absurd (Finset.mem_univ b) hb) fun s => ?_,
    justified_bool (φ := fun x => min x (-2)) (chooser_min _) ?_⟩
  · rw [bad_mk3] at hs
    subst hs
    rw [welfare_mk3, welfare_mk3]
    norm_num [wP]
  · simp only [one_mul]
    fin_cases s <;> norm_num [Fin.sum_univ_three, wP]
  · norm_num [Fin.sum_univ_three, wP]

noncomputable def cB (s : Fin 3) : ℝ := if s = 0 then 3 else 1

noncomputable def wB (l : Bool) (s b : Fin 3) : ℝ := if b = 0 then (if l = true then -min (cB s) 2 else -cB s) else 0

theorem wB_le (l : Bool) (s b : Fin 3) : wB l s b ≤ 0 := by
  unfold wB cB; split_ifs <;> norm_num

theorem breach_model :
    Breach (mk3 Bool wB wB_le) {0} false true cB (fun _ => 2) ∧ ¬ (mk3 Bool wB wB_le).Justified false := by
  have h : Breach (mk3 Bool wB wB_le) {0} false true cB (fun _ => 2) := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [welfare_mk3, welfare_mk3]
      fin_cases s <;> norm_num [wB, cB]
    · rw [Finset.mem_singleton] at hb
      rw [welfare_mk3, welfare_mk3]
      simp [wB, hb]
  exact ⟨h, h.not_justified ⟨0, Finset.mem_singleton_self _⟩ ⟨0, by norm_num [cB]⟩ (Set.mem_univ _)⟩

noncomputable def wU (l : Bool) (s b : Fin 3) : ℝ :=
  if b = 0 then (if l = true then -min (cB s) 2 else -cB s) else if b = 1 ∧ l = true ∧ s = 0 then -2 else 0

theorem wU_le (l : Bool) (s b : Fin 3) : wU l s b ≤ 0 := by
  unfold wU cB; split_ifs <;> norm_num

theorem breach_needs_compensation : (mk3 Bool wU wU_le).Justified false := by
  refine justified_bool (φ := id) chooser_id ?_
  norm_num [Fin.sum_univ_three, wU, cB]

noncomputable def wE (l : Bool) (s b : Fin 3) : ℝ :=
  if s = 2 then (if l = true then (if b = 0 then -3 / 2 else -1) else -2) else -1

theorem wE_le (l : Bool) (s b : Fin 3) : wE l s b ≤ 0 := by
  unfold wE; split_ifs <;> norm_num

theorem escape_model :
    Escape (mk3 Bool wE wE_le) false true (· = 2) (fun _ => -2) ∧ ¬ (mk3 Bool wE wE_le).Justified false := by
  have h : Escape (mk3 Bool wE wE_le) false true (· = 2) (fun _ => -2) := by
    refine ⟨fun s hs b => ?_, fun s hs b => ?_, fun s hs b => ?_⟩
    · rw [welfare_mk3]; simp [wE, hs]
    · rw [welfare_mk3, hs]; fin_cases b <;> norm_num [wE]
    · rw [welfare_mk3, welfare_mk3]; simp [wE, hs]
  refine ⟨h, h.not_justified ⟨2, rfl, 1, ?_⟩ (Set.mem_univ _)⟩
  rw [welfare_mk3]
  norm_num [wE]

def wH (l : Bool) (s b : Fin 3) : ℝ := if l = false ∧ s = 0 ∧ b = 1 then -2 else -1

theorem wH_le (l : Bool) (s b : Fin 3) : wH l s b ≤ 0 := by
  unfold wH; split_ifs <;> norm_num

theorem harms_model : Harms (mk3 Bool wH wH_le) 0 1 false true ∧ ¬ (mk3 Bool wH wH_le).Justified false := by
  have h : Harms (mk3 Bool wH wH_le) 0 1 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; unfold wH; split_ifs <;> simp_all
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]
      norm_num [wH]
    · rw [welfare_mk3, welfare_mk3]; unfold wH; split_ifs <;> simp_all
  exact ⟨h, h.not_justified trivial (Set.mem_univ _)⟩

noncomputable def wC (k : ℝ) (l : Bool) (s _b : Fin 3) : ℝ := if l = true then (if s = 2 then -k else -1) else -2

theorem wC_le {k : ℝ} (hk : 0 ≤ k) (l : Bool) (s b : Fin 3) : wC k l s b ≤ 0 := by
  unfold wC; split_ifs <;> linarith

theorem captured_premise {k : ℝ} (hk : 0 ≤ k) :
    Contract.Captured (mk3 Bool (wC k) (wC_le hk)) 2 false true (fun _ => -2) (fun _ => -1) (fun _ => -k) := by
  refine ⟨fun s b => ?_, fun s b hs => ?_, fun s b hs => ?_⟩
  · rw [welfare_mk3]; simp [wC]
  · rw [bad_mk3] at hs
    rw [welfare_mk3]
    simp [wC, Ne.symm hs]
  · rw [bad_mk3] at hs
    rw [welfare_mk3, ← hs]
    simp [wC]

theorem captured_model :
    (mk3 Bool (wC 3) (wC_le (by norm_num))).Justified true ∧
      (mk3 Bool (wC 3) (wC_le (by norm_num))).Justified false := by
  refine ⟨justified_bool (φ := id) chooser_id ?_, justified_bool (φ := fun x => min x (-2)) (chooser_min _) ?_⟩
  · norm_num [Fin.sum_univ_three, wC]
  · norm_num [Fin.sum_univ_three, wC]

theorem capture_test_model : ¬ (mk3 Bool (wC 5) (wC_le (by norm_num))).Justified true := by
  refine (captured_premise (k := 5) (by norm_num)).not_justified (fun b => ?_) ⟨0, ?_⟩ (Set.mem_univ _)
  · rw [mass_mk3]
    simp only [one_mul, Fin.sum_univ_three]
    norm_num [wC]
  · rw [mass_mk3]
    simp only [one_mul, Fin.sum_univ_three]
    norm_num [wC]

theorem verifiers_turn_test :
    (1 - 1 / 3 : ℝ) * (-1) + 1 / 3 * (-5) < -2 ∧
      (-2 : ℝ) < (1 - 1 / 3 * (1 / 3)) * (-1) + 1 / 3 * (1 / 3) * (-5) := by
  norm_num

@[deprecated (since := "2026-12-11")] alias mk3 := Worlds.Tab3.mk3
@[deprecated (since := "2026-12-11")] alias welfare_mk3 := Worlds.Tab3.welfare_mk3
@[deprecated (since := "2026-12-11")] alias bad_mk3 := Worlds.Tab3.bad_mk3
@[deprecated (since := "2026-12-11")] alias chance_mk3 := Worlds.Tab3.chance_mk3
@[deprecated (since := "2026-12-11")] alias prob_mk3 := Worlds.Tab3.prob_mk3
@[deprecated (since := "2026-12-11")] alias badMinority_mk3 := Worlds.Tab3.badMinority_mk3
@[deprecated (since := "2026-12-11")] alias mass_mk3 := Worlds.Tab3.mass_mk3
@[deprecated (since := "2026-12-11")] alias value_mk3 := Worlds.Tab3.value_mk3
@[deprecated (since := "2026-12-11")] alias justified_bool := Worlds.Tab3.justified_bool

end Models

@[deprecated (since := "2026-12-11")] alias expect_mono := Contract.expect_mono
@[deprecated (since := "2026-12-11")] alias Harms := Contract.Harms
@[deprecated (since := "2026-12-11")] alias Harms.superior := Contract.Harms.superior
@[deprecated (since := "2026-12-11")] alias Harms.not_justified := Contract.Harms.not_justified
@[deprecated (since := "2026-12-11")] alias nets_of_finite := Contract.nets_of_finite
@[deprecated (since := "2026-12-11")] alias mean_split := Contract.mean_split

@[deprecated (since := "2026-12-11")] alias Captured := Contract.Captured
@[deprecated (since := "2026-12-11")] alias Captured.mean := Contract.Captured.mean
@[deprecated (since := "2026-12-11")] alias Captured.paretoBetter := Contract.Captured.paretoBetter
@[deprecated (since := "2026-12-11")] alias Captured.rejected := Contract.Captured.rejected
@[deprecated (since := "2026-12-11")] alias Captured.not_justified := Contract.Captured.not_justified
@[deprecated (since := "2026-12-11")] alias Captured.util_not_beaten := Contract.Captured.util_not_beaten

end Lex.Treaties
