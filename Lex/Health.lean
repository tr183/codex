import Lex.Insurance
import Lex.CostBenefit
import Lex.Accountability
import Lex.Bottlenecks
import Lex.Freedom
import Lex.EqualRights
import Lex.MarketFailures
import Lex.SharesGain

open Finset Filter

namespace Lex.Health

open Contract (not_superior_of_floor superior_of_floor not_superior_of_lt not_superior_of_le not_justified_of_better
  superior_of_paretoBetter superior_irrefl total Transfers)

section Approval

noncomputable def costApprove (c p₁ h r e lag : ℝ) : ℝ := CostBenefit.costReg c p₁ h (r + e + lag)

theorem approval_iff {c Δb q A h p₀ p₁ k r e lag : ℝ} :
    costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) ↔
      (¬ CostBenefit.Deters c Δb q A h ∧ c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) ∨
      (CostBenefit.Deters c Δb q A h ∧ r + e + lag < p₁ * k) :=
  CostBenefit.shavell

theorem not_deters_of_assets {c Δb q A h : ℝ} (hΔb : 0 ≤ Δb) (hq : 0 ≤ q) (hA : Δb * (q * A) < c) :
    ¬ CostBenefit.Deters c Δb q A h := by
  intro hD
  have hD' : c ≤ Δb * CostBenefit.liabPerHarm q A h := hD
  have h1 : CostBenefit.liabPerHarm q A h ≤ q * A := mul_le_mul_of_nonneg_left (min_le_right _ _) hq
  have h2 := mul_le_mul_of_nonneg_left h1 hΔb
  linarith

theorem not_deters_of_no_suit {c Δb A h : ℝ} (hc : 0 < c) : ¬ CostBenefit.Deters c Δb 0 A h := by
  intro hD
  have hD' : c ≤ Δb * CostBenefit.liabPerHarm 0 A h := hD
  rw [CostBenefit.liabPerHarm, zero_mul, mul_zero] at hD'
  linarith

theorem approval_not_better_of_deters {c Δb q A h p₀ p₁ k r e lag : ℝ} (hD : CostBenefit.Deters c Δb q A h)
    (hk : p₁ * k ≤ r + e + lag) :
    ¬ costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) := by
  rw [approval_iff]
  rintro (⟨hn, -⟩ | ⟨-, hlt⟩)
  · exact hn hD
  · linarith

theorem drug_lag_bound {c Δb q A h p₀ p₁ k r e lag : ℝ} (hD : ¬ CostBenefit.Deters c Δb q A h) :
    costApprove c p₁ h r e lag < CostBenefit.costLiab c p₀ p₁ h k (CostBenefit.liabCare c Δb q A h) ↔
      lag < (p₀ - p₁) * h + p₀ * k - c - r - e := by
  rw [approval_iff]
  constructor
  · rintro (⟨-, hlt⟩ | ⟨hd, -⟩)
    · linarith
    · exact absurd hd hD
  · intro hl
    exact Or.inl ⟨hD, by linarith⟩

theorem lag_needed_example :
    ¬ CostBenefit.Deters 1 (2 / 5) 0 0 10 ∧
    costApprove 1 (1 / 10) 10 0 0 1 < CostBenefit.costLiab 1 (1 / 2) (1 / 10) 10 0 (CostBenefit.liabCare 1 (2 / 5) 0 0 10) ∧
    ¬ costApprove 1 (1 / 10) 10 0 0 4 <
      CostBenefit.costLiab 1 (1 / 2) (1 / 10) 10 0 (CostBenefit.liabCare 1 (2 / 5) 0 0 10) := by
  have hD := not_deters_of_no_suit (c := 1) (Δb := 2 / 5) (A := 0) (h := 10) one_pos
  refine ⟨hD, (drug_lag_bound hD).2 (by norm_num), fun h => ?_⟩
  have := (drug_lag_bound hD).1 h
  norm_num at this

theorem office_overstrict {Z : Type*} {f g : Z → ℝ} {zo zs : Z} (ho : ∀ z, f zo ≤ f z)
    (hs : ∀ z, f zs + g zs ≤ f z + g z) : g zs ≤ g zo := by
  have h1 := ho zs
  have h2 := hs zo
  linarith

variable {W : World} {C : Contract W}

theorem liability_rejected_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₀ p₁ h k r e lag : ℝ} (hS : Contract.SharesGain C G lL lA)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b)
    (hL : ∀ s, total C G lL s = κ s - p₀ * (h + k)) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hcost : c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) : ¬ C.Justified lL := by
  refine hS.costlier_not_justified hout hL hAp ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

theorem liability_rejected [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₀ p₁ h k r e lag : ℝ} (hT : Transfers C G) (hA : lA ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b)
    (hL : ∀ s, total C G lL s = κ s - p₀ * (h + k)) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hcost : c + (r + e + lag) < (p₀ - p₁) * h + p₀ * k) : ¬ C.Justified lL := by
  have hlt : costApprove c p₁ h r e lag < p₀ * (h + k) := by
    simp only [costApprove, CostBenefit.costReg]
    linarith
  exact liability_rejected_of_sharesGain (hT.sharesGain hA fun s => by rw [hL s, hAp s]; linarith) hout hL hAp hcost

theorem approval_rejected_of_deters_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law}
    {κ : C.State → ℝ} {c p₁ h k r e lag : ℝ} (hS : Contract.SharesGain C G lA lL)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ s, Contract.total C G lL s = κ s - (c + p₁ * (h + k)))
    (hAp : ∀ s, Contract.total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hk : p₁ * k < r + e + lag) : ¬ C.Justified lA := by
  refine hS.costlier_not_justified hout hAp hL ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

theorem approval_rejected_of_deters [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {κ : C.State → ℝ}
    {c p₁ h k r e lag : ℝ} (hT : Transfers C G) (hL' : lL ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ s, total C G lL s = κ s - (c + p₁ * (h + k))) (hAp : ∀ s, total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hk : p₁ * k < r + e + lag) : ¬ C.Justified lA := by
  have hlt : c + p₁ * (h + k) < costApprove c p₁ h r e lag := by
    simp only [costApprove, CostBenefit.costReg]
    linarith
  exact approval_rejected_of_deters_of_sharesGain (hT.sharesGain hL' fun s => by rw [hAp s, hL s]; linarith) hout hL
    hAp hk

end Approval

section Agency

def Recommends (α v k m : ℝ) : Prop := 0 ≤ α * (v - k) + m

theorem neutral_aligns {α v k : ℝ} (hα : 0 < α) : Recommends α v k 0 ↔ k ≤ v := by
  unfold Recommends
  rw [add_zero]
  constructor
  · intro h
    have := (mul_nonneg_iff_of_pos_left hα).1 h
    linarith
  · intro h
    exact mul_nonneg hα.le (sub_nonneg.2 h)

theorem induced_demand {α k m : ℝ} (hα : 0 < α) (hm : 0 < m) :
    k - m / (2 * α) < k ∧ Recommends α (k - m / (2 * α)) k m := by
  refine ⟨by have := div_pos hm (mul_pos two_pos hα); linarith, ?_⟩
  unfold Recommends
  have e : α * (k - m / (2 * α) - k) = -(m / 2) := by
    field_simp
    ring
  rw [e]
  linarith

theorem capitation_withholds {α k m : ℝ} (hα : 0 < α) (hm : m < 0) :
    k < k + -m / (2 * α) ∧ ¬ Recommends α (k + -m / (2 * α)) k m := by
  refine ⟨by have := div_pos (neg_pos.2 hm) (mul_pos two_pos hα); linarith, ?_⟩
  unfold Recommends
  have e : α * (k + -m / (2 * α) - k) = -(m / 2) := by
    field_simp
    ring
  rw [e]
  linarith

end Agency

section Package

open Classical in

theorem package_optimal {ι : Type*} (U S : Finset ι) (hS : S ⊆ U) (g c : ι → ℝ) (k : ℝ) :
    ∑ i ∈ S, (g i - k * c i) ≤ ∑ i ∈ U.filter (fun i => 0 ≤ g i - k * c i), (g i - k * c i) :=
  Lex.threshold_optimal U S hS fun i => g i - k * c i

theorem package_add {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S) {g c : ι → ℝ} {k : ℝ}
    (hpos : 0 < g i - k * c i) : ∑ j ∈ S, (g j - k * c j) < ∑ j ∈ insert i S, (g j - k * c j) := by
  rw [Finset.sum_insert hi]
  linarith

theorem package_drop {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∈ S) {g c : ι → ℝ} {k : ℝ}
    (hneg : g i - k * c i < 0) : ∑ j ∈ S, (g j - k * c j) < ∑ j ∈ S.erase i, (g j - k * c j) := by
  rw [← Finset.add_sum_erase S _ hi]
  linarith

theorem inPackage_of_relief {σ a s k c : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hs : k * c ≤ s) : 0 ≤ σ * a + s - k * c := by
  nlinarith [mul_nonneg hσ ha]

theorem weighting_relief_excludes :
    0 ≤ (1 / 2 : ℝ) * 0 + 2 - 3 / 2 * 1 ∧ ¬ (0 ≤ (1 / 2 : ℝ) * 0 + 1 / 2 * 2 - 3 / 2 * 1) := by
  norm_num

variable {W : World} {C : Contract W}

open Classical in

theorem omission_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lS lP : C.Law}
    {κ : C.State → ℝ} {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k : ℝ} {i : ι}
    (hSG : Contract.SharesGain C G lS lP) (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lP s b)
    (hS : S ⊆ U) (hiU : i ∈ U) (hiS : i ∉ S) (hpos : 0 < g i - k * c i)
    (hlS : ∀ s, Contract.total C G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ s, Contract.total C G lP s = κ s + ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) :
    ¬ C.Justified lS := by
  have h1 := package_add (S := S) (g := g) (c := c) (k := k) hiS hpos
  have h2 := package_optimal U (insert i S) (Finset.insert_subset hiU hS) g c k
  exact hSG.costlier_not_justified (κ := κ) (x := -∑ j ∈ S, (g j - k * c j))
    (y := -∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) hout
    (fun s => by rw [hlS s]; ring) (fun s => by rw [hlP s]; ring) (by linarith)

open Classical in

theorem omission_not_justified [Nonempty C.State] {G : Finset W.Being} {lS lP : C.Law} {κ : C.State → ℝ}
    {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k : ℝ} {i : ι}
    (hT : Transfers C G) (hP : lP ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lP s b)
    (hS : S ⊆ U) (hiU : i ∈ U) (hiS : i ∉ S) (hpos : 0 < g i - k * c i)
    (hlS : ∀ s, total C G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ s, total C G lP s = κ s + ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) :
    ¬ C.Justified lS := by
  have h1 := package_add (S := S) (g := g) (c := c) (k := k) hiS hpos
  have h2 := package_optimal U (insert i S) (Finset.insert_subset hiU hS) g c k
  exact omission_not_justified_of_sharesGain (hT.sharesGain hP fun s => by rw [hlS s, hlP s]; linarith) hout hS hiU
    hiS hpos hlS hlP

end Package

section Allocation

variable {W : World} {C : Contract W}

theorem byBenefit_superior [Nonempty C.State] {lA lB : C.Law} {x y : W.Being} {β : C.State → ℝ} {gA gB : ℝ}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hgB : 0 ≤ gB) (hg : gB < gA)
    (hAx : ∀ s, C.welfare lA s x = β s + gA) (hAy : ∀ s, C.welfare lA s y = β s)
    (hBx : ∀ s, C.welfare lB s x = β s) (hBy : ∀ s, C.welfare lB s y = β s + gB)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) : C.Superior lA lB := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  refine Contract.superior_of_pair hxy hch (fun s => Or.inr ⟨Or.inr ⟨?_, ?_⟩, ?_⟩) hrest ⟨s₀, ?_⟩
  · rw [hBx, hAx]
    linarith
  · exact le_of_eq ((hBx s).trans (hAy s).symm)
  · rw [hBx, hBy, hAx, hAy]
    linarith
  · rw [hBx, hBy, hAx, hAy]
    linarith

theorem byBenefit_not_justified [Nonempty C.State] {lA lB : C.Law} {x y : W.Being} {β : C.State → ℝ} {gA gB : ℝ}
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hgB : 0 ≤ gB) (hg : gB < gA)
    (hAx : ∀ s, C.welfare lA s x = β s + gA) (hAy : ∀ s, C.welfare lA s y = β s)
    (hBx : ∀ s, C.welfare lB s x = β s) (hBy : ∀ s, C.welfare lB s y = β s + gB)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lB s b ≤ C.welfare lA s b) (hf : lA ∈ C.feasible) :
    ¬ C.Justified lB :=
  Contract.not_justified_of_superior hf (byBenefit_superior hxy hch hgB hg hAx hAy hBx hBy hrest)

open Classical in

theorem paidSupply_mono {ι : Type*} (U : Finset ι) (r : ι → ℝ) {P P' : ℝ} (h : P ≤ P') :
    U.filter (fun i => r i ≤ P) ⊆ U.filter (fun i => r i ≤ P') ∧
      (U.filter (fun i => r i ≤ P)).card ≤ (U.filter (fun i => r i ≤ P')).card := by
  have hsub : U.filter (fun i => r i ≤ P) ⊆ U.filter (fun i => r i ≤ P') := fun i hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans h⟩
  exact ⟨hsub, Finset.card_le_card hsub⟩

end Allocation

section Vaccination

open Classical in

theorem subsidy_implements {ι : Type*} (U : Finset ι) (b : ι → ℝ) (c e : ℝ) :
    U.filter (fun i => c ≤ b i + e) = U.filter (fun i => 0 ≤ b i + e - c) := by
  ext i
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

open Classical in

theorem subsidy_optimal {ι : Type*} (U S : Finset ι) (hS : S ⊆ U) (b : ι → ℝ) (c e : ℝ) :
    ∑ i ∈ S, (b i + e - c) ≤ ∑ i ∈ U.filter (fun i => c ≤ b i + e), (b i + e - c) := by
  rw [subsidy_implements]
  exact Lex.threshold_optimal U S hS fun i => b i + e - c

open Classical in

theorem unsubsidized_underprovides {ι : Type*} (U : Finset ι) (b : ι → ℝ) {c e : ℝ} {i : ι}
    (hi : i ∈ U) (hpriv : b i < c) (hsoc : c < b i + e) :
    U.filter (fun j => c ≤ b j) ⊆ U.filter (fun j => c ≤ b j + e) ∧
      ∑ j ∈ U.filter (fun j => c ≤ b j), (b j + e - c) < ∑ j ∈ U.filter (fun j => c ≤ b j + e), (b j + e - c) := by
  have hsub : U.filter (fun j => c ≤ b j) ⊆ U.filter (fun j => c ≤ b j + e) := fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2]⟩
  refine ⟨hsub, ?_⟩
  rw [← Finset.sum_sdiff hsub]
  have hmem : i ∈ U.filter (fun j => c ≤ b j + e) \ U.filter (fun j => c ≤ b j) := by
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hi, hsoc.le⟩, fun h => absurd h.2 (not_le.2 hpriv)⟩
  have hnn : ∀ j ∈ U.filter (fun j => c ≤ b j + e) \ U.filter (fun j => c ≤ b j), 0 ≤ b j + e - c := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_filter] at hj
    linarith [hj.1.2]
  have := Finset.single_le_sum hnn hmem
  linarith

theorem demand_vanishes {ι : Type*} (b : ℝ → ι → ℝ) {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hb : ∀ π i, 0 ≤ π → b π i ≤ k * π) : 0 < c / k ∧ ∀ π, 0 ≤ π → π < c / k → ∀ i, b π i < c := by
  refine ⟨div_pos hc hk, fun π hπ hlt i => ?_⟩
  have h1 : k * π < c := by
    rw [lt_div_iff₀ hk, mul_comm] at hlt
    exact hlt
  exact (hb π i hπ).trans_lt h1

open Classical in

theorem disease_free_unsustained {ι : Type*} (U : Finset ι) (b : ℝ → ι → ℝ) {k c : ℝ} (hc : 0 < c)
    (hb : ∀ π i, 0 ≤ π → b π i ≤ k * π) : U.filter (fun i => c ≤ b 0 i) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun i _ => not_le.2 ?_
  have := hb 0 i le_rfl
  rw [mul_zero] at this
  linarith

open Classical in

theorem mandate_beats_subsidy_iff {ι : Type*} (U : Finset ι) (f : ι → ℝ) (E : ℝ) :
    ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i < ∑ i ∈ U, f i + E ↔
      ∑ i ∈ U.filter (fun i => ¬ 0 ≤ f i), (-f i) < E := by
  rw [← Finset.sum_filter_add_sum_filter_not U (fun i => 0 ≤ f i) f, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W}

theorem vaccineMandate_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) :=
  Contract.mandate_stands hfl hlow

theorem selfProtecting_mandate_breaks_rule {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hcompt : ∀ s, compt s b)
    (hothers : ∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) :
    ¬ C.ExAnteFreedomStrict compt lift l :=
  Contract.selfMandate_breaks_rule hx hf hcompt hothers

end Vaccination

section Isolation

noncomputable def costIsolate (σ k d h : ℝ) : ℝ := σ * k * d + (1 - σ) * k * h

noncomputable def costQuarantine (n d : ℝ) : ℝ := n * d

theorem quarantine_better_iff {σ k d h n : ℝ} :
    costQuarantine n d < costIsolate σ k d h ↔ (n - σ * k) * d < (1 - σ) * k * h := by
  unfold costQuarantine costIsolate
  have e : (n - σ * k) * d = n * d - σ * k * d := by ring
  constructor <;> intro H <;> linarith

theorem isolation_of_perfect_test {k d h n : ℝ} (hkn : k ≤ n) (hd : 0 ≤ d) :
    ¬ costQuarantine n d < costIsolate 1 k d h := by
  rw [quarantine_better_iff]
  intro H
  nlinarith [mul_nonneg (sub_nonneg.2 hkn) hd]

theorem isolation_strict {k d h n : ℝ} (hkn : k < n) (hd : 0 < d) : costIsolate 1 k d h < costQuarantine n d := by
  unfold costIsolate costQuarantine
  nlinarith [mul_pos (sub_pos.2 hkn) hd]

theorem compensation_preferred {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w d p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * u w + p * u (w - d) ≤ u (w - p * d) := by
  have key := hu.2 (Set.mem_univ w) (Set.mem_univ (w - d)) (sub_nonneg.2 hp1) hp0 (by ring)
  simp only [smul_eq_mul] at key
  rwa [show (1 - p) * w + p * (w - d) = w - p * d by ring] at key

theorem reports_iff {d comp πF : ℝ} : -πF ≤ -d + comp ↔ d - comp ≤ πF := by
  constructor <;> intro h <;> linarith

theorem full_compensation_reports {d πF : ℝ} (hF : 0 ≤ πF) : -πF ≤ -d + d := by
  linarith

variable {W : World} {C : Contract W}

theorem hides_of_uncompensated {l : C.Law} {s : C.State} {b : W.Being} {report hide : C.Action} {d comp πF : ℝ}
    (hb : W.actor b) (hs : C.selfish s b) (hr : C.payoffIf l s b report = -d + comp)
    (hh : C.payoffIf l s b hide = -πF) (hlt : πF < d - comp) : C.act l s b ≠ report :=
  Contract.act_ne_of_lt hb hs (a' := hide) (by rw [hr, hh]; linarith)

theorem quarantine_not_justified {lI lQ : C.Law} (hI : lI ∈ C.feasible)
    (hle : ∀ s b, C.welfare lQ s b ≤ C.welfare lI s b) (hlt : ∃ s b, C.welfare lQ s b < C.welfare lI s b) :
    C.Superior lI lQ ∧ ¬ C.Justified lQ :=
  ⟨superior_of_paretoBetter ⟨hle, hlt⟩, not_justified_of_better hI hle hlt⟩

end Isolation

section Powers

theorem pandemicPowers_sunset {A K D : ℝ} (hK : 0 < K) (hD : D ≠ A / K) :
    Accountability.emValue A K D < Accountability.emValue A K (A / K) :=
  Accountability.sunset_strict hK hD

theorem pandemicRenewal_by_other (p H c : ℝ) :
    Accountability.renewLoss p H c 1 < Accountability.renewLoss p H c 0 ↔ c < p * (1 - p) * H :=
  Accountability.renew_by_other_iff p H c

end Powers

section Global

variable {ι : Type*} [Fintype ι] [Nonempty ι]

open Lex.Aggregate (weakest bestShot weakest_le le_weakest)

theorem one_defector {x : ι → ℝ} {i : ι} (hx : ∀ j, 0 ≤ x j) (hi : x i = 0) : weakest x = 0 :=
  le_antisymm (hi ▸ weakest_le x i) (le_weakest hx)

theorem raise_nonweakest {x y : ι → ℝ} {i₀ : ι} (hmin : weakest x = x i₀) (hxy : ∀ j, x j ≤ y j)
    (h0 : y i₀ = x i₀) : weakest y = weakest x :=
  le_antisymm (by rw [hmin, ← h0]; exact weakest_le y i₀) (le_weakest fun j => (weakest_le x j).trans (hxy j))

theorem weakest_one : weakest (fun _ : ι => (1 : ℝ)) = 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact le_antisymm (weakest_le _ i) (le_weakest fun _ => le_rfl)

theorem defects [DecidableEq ι] {v L : ι → ℝ} {i : ι} (hvL : v i < L i) :
    v i * weakest (fun _ : ι => (1 : ℝ)) - L i * 1 <
      v i * weakest (Function.update (fun _ : ι => (1 : ℝ)) i 0) - L i * 0 := by
  rw [weakest_one, one_defector (i := i) (fun j => ?_) (by simp)]
  · linarith
  · rw [Function.update_apply]
    split_ifs <;> norm_num

theorem reporting_compensable (v L : ι → ℝ) (hsum : 0 ≤ ∑ i, (v i - L i)) :
    ∃ t : ι → ℝ, ∑ i, t i = 0 ∧ ∀ i, 0 ≤ v i - L i + t i := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  refine ⟨fun i => L i - v i + if i = i₀ then ∑ j, (v j - L j) else 0, ?_, fun i => ?_⟩
  · have h : ∑ i, (if i = i₀ then ∑ j, (v j - L j) else 0) = ∑ j, (v j - L j) := by simp
    rw [Finset.sum_add_distrib, h, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  · dsimp only
    split_ifs <;> linarith

omit [Nonempty ι] in

theorem compensable_needs_surplus (v L t : ι → ℝ) (ht : ∑ i, t i = 0) (h : ∀ i, 0 ≤ v i - L i + t i) :
    0 ≤ ∑ i, (v i - L i) := by
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_add_distrib, ht, add_zero] at hs
  exact hs

theorem bestShot_one_suffices {x : ι → ℝ} {i : ι} (hx : ∀ j, x j ≤ x i) : bestShot x = x i :=
  le_antisymm (Finset.sup'_le _ _ fun j _ => hx j) (Finset.le_sup' x (Finset.mem_univ i))

end Global

namespace Models

open Worlds.Kinds (mk worldK B mk_value mk_badMinority upto_univ)

inductive LA

  | liab

  | appr

  | lagged

  | liabD

noncomputable def wA : LA → Fin 3 → B → ℝ
  | .liab, s, b => if s = b then 1 else 10
  | .appr, _, _ => 8
  | .lagged, _, _ => 1
  | .liabD, _, _ => 10

noncomputable abbrev cA : Contract worldK := mk LA {LA.liab, LA.appr, LA.lagged} wA

noncomputable abbrev cD : Contract worldK := mk LA {LA.liabD, LA.appr} wA

theorem approval_results : cA.Justified .appr ∧ cA.Superior .appr .liab ∧ ¬ cA.Justified .liab ∧
    ¬ cA.Justified .lagged ∧ BadMinority cA := by
  have hsup : cA.Superior .appr .liab :=
    superior_of_floor (t := 8) (fun _ _ => le_rfl) (Filter.Eventually.of_forall fun T => by
      rw [upto_univ]
      show ∑ s : Fin 3, ∑ b : B, (1 : ℝ) * 1 * (wA .liab s b - 8) < 0
      norm_num [Fin.sum_univ_three, wA])
  refine ⟨⟨Or.inr (Or.inl rfl), fun l' hl' => ?_⟩, hsup,
    Contract.not_justified_of_superior (Or.inr (Or.inl rfl)) hsup, ?_, mk_badMinority⟩
  · obtain rfl | rfl | rfl : l' = LA.liab ∨ l' = LA.appr ∨ l' = LA.lagged := hl'
    · exact not_superior_of_floor (t := 8) (fun _ _ => le_rfl) ⟨0, 0, by show wA .liab 0 0 < 8; norm_num [wA]⟩
    · exact superior_irrefl _
    · exact not_superior_of_le fun s b => by show wA .lagged s b ≤ wA .appr s b; norm_num [wA]
  · exact not_justified_of_better (Or.inr (Or.inl rfl)) (fun s b => by show wA .lagged s b ≤ wA .appr s b; norm_num [wA])
      ⟨0, 0, by show wA .lagged 0 0 < wA .appr 0 0; norm_num [wA]⟩

theorem deterring_results : cD.Justified .liabD ∧ ¬ cD.Justified .appr ∧ BadMinority cD := by
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, ?_, mk_badMinority⟩
  · obtain rfl | rfl : l' = LA.liabD ∨ l' = LA.appr := hl'
    · exact superior_irrefl _
    · exact not_superior_of_le fun s b => by show wA .appr s b ≤ wA .liabD s b; norm_num [wA]
  · exact not_justified_of_better (Or.inl rfl) (fun s b => by show wA .appr s b ≤ wA .liabD s b; norm_num [wA])
      ⟨0, 0, by show wA .appr 0 0 < wA .liabD 0 0; norm_num [wA]⟩

inductive LQ

  | iso

  | isoMiss

  | quar

noncomputable def wQ : LQ → Fin 3 → B → ℝ
  | .iso, _, b => if b = 0 then 3 else 9
  | .isoMiss, _, b => if b = 0 then 3 else if b = 1 then 1 else 9
  | .quar, _, b => if b = 0 then 3 else 6

noncomputable abbrev cQ1 : Contract worldK := mk LQ {LQ.iso, LQ.quar} wQ

noncomputable abbrev cQ2 : Contract worldK := mk LQ {LQ.isoMiss, LQ.quar} wQ

theorem isolation_results : cQ1.Justified .iso ∧ cQ1.Superior .iso .quar ∧ ¬ cQ1.Justified .quar ∧
    BadMinority cQ1 := by
  have hle : ∀ s b, cQ1.welfare .quar s b ≤ cQ1.welfare .iso s b := fun s b => by
    show (if b = 0 then 3 else 6 : ℝ) ≤ (if b = 0 then 3 else 9)
    split_ifs <;> norm_num
  have hlt : ∃ s b, cQ1.welfare .quar s b < cQ1.welfare .iso s b := ⟨0, 1, by show wQ .quar 0 1 < wQ .iso 0 1; norm_num [wQ]⟩
  obtain ⟨hsup, hnj⟩ := quarantine_not_justified (C := cQ1) (Or.inl rfl) hle hlt
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, hsup, hnj, mk_badMinority⟩
  obtain rfl | rfl : l' = LQ.iso ∨ l' = LQ.quar := hl'
  · exact superior_irrefl _
  · exact not_superior_of_le hle

theorem missed_results : cQ2.Justified .quar ∧ cQ2.Superior .quar .isoMiss ∧ ¬ cQ2.Justified .isoMiss ∧
    BadMinority cQ2 := by
  have hsup : cQ2.Superior .quar .isoMiss := by
    refine Contract.superior_of_pair (x := 1) (y := 2) (by decide) rfl (fun s => Or.inr ⟨Or.inr ⟨?_, ?_⟩, ?_⟩)
      (fun s b h1 h2 => ?_) ⟨0, ?_⟩
    · show wQ .isoMiss s 1 ≤ wQ .quar s 1
      norm_num [wQ]
    · show wQ .isoMiss s 1 ≤ wQ .quar s 2
      norm_num [wQ]
    · show wQ .isoMiss s 1 + wQ .isoMiss s 2 ≤ wQ .quar s 1 + wQ .quar s 2
      norm_num [wQ]
    · show wQ .isoMiss s b ≤ wQ .quar s b
      fin_cases b
      · norm_num [wQ]
      · exact absurd rfl h1
      · exact absurd rfl h2
    · show wQ .isoMiss 0 1 + wQ .isoMiss 0 2 < wQ .quar 0 1 + wQ .quar 0 2
      norm_num [wQ]
  refine ⟨⟨Or.inr rfl, fun l' hl' => ?_⟩, hsup, Contract.not_justified_of_superior (Or.inr rfl) hsup,
    mk_badMinority⟩
  obtain rfl | rfl : l' = LQ.isoMiss ∨ l' = LQ.quar := hl'
  · refine not_superior_of_floor (t := 3) (fun s b => ?_) ⟨0, 1, by show wQ .isoMiss 0 1 < 3; norm_num [wQ]⟩
    show (3 : ℝ) ≤ (if b = 0 then 3 else 6)
    split_ifs <;> norm_num
  · exact superior_irrefl _

inductive LV

  | mand

  | opt

noncomputable def wV : LV → Fin 3 → B → ℝ
  | .mand, _, _ => 6
  | .opt, s, b => if b = 1 then 8 else if s = b then 2 else 6

noncomputable abbrev cV : Contract worldK := mk LV Set.univ wV

theorem mandate_results (compt : cV.State → worldK.Being → Prop) :
    ¬ cV.PrefersP (cV.judged compt .mand .opt 1) (cV.welfare .mand) ∧ cV.Superior .mand .opt ∧
      cV.Justified .mand ∧ ¬ cV.Justified .opt ∧ BadMinority cV := by
  have hsup : cV.Superior .mand .opt :=
    superior_of_floor (t := 6) (fun _ _ => le_rfl) (Filter.Eventually.of_forall fun T => by
      rw [upto_univ]
      show ∑ s : Fin 3, ∑ b : B, (1 : ℝ) * 1 * (wV .opt s b - 6) < 0
      norm_num [Fin.sum_univ_three, wV])
  refine ⟨vaccineMandate_stands (t := 6) (fun _ _ => le_rfl)
      ⟨0, 0, by decide, by show wV .opt 0 0 < 6; norm_num [wV]⟩, hsup,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup, mk_badMinority⟩
  cases l' with
  | mand => exact superior_irrefl _
  | opt => exact Contract.superior_asymm hsup

inductive LB

  | toA

  | toB

noncomputable def wE : LB → Fin 3 → B → ℝ
  | .toA, _, b => if b = 0 then 9 else 5
  | .toB, _, b => if b = 1 then 8 else 5

noncomputable def wU : LB → Fin 3 → B → ℝ
  | .toA, _, b => if b = 0 then 9 else if b = 1 then 1 else 5
  | .toB, _, b => if b = 1 then 4 else 5

noncomputable abbrev cBE : Contract worldK := mk LB Set.univ wE

noncomputable abbrev cBU : Contract worldK := mk LB Set.univ wU

theorem benefit_results : cBE.Superior .toA .toB ∧ ¬ cBE.Justified .toB ∧ cBE.Justified .toA ∧ BadMinority cBE := by
  have hsup : cBE.Superior .toA .toB := by
    refine byBenefit_superior (x := 0) (y := 1) (β := fun _ => 5) (gA := 4) (gB := 3) (by decide) rfl
      (by norm_num) (by norm_num) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s b h0 h1 => ?_)
    · show wE .toA s 0 = 5 + 4
      norm_num [wE]
    · show wE .toA s 1 = 5
      norm_num [wE]
    · show wE .toB s 0 = 5
      norm_num [wE]
    · show wE .toB s 1 = 5 + 3
      norm_num [wE]
    · show wE .toB s b ≤ wE .toA s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wE]
  refine ⟨hsup, Contract.not_justified_of_superior (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mk_badMinority⟩
  cases l' with
  | toA => exact superior_irrefl _
  | toB => exact Contract.superior_asymm hsup

theorem urgency_split : cBU.Justified .toA ∧ cBU.Justified .toB ∧ BadMinority cBU := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | toA => exact superior_irrefl _
    | toB =>
      exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
        rw [mk_value, mk_value]
        norm_num [Fin.sum_univ_three, wU])
  · cases l' with
    | toA =>
      refine not_superior_of_floor (t := 4) (fun s b => ?_) ⟨0, 1, by show wU .toA 0 1 < 4; norm_num [wU]⟩
      show (4 : ℝ) ≤ (if b = 1 then 4 else 5)
      split_ifs <;> norm_num
    | toB => exact superior_irrefl _

end Models

@[deprecated (since := "2026-12-11")] alias threshold_optimal := Lex.threshold_optimal
@[deprecated (since := "2026-12-11")] alias weakest := Lex.Aggregate.weakest
@[deprecated (since := "2026-12-11")] alias bestShot := Lex.Aggregate.bestShot
@[deprecated (since := "2026-12-11")] alias weakest_le := Lex.Aggregate.weakest_le
@[deprecated (since := "2026-12-11")] alias le_weakest := Lex.Aggregate.le_weakest

end Lex.Health
