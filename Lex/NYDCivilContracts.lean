import Lex.RankFree
import Lex.BoundedTransfers
import Lex.Employment

open Finset

namespace Lex
namespace NYDCivilContracts

open Classical

section GoodFaith

variable {ι : Type*} (I : Finset ι) (p x y : ι → ℝ)

def gfTerm (i : ι) : Prop := y i ≤ x i

noncomputable def joint (R : ι → Prop) : ℝ := ∑ i ∈ I, p i * (if R i then x i - y i else 0)

noncomputable def gainA (R : ι → Prop) : ℝ := ∑ i ∈ I, p i * (if R i then x i else 0)
noncomputable def costB (R : ι → Prop) : ℝ := ∑ i ∈ I, p i * (if R i then y i else 0)

theorem joint_eq (R : ι → Prop) : joint I p x y R = gainA I p x R - costB I p y R := by
  unfold joint gainA costB
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

variable {I p x y}

theorem joint_le_gf (hp : ∀ i ∈ I, 0 ≤ p i) (R : ι → Prop) : joint I p x y R ≤ joint I p x y (gfTerm x y) := by
  unfold joint gfTerm
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
  by_cases hR : R i <;> by_cases hg : y i ≤ x i <;> simp only [hR, hg, if_true, if_false] <;> linarith

theorem gf_pareto (hp : ∀ i ∈ I, 0 ≤ p i) (R : ι → Prop) (t : ℝ) :
    ∃ t' : ℝ, gainA I p x R - t ≤ gainA I p x (gfTerm x y) - t' ∧
      t - costB I p y R ≤ t' - costB I p y (gfTerm x y) := by
  refine ⟨t + (gainA I p x (gfTerm x y) - gainA I p x R), by linarith, ?_⟩
  have h := joint_le_gf (x := x) (y := y) hp R
  rw [joint_eq, joint_eq] at h
  linarith

theorem gf_prefers (hp : ∀ i ∈ I, 0 ≤ p i) (R : ι → Prop) (t : ℝ) :
    ∃ t' : ℝ, ∀ φ, Chooser φ → φ (gainA I p x R - t) + φ (t - costB I p y R) ≤
      φ (gainA I p x (gfTerm x y) - t') + φ (t' - costB I p y (gfTerm x y)) := by
  obtain ⟨t', h1, h2⟩ := gf_pareto (x := x) (y := y) hp R t
  exact ⟨t', fun φ hφ => add_le_add (hφ.1 h1) (hφ.1 h2)⟩

end GoodFaith

section Estimate

variable {Ω : Type*} (w c : Ω → ℝ)

noncomputable def expPos (A : Finset Ω) (P : ℝ) : ℝ := ∑ ω ∈ A, w ω * (P - c ω)

noncomputable def meanLoss (A : Finset Ω) : ℝ := (∑ ω ∈ A, w ω * c ω) / ∑ ω ∈ A, w ω

variable {w c}

theorem expPos_eq (A : Finset Ω) (P : ℝ) :
    expPos w c A P = P * ∑ ω ∈ A, w ω - ∑ ω ∈ A, w ω * c ω := by
  unfold expPos
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem floor_iff {A : Finset Ω} (hW : 0 < ∑ ω ∈ A, w ω) (P : ℝ) :
    0 ≤ expPos w c A P ↔ meanLoss w c A ≤ P := by
  rw [expPos_eq, meanLoss, div_le_iff₀ hW]
  constructor <;> intro h <;> linarith

theorem mediant_lt {a b c' d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a / b < c' / d) : (a + c') / (b + d) < c' / d := by
  rw [div_lt_div_iff₀ hb hd] at h
  rw [div_lt_div_iff₀ (by linarith) hd]
  nlinarith

theorem pooled_lt_high {A B : Finset Ω} (hAB : Disjoint A B) (hA : 0 < ∑ ω ∈ A, w ω) (hB : 0 < ∑ ω ∈ B, w ω)
    (hlt : meanLoss w c A < meanLoss w c B) : meanLoss w c (A ∪ B) < meanLoss w c B := by
  unfold meanLoss at *
  rw [Finset.sum_union hAB, Finset.sum_union hAB]
  exact mediant_lt hA hB hlt

theorem pooled_floor_hurts {A B : Finset Ω} (hAB : Disjoint A B) (hA : 0 < ∑ ω ∈ A, w ω) (hB : 0 < ∑ ω ∈ B, w ω)
    (hlt : meanLoss w c A < meanLoss w c B) : expPos w c B (meanLoss w c (A ∪ B)) < 0 := by
  have h := pooled_lt_high hAB hA hB hlt
  by_contra hn
  exact absurd ((floor_iff hB _).1 (not_lt.1 hn)) (not_le.2 h)

theorem refined_floor_whole {κ : Type*} (K : Finset κ) (cls : κ → Finset Ω) (hW : ∀ k ∈ K, 0 < ∑ ω ∈ cls k, w ω) :
    ∀ k ∈ K, 0 ≤ expPos w c (cls k) (meanLoss w c (cls k)) :=
  fun k hk => (floor_iff (hW k hk) _).2 le_rfl

end Estimate

section Sorting

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop} {lE l : C.Law}

theorem gated_eq_max (hS : Contract.Sorting v ok) (s : C.State) (i : ι) :
    Contract.gated (ok s i) (v s i) = max (v s i) 0 := by
  unfold Contract.gated
  by_cases h : ok s i
  · rw [if_pos h, max_eq_left (hS.pass s i h)]
  · rw [if_neg h, max_eq_right (hS.fail s i h)]

theorem alloc_total_eq_max (hS : Contract.Sorting v ok) (hE : Contract.Alloc C G lE I base v ok) (s : C.State) :
    Contract.total C G lE s = base s + ∑ i ∈ I, max (v s i) 0 := by
  rw [hE.total_eq s]
  congr 1
  exact Finset.sum_congr rfl fun i _ => gated_eq_max hS s i

def AB (C : Contract W) (G : Finset W.Being) (l : C.Law) (I : Finset ι) (base : C.State → ℝ)
    (v : C.State → ι → ℝ) : Prop :=
  ∀ s, Contract.total C G l s ≤ base s + ∑ i ∈ I, max (v s i) 0

theorem justified_total_eq (hS : Contract.Sorting v ok) (hT : Contract.BoundedTransfers C G)
    (hE : Contract.Alloc C G lE I base v ok) (hEf : lE ∈ C.feasible) (hAB : AB C G l I base v)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b) (hj : C.Justified l) :
    ∀ s, Contract.total C G l s = Contract.total C G lE s := by
  have hge : ∀ s, Contract.total C G l s ≤ Contract.total C G lE s := fun s => by
    rw [alloc_total_eq_max hS hE]; exact hAB s
  intro s
  by_contra hne
  exact Contract.BoundedTransfers.not_justified_of_redistribution hT hEf hout hge
    ⟨s, lt_of_le_of_ne (hge s) hne⟩ hj

theorem justified_total_ge {l' : C.Law} (hT : Contract.BoundedTransfers C G) (hl' : l' ∈ C.feasible)
    (hge : ∀ s, Contract.total C G l s ≤ Contract.total C G l' s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hj : C.Justified l) :
    ∀ s, Contract.total C G l s = Contract.total C G l' s := by
  intro s
  by_contra hne
  exact Contract.BoundedTransfers.not_justified_of_redistribution hT hl' hout hge
    ⟨s, lt_of_le_of_ne (hge s) hne⟩ hj

end Sorting

section Claim

noncomputable def outA (V L : ℝ) : ℝ := if L < V then V - L else 0

noncomputable def outW (V S L : ℝ) : ℝ := if L < V then L - S else 0

theorem liability_prefers {V S L L' : ℝ} (hL : L ≤ L') (hLS : L' ≤ S) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (outA V L) + φ (outW V S L) ≤ φ (outA V L') + φ (outW V S L') := by
  unfold outA outW
  by_cases h' : L' < V
  · have h : L < V := lt_of_le_of_lt hL h'
    rw [if_pos h, if_pos h, if_pos h', if_pos h']
    refine RankFree.two_le hφ ?_ (by linarith)
    rw [min_eq_right (by linarith : L - S ≤ V - L), min_eq_right (by linarith : L' - S ≤ V - L')]
    linarith
  · by_cases h : L < V
    · rw [if_pos h, if_pos h, if_neg h', if_neg h']
      refine RankFree.two_le hφ ?_ (by have := not_lt.1 h'; linarith)
      rw [min_self]
      exact (min_le_right _ _).trans (by linarith)
    · rw [if_neg h, if_neg h, if_neg h', if_neg h']

theorem secured_prefers {V S a E : ℝ} (hE : 0 ≤ E) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (outA V (min S a)) + φ (outW V S (min S a)) ≤
      φ (outA V (min S (a + E))) + φ (outW V S (min S (a + E))) :=
  liability_prefers (min_le_min_left S (by linarith)) (min_le_left _ _) hφ

theorem secured_efficient {V S a E : ℝ} (hcov : S ≤ a + E) : min S (a + E) < V ↔ S < V := by
  rw [min_eq_left hcov]

theorem secured_util_strict {V S a E : ℝ} (hcov : S ≤ a + E) (hlo : min S a < V) (hVS : V < S) :
    outA V (min S a) + outW V S (min S a) < outA V (min S (a + E)) + outW V S (min S (a + E)) := by
  unfold outA outW
  have hn : ¬ min S (a + E) < V := by rw [min_eq_left hcov]; linarith
  rw [if_pos hlo, if_pos hlo, if_neg hn, if_neg hn]
  linarith

end Claim

section Severance

noncomputable def stock (ρ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => ρ * stock ρ g t + g t

noncomputable def sev (β ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℝ := (1 - β) * stock ρ g t

theorem sev_step (β ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) : sev β ρ g (t + 1) = ρ * sev β ρ g t + (1 - β) * g t := by
  show (1 - β) * (ρ * stock ρ g t + g t) = ρ * ((1 - β) * stock ρ g t) + (1 - β) * g t
  ring

theorem sev_aligns (β w0 v ρ : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    Employment.nashWage β w0 (sev β ρ g t) (v + stock ρ g t) - Employment.nashWage β w0 0 v = stock ρ g t := by
  have h := Employment.severance_aligns β w0 v (stock ρ g t) 0
  unfold sev
  linarith

theorem stock_const_one (g : ℝ) (t : ℕ) : stock 1 (fun _ => g) t = t * g := by
  induction t with
  | zero => simp [stock]
  | succ n ih => rw [stock, ih]; push_cast; ring

theorem stock_const_closed {ρ : ℝ} (hρ : ρ ≠ 1) (g : ℝ) (t : ℕ) :
    stock ρ (fun _ => g) t = g * (1 - ρ ^ t) / (1 - ρ) := by
  have h1 : (1 - ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  induction t with
  | zero => simp [stock]
  | succ n ih =>
    rw [stock, ih]
    field_simp
    ring

theorem stock_le_const {ρ g : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hg : 0 ≤ g) (t : ℕ) :
    stock ρ (fun _ => g) t ≤ g / (1 - ρ) := by
  rw [stock_const_closed hρ1.ne g t, div_le_div_iff_of_pos_right (by linarith)]
  have : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
  nlinarith

theorem stock_mono_const {ρ g : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hg : 0 ≤ g) (t : ℕ) :
    stock ρ (fun _ => g) t ≤ stock ρ (fun _ => g) (t + 1) := by
  rcases hρ1.eq_or_lt with rfl | hlt
  · rw [stock_const_one, stock_const_one]; push_cast; nlinarith
  · have hb := stock_le_const hρ0 hlt hg t
    rw [stock]
    rw [le_div_iff₀ (by linarith)] at hb
    nlinarith

end Severance

section Lien

noncomputable def victimsLF (K A p T : ℝ) : ℝ := min T (K + A - min p A)

theorem lien_ge_nowork {K A p T : ℝ} (hA : 0 ≤ A) : min T K ≤ victimsLF K A p T := by
  unfold victimsLF
  exact min_le_min_left T (by linarith [min_le_right p A])

theorem lien_ge_cash {K A p T : ℝ} : min T (K - p + A) ≤ victimsLF K A p T := by
  unfold victimsLF
  exact min_le_min_left T (by linarith [min_le_left p A])

theorem beyond_le_lien {K A p T : ℝ} (hK : 0 ≤ K) : min T (K + A - min p (K + A)) ≤ victimsLF K A p T := by
  unfold victimsLF
  refine min_le_min_left T ?_
  have : min p A ≤ min p (K + A) := min_le_min_left p (by linarith)
  linarith

theorem beyond_lt_nowork {K A p T : ℝ} (hpA : A < p) (hpKA : p ≤ K + A) (hT : K + A - p < T) :
    min T (K + A - min p (K + A)) < min T K := by
  rw [min_eq_left hpKA, min_eq_right hT.le]
  exact lt_min hT (by linarith)

end Lien

section Copying

theorem deterred_copy_iff {oK oE wc z : ℝ} :
    (∀ φ, Chooser φ → φ oK + φ wc ≤ φ oE + φ z) ↔ (min oK wc ≤ min oE z ∧ oK - oE ≤ z - wc) := by
  rw [RankFree.two_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem deterred_copy_util {oK oE wc z : ℝ} (hwz : z ≤ wc) (hgain : oE < oK) : oE + z < oK + wc := by
  linarith

end Copying

section Register

theorem register_cheaper_iff {R n cCase cLook : ℝ} : R + n * cLook < n * cCase ↔ R < n * (cCase - cLook) := by
  constructor <;> intro h <;> nlinarith

end Register

end NYDCivilContracts
end Lex
