import Lex.Assemble
import Lex.Axioms

open Finset

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

def SharesGain (C : Contract W) (G : Finset W.Being) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, ∃ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) ∧
    WithTransfers C G l'' l' τ ∧ ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b

def SharesGains (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, (∀ s, total C G l s ≤ total C G l' s) → SharesGain C G l l'

variable {G : Finset W.Being} {l l' l'' : C.Law}

theorem total_withTransfers {τ : C.State → W.Being → ℝ} (h : WithTransfers C G l'' l' τ) (s : C.State) :
    total C G l'' s = total C G l' s + ∑ b ∈ G, τ s b := by
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb => by rw [h s b, ite_eq_left hb]

theorem sharesGain_iff : SharesGain C G l l' ↔ ∃ l'' ∈ C.feasible,
    (∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b) ∧ (∀ s, total C G l'' s = total C G l' s) ∧
    ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b := by
  classical
  constructor
  · rintro ⟨l'', hl'', τ, hτ, hw, hge⟩
    refine ⟨l'', hl'', fun s b hb => ?_, fun s => ?_, hge⟩
    · rw [hw s b, ite_eq_right hb, add_zero]
    · rw [total_withTransfers hw s, hτ s, add_zero]
  · rintro ⟨l'', hl'', hout, htot, hge⟩
    refine ⟨l'', hl'', fun s b => C.welfare l'' s b - C.welfare l' s b, fun s => ?_, fun s b => ?_, hge⟩
    · rw [Finset.sum_sub_distrib]
      have := htot s
      unfold total at this
      linarith
    · by_cases hb : b ∈ G
      · rw [ite_eq_left hb]; ring
      · rw [ite_eq_right hb, hout s b hb, add_zero]

theorem SharesGain.bounds (h : SharesGain C G l l') : ∃ l'' ∈ C.feasible,
    (∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b) ∧
    ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b ∧
      C.welfare l'' s b ≤ C.welfare l s b + (total C G l' s - total C G l s) := by
  classical
  obtain ⟨l'', hl'', hout, htot, hge⟩ := sharesGain_iff.1 h
  refine ⟨l'', hl'', hout, fun s b hb => ⟨hge s b hb, ?_⟩⟩
  have hsplit : total C G l'' s - C.welfare l'' s b = ∑ c ∈ G.erase b, C.welfare l'' s c := by
    unfold total; rw [← Finset.add_sum_erase G _ hb]; ring
  have hsplit' : total C G l s - C.welfare l s b = ∑ c ∈ G.erase b, C.welfare l s c := by
    unfold total; rw [← Finset.add_sum_erase G _ hb]; ring
  have hrest : ∑ c ∈ G.erase b, C.welfare l s c ≤ ∑ c ∈ G.erase b, C.welfare l'' s c :=
    Finset.sum_le_sum fun c hc => hge s c (Finset.mem_of_mem_erase hc)
  have := htot s
  linarith

theorem SharesGain.total_le (h : SharesGain C G l l') (s : C.State) : total C G l s ≤ total C G l' s := by
  obtain ⟨l'', -, -, htot, hge⟩ := sharesGain_iff.1 h
  rw [← htot s]
  exact Finset.sum_le_sum fun b hb => hge s b hb

theorem SharesGain.paretoBetter (h : SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hgt : ∃ s, total C G l s < total C G l' s) :
    ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l := by
  obtain ⟨l'', hl'', hout'', htot, hge⟩ := sharesGain_iff.1 h
  refine ⟨l'', hl'', fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · exact hge s b hb
    · rw [hout'' s b hb]; exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    rw [← htot s] at hs
    obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt hs
    exact ⟨s, b, hb⟩

theorem SharesGain.not_justified (h : SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l := fun hj =>
  hj.efficient (h.paretoBetter hout hgt)

theorem SharesGain.not_justified_of_waste (hS : SharesGain C G l l') (h : Waste C G l l') : ¬ C.Justified l :=
  hS.not_justified h.out h.lt

theorem Redistributable.sharesGain (hR : Redistributable C G l')
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  classical
  rcases G.eq_empty_or_nonempty with hG | hG
  · obtain ⟨l'', hl'', hw⟩ := hR (fun _ _ => 0) fun s => by simp
    exact ⟨l'', hl'', fun _ _ => 0, fun s => by simp, hw, fun s b hb => by simp [hG] at hb⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set τ : C.State → W.Being → ℝ := fun s b =>
    C.welfare l s b - C.welfare l' s b + (total C G l' s - total C G l s) / G.card with hτdef
  have hτ : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    simp only [hτdef]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne']
    simp only [total]
    ring
  obtain ⟨l'', hl'', hw⟩ := hR τ hτ
  refine ⟨l'', hl'', τ, hτ, hw, fun s b hb => ?_⟩
  rw [hw s b, ite_eq_left hb]
  simp only [hτdef]
  have : 0 ≤ (total C G l' s - total C G l s) / G.card := div_nonneg (sub_nonneg.2 (hge s)) hn.le
  linarith

theorem Transfers.sharesGain (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' :=
  Redistributable.sharesGain (hT l' hl') hge

theorem Transfers.sharesGains (hT : Transfers C G) : SharesGains C G :=
  fun _ _ _ hl' hge => hT.sharesGain hl' hge

theorem Compensates.sharesGain (hc : Compensates C G l'' l' l) (hl'' : l'' ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  classical
  refine sharesGain_iff.2 ⟨l'', hl'', fun s b hb => by rw [hc s b, ite_eq_right hb], fun s => ?_, fun s b hb => ?_⟩
  · rcases G.eq_empty_or_nonempty with hG | hG
    · simp [total, hG]
    have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
    unfold total
    rw [Finset.sum_congr rfl fun b hb => by rw [hc s b, ite_eq_left hb], Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]
    unfold total
    ring
  · rw [hc s b, ite_eq_left hb]
    have : 0 ≤ (total C G l' s - total C G l s) / G.card := div_nonneg (sub_nonneg.2 (hge s)) (Nat.cast_nonneg _)
    linarith

theorem TU.sharesGains (hTU : TU C G) : SharesGains C G := by
  intro l hl l' hl' hge
  obtain ⟨l'', hl'', hc⟩ := hTU l hl l' hl' hge
  exact hc.sharesGain hl'' hge

theorem sharesGain_of_le (hl' : l' ∈ C.feasible) (hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b) :
    SharesGain C G l l' :=
  ⟨l', hl', fun _ _ => 0, fun _ => by simp, fun s b => by simp, hle⟩

theorem Transfers.exists_welfare_eq (hT : Transfers C G) {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G)
    (hac : a ≠ c) (hl : l ∈ C.feasible) (s₀ : C.State) (M : ℝ) : ∃ l'' ∈ C.feasible, C.welfare l'' s₀ a = M := by
  classical
  set d : C.State → ℝ := fun s => M - C.welfare l s a with hd
  obtain ⟨l'', hl'', hw⟩ := hT l hl (fun s b => (if b = a then d s else 0) - if b = c then d s else 0) (by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' G a, Finset.sum_ite_eq' G c, ite_eq_left ha, ite_eq_left hc, sub_self])
  refine ⟨l'', hl'', ?_⟩
  rw [hw s₀ a]
  simp [ha, hac, hd]

theorem welfare_le_of_presentEnv {e0 : ℝ} (hP : PresentEnv C e0) {b : W.Being} (hb : W.gen b = 0) (l : C.Law)
    (s : C.State) : C.welfare l s b ≤ C.good b (C.regen .earth e0) e0 := by
  have hpl : W.place b = .earth := W.earth_now b hb
  have hsh : C.share l s b ≤ C.use l s .earth 0 := by
    have := C.budget l s .earth 0 {b} (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact ⟨hpl, hb⟩)
    rwa [Finset.sum_singleton] at this
  have huse : C.use l s .earth 0 ≤ C.regen .earth e0 := by
    have h1 := C.env_step l s .earth 0
    have h2 := C.env_nonneg l s .earth 1
    rw [hP.present l s] at h1
    linarith
  have hw := C.welfare_eq l s b
  rw [hpl, hb, hP.present l s] at hw
  have hg : C.good b (C.share l s b) e0 ≤ C.good b (C.regen .earth e0) e0 :=
    C.good_mono_share b e0 (hsh.trans huse)
  linarith [C.suffering_nonneg l s b]

theorem welfare_ge_of_not_sentient {b : W.Being} (hb : ¬ W.sentient b) (l : C.Law) (s : C.State) :
    C.good b 0 0 ≤ C.welfare l s b := by
  rw [C.welfare_eq l s b, C.suffering_sentient l s b hb, sub_zero]
  exact (C.good_mono_env b 0 (C.env_nonneg l s _ _)).trans (C.good_mono_share b _ (C.share_nonneg l s b))

theorem not_transfers_of_presentEnv [Nonempty C.State] {e0 : ℝ} (hP : PresentEnv C e0) {a c : W.Being}
    (ha : a ∈ G) (hc : c ∈ G) (hac : a ≠ c) (hgen : W.gen a = 0) (hne : C.feasible.Nonempty) :
    ¬ Transfers C G := by
  intro hT
  obtain ⟨l, hl⟩ := hne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  obtain ⟨l'', -, hw⟩ := hT.exists_welfare_eq ha hc hac hl s (C.good a (C.regen .earth e0) e0 + 1)
  have := welfare_le_of_presentEnv hP hgen l'' s
  linarith

theorem not_transfers_of_not_sentient [Nonempty C.State] {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G) (hac : a ≠ c)
    (hs : ¬ W.sentient a) (hne : C.feasible.Nonempty) : ¬ Transfers C G := by
  intro hT
  obtain ⟨l, hl⟩ := hne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  obtain ⟨l'', -, hw⟩ := hT.exists_welfare_eq ha hc hac hl s (C.good a 0 0 - 1)
  have := welfare_ge_of_not_sentient (C := C) hs l'' s
  linarith

theorem Transfers.sentient [Nonempty C.State] (hT : Transfers C G) {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G)
    (hac : a ≠ c) (hne : C.feasible.Nonempty) : W.sentient a := by
  by_contra hs
  exact not_transfers_of_not_sentient ha hc hac hs hne hT

theorem Waste.not_justified_of_sharesGain (h : Waste C G l l') (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste h

theorem SharesGain.not_justified_of_surplus [Nonempty C.State] {k0 : C.State → ℝ} {x y : ℝ}
    (hS : SharesGain C G l l') (hx : Surplus C G k0 l x) (hy : Surplus C G k0 l' y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by rw [hx s, hy s]; linarith⟩

theorem SharesGain.not_justified_of_total [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hS : SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l :=
  hS.not_justified_of_surplus hl hl'' hout hxy

theorem SharesGain.costlier_not_justified [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hS : SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s - x) (hlc : ∀ s, total C G l' s = κ s - y) (hxy : y < x) :
    ¬ C.Justified l :=
  hS.not_justified_of_total (x := -x) (y := -y) hout (fun s => by rw [hl s]; ring)
    (fun s => by rw [hlc s]; ring) (neg_lt_neg hxy)

theorem SocialCost.not_justified_of_sharesGain [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hS : SharesGain C G l l') (hxy : y < x) : ¬ C.Justified l :=
  hS.costlier_not_justified h.out h.total_l h.total_l' hxy

theorem Costlier.not_justified_of_sharesGain {κ : C.State → ℝ} (h : Costlier C G l l' κ)
    (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste h.waste

theorem Burns.not_justified_of_sharesGain {L : C.State → ℝ} (h : Burns C G l l' L) (hS : SharesGain C G l l') :
    ¬ C.Justified l :=
  hS.not_justified_of_waste h.waste

theorem SharesGain.not_justified_of_loss [Nonempty C.State] {k0 : C.State → ℝ} {x L L' : ℝ}
    (hS : SharesGain C G l l') (hl : Surplus C G k0 l (x - L)) (hlS : Surplus C G k0 l' (x - L'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hLL : L' < L) : ¬ C.Justified l :=
  hS.not_justified_of_surplus hl hlS hout (by linarith)

theorem SharesGain.not_justified_of_per_item [Nonempty C.State] {k0 : C.State → ℝ} {x n w w' : ℝ}
    (hS : SharesGain C G l l') (hl : Surplus C G k0 l (x + n * w)) (hlS : Surplus C G k0 l' (x + n * w'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hn : 0 < n) (hw : w < w') : ¬ C.Justified l :=
  hS.not_justified_of_surplus hl hlS hout (by nlinarith)

open Selection in

theorem Selects.not_justified_of_sharesGain {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d) (h' : Selects C G I w v κ l' (best v))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀) (hm : Mismatch v d i₀) (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste (h.waste h' hw hout hi hw₀ hm)

section Allocations

variable {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX goE ok : C.State → ι → Prop}

theorem Alloc.not_justified_of_corrects_sharesGain (hX : Alloc C G l I base v goX)
    (hE : Alloc C G l' I base v goE) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste (Alloc.waste_of hX hE hout hXE hEX herr)

theorem Alloc.not_justified_of_sharesGain (hX : Alloc C G l I base v goX)
    (hE : Alloc C G l' I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i)) (hS : SharesGain C G l l') :
    ¬ C.Justified l :=
  hS.not_justified_of_waste (Alloc.waste hX hE hout herr)

theorem Sorting.not_justified_of_sharesGain (hSo : Sorting v ok) (hX : Alloc C G l I base v goX)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste (hSo.waste hX hE hout herr)

theorem Sorting.all_not_justified_of_sharesGain (hSo : Sorting v ok) (hX : Alloc C G l I base v fun _ _ => True)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ ok s i ∧ v s i < 0) (hS : SharesGain C G l l') : ¬ C.Justified l := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩ hS

theorem Sorting.none_not_justified_of_sharesGain (hSo : Sorting v ok) (hX : Alloc C G l I base v fun _ _ => False)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hS : SharesGain C G l l') : ¬ C.Justified l := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩ hS

end Allocations

section Pairs

variable [DecidableEq W.Being] {x y : W.Being}

theorem SharesGain.not_justified_of_pairTotal (hxy : x ≠ y) (hS : SharesGain C {x, y} l l')
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) : ¬ C.Justified l := by
  have ht : ∀ (k : C.Law) s, total C {x, y} k s = C.welfare k s x + C.welfare k s y :=
    fun k s => by unfold total; rw [Finset.sum_pair hxy]
  refine hS.not_justified (fun s b hb => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hrest s b hb.1 hb.2
  · obtain ⟨s, hs⟩ := hgt
    exact ⟨s, by rw [ht, ht]; exact hs⟩

theorem JointCost.not_justified_of_sharesGain {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c')
    (hxy : x ≠ y) (hS : SharesGain C {x, y} l l') (hlt : ∃ s, c' s < c s) : ¬ C.Justified l := by
  refine hS.not_justified_of_pairTotal hxy h.rest ?_
  obtain ⟨s, hs⟩ := hlt
  exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

end Pairs

def SharesSure (C : Contract W) (G : Finset W.Being) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, ∃ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) ∧
    WithTransfers C G l'' l' τ ∧ ∃ c : W.Being → ℝ, ∀ b ∈ G, (∀ s, C.welfare l'' s b = c b) ∧
      ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b

theorem SharesSure.not_justified {τ0 : ℝ} (h : SharesSure C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ0)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s < mass C * τ0) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', τ, hτ, hw, c, hc⟩ := h
  have hst : C.states.Nonempty := by
    rcases C.states.eq_empty_or_nonempty with he | hne
    · exfalso; simp [he, mass] at hmean
    · exact hne
  obtain ⟨s0, -⟩ := hst
  have htot : τ0 = ∑ b ∈ G, c b := by
    rw [← hsure s0, ← add_zero (total C G l' s0), ← hτ s0, ← total_withTransfers hw s0]
    exact Finset.sum_congr rfl fun b hb => (hc b hb).1 s0
  have hswap : ∑ s ∈ C.states, C.prob s * total C G l s =
      ∑ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hlt : ∑ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b < ∑ b ∈ G, mass C * c b := by
    rw [← hswap, ← Finset.mul_sum, ← htot]; exact hmean
  obtain ⟨b0, hb0, hlt0⟩ := Finset.exists_lt_of_sum_lt hlt
  have hO : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b, ite_eq_right hb, add_zero]; exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · exact expect_le_of_floor (x := c b) (fun s => ((hc b hb).1 s).ge) (hc b hb).2 hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO s b hb)) (C.prob_pos s).le
  have hstrict : C.expect id l b0 < C.expect id l'' b0 := by
    have e1 : C.expect id l'' b0 = mass C * c b0 := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare l'' s b0) = mass C * c b0
      rw [mass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by simp only [id, (hc b0 hb0).1 s]
    rw [e1]
    exact hlt0
  exact not_justified_of_superior hl'' (superior_of_expect' hle chooser_id hstrict)

theorem Redistributable.sharesSure [Nonempty C.State] {τ0 : ℝ} (hR : Redistributable C G l')
    (hsure : ∀ s, total C G l' s = τ0) (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ0) :
    SharesSure C G l l' := by
  classical
  rcases G.eq_empty_or_nonempty with hG | hG
  · obtain ⟨l'', hl'', hw⟩ := hR (fun _ _ => 0) fun s => by simp
    exact ⟨l'', hl'', fun _ _ => 0, fun s => by simp, hw, fun _ => 0, fun b hb => by simp [hG] at hb⟩
  have hP : 0 < mass C := by
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C with hM
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b ≤ τ0 := by
    have : (∑ b ∈ G, M b) * mass C ≤ τ0 * mass C := by rw [hsumM]; linarith
    exact le_of_mul_le_mul_right this hP
  set δ : ℝ := (τ0 - ∑ b ∈ G, M b) / G.card with hδ
  have hδnn : 0 ≤ δ := div_nonneg (by linarith) hn.le
  have hcardδ : (G.card : ℝ) * δ = τ0 - ∑ b ∈ G, M b := by rw [hδ]; field_simp
  have hτ : ∀ s, ∑ b ∈ G, (M b + δ - C.welfare l' s b) = 0 := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have := hsure s
    simp only [total] at this
    rw [this]
    ring
  obtain ⟨l'', hl'', hw⟩ := hR _ hτ
  refine ⟨l'', hl'', _, hτ, hw, fun b => M b + δ, fun b hb => ⟨fun s => ?_, ?_⟩⟩
  · rw [hw s b, ite_eq_left hb]; ring
  · rw [← hMm b]; nlinarith

theorem Transfers.sharesSure [Nonempty C.State] {τ0 : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hsure : ∀ s, total C G l' s = τ0) (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ0) :
    SharesSure C G l l' :=
  Redistributable.sharesSure (hT l' hl') hsure hmean

theorem SharesSure.not_justified_of_risk (h : SharesSure C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', τ, -, hw, c, hc⟩ := h
  have hO : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b, ite_eq_right hb, add_zero]; exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · exact expect_le_of_floor (x := c b) (fun s => ((hc b hb).1 s).ge) (hc b hb).2 hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO s b hb)) (C.prob_pos s).le
  have hbelow : ∃ s, C.welfare l s b₀ < c b₀ := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hz : ∑ s ∈ C.states, C.prob s * (C.welfare l s b₀ - c b₀) ≤ 0 := by
      have e : ∀ s ∈ C.states, C.prob s * (C.welfare l s b₀ - c b₀) =
          C.prob s * C.welfare l s b₀ - C.prob s * c b₀ := fun s _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have := (hc b₀ hb₀).2
      rw [mass] at this
      linarith
    have hnn : ∀ s ∈ C.states, 0 ≤ C.prob s * (C.welfare l s b₀ - c b₀) := fun s _ =>
      mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hno s))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hz (Finset.sum_nonneg hnn))
    have q : ∀ s, C.welfare l s b₀ = c b₀ := fun s => by
      rcases mul_eq_zero.1 (hall s (C.mem_states s)) with h | h
      · exact absurd h (C.prob_pos s).ne'
      · linarith
    exact hrisk ((q s₁).trans (q s₂).symm)
  obtain ⟨s₀, hs₀⟩ := hbelow
  have hstrict : C.expect (fun z => min z (c b₀)) l b₀ < C.expect (fun z => min z (c b₀)) l'' b₀ := by
    unfold expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · rw [(hc b₀ hb₀).1 s]; simp only [min_self]; exact min_le_right _ _
    · rw [(hc b₀ hb₀).1 s₀]; simp only [min_self, min_eq_left hs₀.le]; exact hs₀
  exact not_justified_of_superior hl'' (superior_of_expect' hle (chooser_min _) hstrict)

theorem JointCost.not_justified_of_mean_sharesSure [DecidableEq W.Being] {x y : W.Being} {κ c c' : C.State → ℝ}
    (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (hS : SharesSure C {x, y} l l') {k f : ℝ} (hk : ∀ s, κ s = k)
    (hsure : ∀ s, c' s = f) (hmean : mass C * f < ∑ s ∈ C.states, C.prob s * c s) : ¬ C.Justified l := by
  have ht : ∀ (m : C.Law) s, total C {x, y} m s = C.welfare m s x + C.welfare m s y :=
    fun m s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  refine hS.not_justified (τ0 := k - f) (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  · rw [ht, h.pair', hk, hsure]
  · have e : ∑ s ∈ C.states, C.prob s * total C {x, y} l s =
        mass C * k - ∑ s ∈ C.states, C.prob s * c s := by
      rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [ht, h.pair, hk]; ring
    rw [e, mul_sub]
    linarith

end Contract

end Lex

namespace Lex.SharesGainModel

open Finset Contract

def kindM : Fin 3 → Kind := ![.human, .ai, .human]

def substrateM : Fin 3 → Substrate := ![.body, .cyber, .body]

abbrev world : World where
  Being := Fin 3
  Entity := Empty
  kind := kindM
  substrate := substrateM
  place _ := .earth
  gen _ := 0
  sentient b := b ≠ 1
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 3
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindM, substrateM, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient := fun b hb => by fin_cases b <;> simp_all [kindM]
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

abbrev Division := {x : Fin 3 → Fin 3 → ℝ // (∀ s b, 0 ≤ x s b) ∧ ∀ s, ∑ b, x s b ≤ 3}

noncomputable abbrev contract : Contract world :=
  Assemble.assemble Division Set.univ
    { State := Fin 3, states := Finset.univ, bad := fun s b => s = b, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨s + 1, trivial, by show ¬ (s = s + 1); fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨b + 1, by show ¬ (b + 1 = b); fin_cases b <;> decide⟩⟩
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = {L} by ext x; simp, Finset.sum_singleton]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindM] }
    { welfare := fun l s b => l.1 s b, suffering := fun _ _ _ => 0, share := fun l s b => l.1 s b
      good := fun _ x _ => x, env := fun l s _ n => if n = 0 then 3 else 3 - ∑ b, l.1 s b
      use := fun l s _ n => if n = 0 then ∑ b, l.1 s b else 0, regen := fun _ x => x
      welfare_eq := fun l s b => (sub_zero _).symm, good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l s _ n => by
        split_ifs
        · exact Finset.sum_nonneg fun b _ => l.2.1 s b
        · exact le_rfl
      env_nonneg := fun l s _ n => by
        split_ifs
        · norm_num
        · linarith [l.2.2 s]
      env_step := fun l s _ n => by cases n <;> simp, regen_mono := fun _ _ _ h => h
      share_nonneg := fun l s b => l.2.1 s b
      budget := fun l s p n g hg => by
        by_cases hn : n = 0
        · subst hn
          simp only [ite_true]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun b _ _ => l.2.1 s b
        · rw [Finset.sum_eq_zero fun b hb => absurd (hg b hb).2.symm hn]
          simp [hn] }

theorem model_presentEnv : PresentEnv contract 3 := ⟨fun _ _ => by simp⟩

theorem model_not_sentient : ¬ world.sentient 1 := fun h => h rfl

theorem model_sharesGains : SharesGains contract Finset.univ := by
  intro l _ l' _ hge
  set g : Fin 3 → ℝ := fun s => (total contract univ l' s - total contract univ l s) / 3 with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => div_nonneg (sub_nonneg.2 (hge s)) (by norm_num)
  have htot : ∀ (m : contract.Law) s, total contract univ m s = ∑ b, m.1 s b := fun _ _ => rfl
  let l'' : contract.Law := ⟨fun s b => l.1 s b + g s, fun s b => add_nonneg (l.2.1 s b) (hg0 s), fun s => by
    have h1 := l'.2.2 s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [hg, htot]
    push_cast
    linarith⟩
  refine sharesGain_iff.2 ⟨l'', Set.mem_univ _, fun s b hb => absurd (Finset.mem_univ b) hb, fun s => ?_,
    fun s b _ => ?_⟩
  · show ∑ b, (l.1 s b + g s) = total contract univ l' s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [hg, htot]
    push_cast
    ring
  · show l.1 s b ≤ l.1 s b + g s
    linarith [hg0 s]

theorem model_not_transfers : ¬ Transfers contract Finset.univ :=
  not_transfers_of_presentEnv model_presentEnv (a := (0 : Fin 3)) (c := 1) (mem_univ _) (mem_univ _)
    (by decide) rfl ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp⟩, Set.mem_univ _⟩

theorem model_not_transfers_of_ai : ¬ Transfers contract Finset.univ :=
  not_transfers_of_not_sentient (a := (1 : Fin 3)) (c := 0) (mem_univ _) (mem_univ _) (by decide)
    model_not_sentient ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp⟩, Set.mem_univ _⟩

noncomputable def lWaste : contract.Law :=
  ⟨fun _ => ![1, 1, 1 / 2], fun _ b => by fin_cases b <;> norm_num, fun _ => by
    simp [Fin.sum_univ_three]; norm_num⟩

noncomputable def lAll : contract.Law :=
  ⟨fun _ => ![3, 0, 0], fun _ b => by fin_cases b <;> norm_num, fun _ => by simp [Fin.sum_univ_three]⟩

theorem model_waste_not_justified : ¬ contract.Justified lWaste := by
  have htot : ∀ s, total contract univ lWaste s < total contract univ lAll s := fun s => by
    show ∑ b, lWaste.1 s b < ∑ b, lAll.1 s b
    simp [lWaste, lAll, Fin.sum_univ_three]; norm_num
  exact (model_sharesGains lWaste (Set.mem_univ _) lAll (Set.mem_univ _) fun s => (htot s).le).not_justified
    (fun s b hb => absurd (mem_univ b) hb) ⟨0, htot 0⟩

noncomputable def lEqual : contract.Law :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

theorem model_value (T : ℕ) (φ : ℝ → ℝ) (l : contract.Law) :
    contract.value T φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (l.1 s b) := by
  have hU : world.upto T = Finset.univ := Finset.eq_univ_of_forall fun _ => (World.mem_upto world).2 (Nat.zero_le T)
  simp only [Contract.value, hU]
  simp

theorem model_value_le_equal {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (l : contract.Law) :
    contract.value T φ l ≤ contract.value T φ lEqual := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ 1
  rw [model_value, model_value]
  refine Finset.sum_le_sum fun s _ => ?_
  have h3 := l.2.2 s
  simp only [Fin.sum_univ_three] at h3 ⊢
  have e0 := hk (l.1 s 0)
  have e1 := hk (l.1 s 1)
  have e2 := hk (l.1 s 2)
  have : k * (l.1 s 0 - 1) + k * (l.1 s 1 - 1) + k * (l.1 s 2 - 1) ≤ 0 := by nlinarith
  show φ (l.1 s 0) + φ (l.1 s 1) + φ (l.1 s 2) ≤ φ 1 + φ 1 + φ 1
  linarith

theorem model_justified_iff (l : contract.Law) : contract.Justified l ↔ ∀ s b, l.1 s b = 1 := by
  constructor
  · intro hj
    by_contra hne
    obtain ⟨s0, b0, hb0⟩ : ∃ s b, l.1 s b ≠ 1 := by simpa [not_forall] using hne
    have hlt : ∑ b, min (l.1 s0 b) 1 < 3 := by
      by_contra hge
      replace hge := not_lt.1 hge
      have h3 := l.2.2 s0
      simp only [Fin.sum_univ_three] at hge h3
      have m0 := min_le_left (l.1 s0 0) 1
      have m1 := min_le_left (l.1 s0 1) 1
      have m2 := min_le_left (l.1 s0 2) 1
      have n0 := min_le_right (l.1 s0 0) 1
      have n1 := min_le_right (l.1 s0 1) 1
      have n2 := min_le_right (l.1 s0 2) 1
      have : l.1 s0 b0 = 1 := by fin_cases b0 <;> simp <;> linarith
      exact hb0 this
    refine hj.2 lEqual (Set.mem_univ _) ⟨Filter.Eventually.of_forall fun T φ hφ =>
      model_value_le_equal hφ T l, _, chooser_min 1, Filter.Eventually.of_forall fun T => ?_⟩
    rw [model_value, model_value]
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
    · exact Finset.sum_le_sum fun b _ => by simp [lEqual]
    · simpa [lEqual] using hlt
  · intro h
    have hl : l = lEqual := Subtype.ext (funext fun s => funext fun b => h s b)
    subst hl
    refine ⟨Set.mem_univ _, fun l' _ ⟨_, φ, hφ, hev⟩ => ?_⟩
    obtain ⟨T, hT⟩ := hev.exists
    exact absurd (model_value_le_equal hφ T l') (not_le.2 hT)

end Lex.SharesGainModel
