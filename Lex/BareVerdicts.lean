import Lex.BareReform
import Lex.WeightedSides

namespace Lex.BareVerdicts

open Finset Contract Filter BareAnyTwo BareReform

variable {W : World} {C : Contract W} {l l' : C.Law} {P Q : Finset W.Being}

theorem inflicts_le_prevents (hj : C.Justified l) (hf : l' ∈ C.feasible) (hd : Disjoint P Q)
    (ho : ∀ s x, x ∉ P → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (h : ∀ x ∈ P.disjUnion Q hd, Move C lo hi (C.welfare l') (C.welfare l) x) :
    shortfall C P (C.welfare l') (C.welfare l) ≤ shortfall C Q (C.welfare l) (C.welfare l') := by
  by_contra hc
  refine BareReform.not_justified_of_rates (c := C.welfare l') (σ := 1) (E := shortfall C P (C.welfare l') (C.welfare l))
    (E' := 0) hd ho (mul_one _).symm ?_ hle h (by linarith) hf hj
  simp [shortfall]

open Classical in

noncomputable def pr (C : Contract W) (A : C.State → Prop) : ℝ := ∑ s ∈ C.states, C.prob s * if A s then 1 else 0

theorem pr_nonneg (A : C.State → Prop) : 0 ≤ pr C A :=
  Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (by split_ifs <;> norm_num)

theorem pr_split (A G : C.State → Prop) : pr C A = pr C (fun s => A s ∧ G s) + pr C (fun s => A s ∧ ¬ G s) := by
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : A s <;> by_cases h2 : G s <;> simp [h1, h2]

variable {a : W.Being} {A H : C.State → Prop} {pen harm : ℝ}

open Classical in

theorem shortfall_ge {u v : C.State → W.Being → ℝ} (h : ∀ s, (if A s then pen else 0) ≤ u s a - v s a) :
    C.chance a * pen * pr C A ≤ shortfall C {a} u v := by
  unfold shortfall pr
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_singleton]
  have := mul_le_mul_of_nonneg_left (h s) (C.weight_pos s a).le
  refine le_trans (le_of_eq ?_) this
  split_ifs <;> ring

open Classical in

theorem shortfall_le {u v : C.State → W.Being → ℝ}
    (h : ∀ s, ∑ x ∈ Q, C.chance x * (u s x - v s x) ≤ if H s then harm else 0) : shortfall C Q u v ≤ harm * pr C H := by
  unfold shortfall pr
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have := mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · split_ifs <;> ring

section Floor

open Classical in

theorem conviction_floor (hj : C.Justified l) (hf : l' ∈ C.feasible) (ha : a ∉ Q)
    (ho : ∀ s x, x ≠ a → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (hma : Move C lo hi (C.welfare l') (C.welfare l) a) (hmQ : ∀ x ∈ Q, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hpen : ∀ s, (if A s then pen else 0) ≤ C.welfare l' s a - C.welfare l s a)
    (hharm : ∀ s, ∑ x ∈ Q, C.chance x * (C.welfare l s x - C.welfare l' s x) ≤ if H s then harm else 0) :
    C.chance a * pen * pr C A ≤ harm * pr C H := by
  have hd : Disjoint ({a} : Finset W.Being) Q := Finset.disjoint_singleton_left.2 ha
  have h := inflicts_le_prevents hj hf hd (fun s x h1 h2 => ho s x (fun h => h1 (Finset.mem_singleton.2 h)) h2) hle
    fun x hx => by
      rcases Finset.mem_disjUnion.1 hx with hx | hx
      · rw [Finset.mem_singleton.1 hx]; exact hma
      · exact hmQ x hx
  exact (shortfall_ge hpen).trans (h.trans (shortfall_le hharm))

open Classical in

theorem conviction_floor_post (hj : C.Justified l) (hf : l' ∈ C.feasible) (ha : a ∉ Q)
    (ho : ∀ s x, x ≠ a → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (hma : Move C lo hi (C.welfare l') (C.welfare l) a) (hmQ : ∀ x ∈ Q, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hpen : ∀ s, (if A s then pen else 0) ≤ C.welfare l' s a - C.welfare l s a)
    (hharm : ∀ s, ∑ x ∈ Q, C.chance x * (C.welfare l s x - C.welfare l' s x) ≤ if H s then harm else 0)
    (hh : 0 < harm) (hA : 0 < pr C A) : C.chance a * pen / harm ≤ pr C H / pr C A := by
  rw [div_le_div_iff₀ hh hA]
  linarith [conviction_floor hj hf ha ho hle hma hmQ hpen hharm]

open Classical in

theorem not_justified_below_floor (hf : l' ∈ C.feasible) (ha : a ∉ Q)
    (ho : ∀ s x, x ≠ a → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (hma : Move C lo hi (C.welfare l') (C.welfare l) a) (hmQ : ∀ x ∈ Q, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hpen : ∀ s, (if A s then pen else 0) ≤ C.welfare l' s a - C.welfare l s a)
    (hharm : ∀ s, ∑ x ∈ Q, C.chance x * (C.welfare l s x - C.welfare l' s x) ≤ if H s then harm else 0)
    (hlt : harm * pr C H < C.chance a * pen * pr C A) : ¬ C.Justified l :=
  fun hj => absurd (conviction_floor hj hf ha ho hle hma hmQ hpen hharm) (not_le.2 hlt)

end Floor

open Classical in

theorem acquittal_iff {vic : W.Being} (hne : a ≠ vic) {wA wV : ℝ} (hpen : 0 ≤ pen) (hh : 0 < harm)
    (h1 : ∀ s, C.welfare l s a = wA - if A s then pen else 0) (h2 : ∀ s, C.welfare l' s a = wA)
    (h3 : ∀ s, C.welfare l s vic = wV) (h4 : ∀ s, C.welfare l' s vic = wV - if H s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hH : 0 < pr C H) :
    C.Prefers l' l ↔ wA - pen ≤ wV - harm ∧
      C.chance vic * harm * pr C H ≤ C.chance a * (min wA wV - (wA - pen)) * pr C A := by
  have hs : WeightedSides.LawSides C l' l (fun s => if H s then {vic} else ∅) (fun s => if A s then {a} else ∅)
      (wV - harm) wA wV (wA - pen) := by
    refine ⟨fun s => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx => ?_, fun s x hx hx' => ?_⟩
    · split_ifs <;> simp [hne.symm]
    · split_ifs at hx with q <;> simp at hx
      subst hx; rw [h4 s, ite_eq_left q]
    · split_ifs at hx with q <;> simp at hx
      subst hx; exact h2 s
    · split_ifs at hx with q <;> simp at hx
      subst hx; exact h3 s
    · split_ifs at hx with q <;> simp at hx
      subst hx; rw [h1 s, ite_eq_left q]
    · by_cases e1 : x = a
      · subst e1
        have : ¬ A s := fun q => hx' (by simp [q])
        rw [h2 s, h1 s, ite_eq_right this, sub_zero]
      · by_cases e2 : x = vic
        · subst e2
          have : ¬ H s := fun q => hx (by simp [q])
          rw [h4 s, h3 s, ite_eq_right this, sub_zero]
        · exact ho s x e1 e2
  have hm : ∀ (B : C.State → Prop) (x : W.Being),
      WeightedSides.mass C (fun s => if B s then {x} else ∅) = C.chance x * pr C B := fun B x => by
    unfold WeightedSides.mass pr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases q : B s <;> simp [q, mul_comm]
  rw [WeightedSides.prefers_iff hs (by rw [hm]; exact mul_pos (C.chance_pos vic) hH) (by linarith) (by linarith), hm, hm]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

open Classical in

theorem floor_capped {vic : W.Being} (hne : a ≠ vic) {wA wV : ℝ} (hpen : 0 ≤ pen) (hh : 0 < harm)
    (h1 : ∀ s, C.welfare l s a = wA - if A s then pen else 0) (h2 : ∀ s, C.welfare l' s a = wA)
    (h3 : ∀ s, C.welfare l s vic = wV) (h4 : ∀ s, C.welfare l' s vic = wV - if H s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hH : 0 < pr C H)
    (hj : C.Justified l) (hf : l' ∈ C.feasible) (hend : wA - pen ≤ wV - harm) :
    C.chance a * (min wA wV - (wA - pen)) * pr C A ≤ C.chance vic * harm * pr C H := by
  by_contra hc
  push Not at hc
  refine hj.2 l' hf ⟨(acquittal_iff hne hpen hh h1 h2 h3 h4 ho hH).2 ⟨hend, hc.le⟩, id, chooser_id, ?_⟩
  have ho' : ∀ s x, x ∉ ({a, vic} : Finset W.Being) → C.welfare l' s x = C.welfare l s x := fun s x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact ho s x hx.1 hx.2
  have e : net C {a, vic} (C.welfare l') (C.welfare l) = C.chance a * pen * pr C A - C.chance vic * harm * pr C H := by
    rw [net_eq_sum, Finset.sum_pair hne]
    unfold own pr
    have e1 : ∑ s ∈ C.states, C.prob s * (C.welfare l' s a - C.welfare l s a) =
        pen * ∑ s ∈ C.states, C.prob s * if A s then 1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h1, h2]; split_ifs <;> ring
    have e2 : ∑ s ∈ C.states, C.prob s * (C.welfare l' s vic - C.welfare l s vic) =
        -(harm * ∑ s ∈ C.states, C.prob s * if H s then 1 else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h3, h4]; split_ifs <;> ring
    rw [e1, e2]; ring
  have h5 : C.chance a * (min wA wV - (wA - pen)) * pr C A ≤ C.chance a * pen * pr C A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [min_le_left wA wV]) (C.chance_pos a).le) (pr_nonneg A)
  filter_upwards [value_id_sub (C := C) ho'] with T hT
  rw [e] at hT
  linarith

theorem favors_guilt {A G : C.State → Prop} {t : ℝ} (hA : 0 < pr C A) (hprior : pr C G < t * pr C fun _ => True)
    (hpost : t * pr C A ≤ pr C fun s => A s ∧ G s) :
    (pr C fun s => A s ∧ ¬ G s) * pr C G < (pr C fun s => A s ∧ G s) * pr C fun s => ¬ G s := by
  have e1 := pr_split (C := C) A G
  have e2 := pr_split (C := C) (fun _ => True) G
  simp only [true_and] at e2
  have hU := pr_nonneg (C := C) fun _ => True
  have h1 := mul_lt_mul_of_pos_left hprior hA
  have h2 := mul_le_mul_of_nonneg_right hpost hU
  have h3 : pr C A * pr C G < (pr C fun s => A s ∧ G s) * pr C fun _ => True := by linarith
  rw [e2] at h3
  rw [e1] at h3
  linarith

open Classical in

theorem evidence_needed {G : C.State → Prop} (hj : C.Justified l) (hf : l' ∈ C.feasible) (ha : a ∉ Q)
    (ho : ∀ s x, x ≠ a → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (hma : Move C lo hi (C.welfare l') (C.welfare l) a) (hmQ : ∀ x ∈ Q, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hpen : ∀ s, (if A s then pen else 0) ≤ C.welfare l' s a - C.welfare l s a)
    (hharm : ∀ s, ∑ x ∈ Q, C.chance x * (C.welfare l s x - C.welfare l' s x) ≤ if A s ∧ G s then harm else 0)
    (hh : 0 < harm) (hA : 0 < pr C A) (hprior : harm * pr C G < C.chance a * pen * pr C fun _ => True) :
    (pr C fun s => A s ∧ ¬ G s) * pr C G < (pr C fun s => A s ∧ G s) * pr C fun s => ¬ G s := by
  have h := conviction_floor (H := fun s => A s ∧ G s) hj hf ha ho hle hma hmQ hpen
    fun s => (hharm s).trans (le_of_eq (by congr))
  refine favors_guilt (t := C.chance a * pen / harm) hA ?_ ?_
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hh]; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hh]; linarith

open Classical in

theorem no_conviction_on_prior {G : C.State → Prop} (hf : l' ∈ C.feasible) (ha : a ∉ Q)
    (ho : ∀ s x, x ≠ a → x ∉ Q → C.welfare l s x ≤ C.welfare l' s x) {lo hi : ℝ} (hle : lo ≤ hi)
    (hma : Move C lo hi (C.welfare l') (C.welfare l) a) (hmQ : ∀ x ∈ Q, Move C lo hi (C.welfare l') (C.welfare l) x)
    (hpen : ∀ s, (if A s then pen else 0) ≤ C.welfare l' s a - C.welfare l s a)
    (hharm : ∀ s, ∑ x ∈ Q, C.chance x * (C.welfare l s x - C.welfare l' s x) ≤ if A s ∧ G s then harm else 0)
    (hh : 0 < harm) (hA : 0 < pr C A) (hprior : harm * pr C G < C.chance a * pen * pr C fun _ => True)
    (hsame : (pr C fun s => A s ∧ G s) * pr C (fun s => ¬ G s) ≤ (pr C fun s => A s ∧ ¬ G s) * pr C G) :
    ¬ C.Justified l :=
  fun hj => absurd (evidence_needed hj hf ha ho hle hma hmQ hpen hharm hh hA hprior) (not_lt.2 hsame)

theorem pr_univ : pr C (fun _ => True) = ∑ s ∈ C.states, C.prob s := by simp [pr]

theorem pr_bad (b : W.Being) : pr C (fun s => C.bad s b) = C.pBad b := by
  classical
  unfold pr Contract.pBad
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

theorem prior_below (hG : BadMinority C) (hact : W.actor a) (hpen : 0 < pen) (hw : harm ≤ 2 * (C.chance a * pen)) :
    harm * pr C (fun s => C.bad s a) < C.chance a * pen * pr C fun _ => True := by
  have h1 := hG.lt_half a hact
  have h2 : 0 < C.chance a * pen := mul_pos (C.chance_pos a) hpen
  have h3 := pr_nonneg (C := C) fun s => C.bad s a
  rw [pr_univ]
  rw [pr_bad] at h3 ⊢
  nlinarith

theorem prior_same (hE : C.EqualBadChance) {b : W.Being} (ha : W.actor a) (hb : W.actor b) :
    pr C (fun s => C.bad s a) = pr C (fun s => C.bad s b) := by
  rw [pr_bad, pr_bad]; exact hE a b ha hb

open Classical in

theorem burden_superior {cl df : W.Being} (hne : df ≠ cl) {V : C.State → Prop} {kA kD : ℝ}
    (ho : ∀ s x, x ≠ df → x ≠ cl → C.welfare l s x ≤ C.welfare l' s x)
    (h1 : ∀ s, C.welfare l' s cl = C.welfare l s cl - if V s then kA else 0)
    (h2 : ∀ s, C.welfare l' s df = C.welfare l s df + if V s then 0 else kD) {lo hi : ℝ} (hle : lo ≤ hi)
    (hmd : Move C lo hi (C.welfare l') (C.welfare l) df) (hmc : Move C lo hi (C.welfare l') (C.welfare l) cl)
    (hlt : C.chance cl * kA * pr C V < C.chance df * kD * pr C fun s => ¬ V s) : C.Superior l' l := by
  have hd : Disjoint ({df} : Finset W.Being) {cl} := by simpa using hne
  refine BareReform.superior_of_rates (c := C.welfare l') (σ := 1) (E := shortfall C {df} (C.welfare l') (C.welfare l))
    (E' := 0) hd (fun s x g1 g2 => ho s x (by simpa using g1) (by simpa using g2)) (mul_one _).symm (by simp [shortfall])
    hle (fun x hx => ?_) ?_
  · rcases Finset.mem_disjUnion.1 hx with hx | hx
    · rw [Finset.mem_singleton.1 hx]; exact hmd
    · rw [Finset.mem_singleton.1 hx]; exact hmc
  · have e1 := shortfall_ge (C := C) (a := df) (A := fun s => ¬ V s) (pen := kD) (u := C.welfare l') (v := C.welfare l)
      fun s => by rw [h2 s]; split_ifs <;> simp_all
    have e2 := shortfall_le (C := C) (Q := {cl}) (H := V) (harm := C.chance cl * kA) (u := C.welfare l)
      (v := C.welfare l') fun s => by rw [Finset.sum_singleton, h1 s]; split_ifs <;> simp
    linarith

open Classical in

theorem burden_on_accusation (hG : BadMinority C) {cl df : W.Being} (hne : df ≠ cl) (hact : W.actor df) {kA kD : ℝ}
    (hkD : 0 < kD) (hk : C.chance cl * kA ≤ C.chance df * kD)
    (ho : ∀ s x, x ≠ df → x ≠ cl → C.welfare l s x ≤ C.welfare l' s x)
    (h1 : ∀ s, C.welfare l' s cl = C.welfare l s cl - if C.bad s df then kA else 0)
    (h2 : ∀ s, C.welfare l' s df = C.welfare l s df + if C.bad s df then 0 else kD) {lo hi : ℝ} (hle : lo ≤ hi)
    (hmd : Move C lo hi (C.welfare l') (C.welfare l) df) (hmc : Move C lo hi (C.welfare l') (C.welfare l) cl) :
    C.Superior l' l := by
  refine burden_superior hne ho h1 h2 hle hmd hmc ?_
  have e := pr_split (C := C) (fun _ => True) fun s => C.bad s df
  simp only [true_and] at e
  have g := hG.lt_half df hact
  rw [← pr_univ, ← pr_bad, e] at g
  have g0 := pr_nonneg (C := C) fun s => C.bad s df
  have g1 : 0 < C.chance df * kD := mul_pos (C.chance_pos df) hkD
  nlinarith [mul_le_mul_of_nonneg_right hk g0]

theorem own_rule_justified {E : Type*} [DecidableEq E] {ev : C.State → E} {law : Finset E → C.Law}
    (hm : ∀ k ∈ C.feasible, ∃ r, k = law r) {x y : C.State → W.Being → ℝ} {S : Finset W.Being}
    (hw : ∀ r s b, C.welfare (law r) s b = if ev s ∈ r then x s b else y s b) (ho : ∀ s b, b ∉ S → x s b = y s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) {gain : E → ℝ}
    (hg : ∀ e, gain e = ∑ s ∈ C.states, if ev s = e then ∑ b ∈ S, C.prob s * C.chance b * (φ (x s b) - φ (y s b)) else 0)
    (ht : ∀ e, gain e ≠ 0) {r : Finset E} (hr : ∀ e, e ∈ r ↔ 0 < gain e) (hf : law r ∈ C.feasible) :
    C.Justified (law r) := by
  refine ⟨hf, fun k hk hs => ?_⟩
  obtain ⟨q, rfl⟩ := hm k hk
  rcases eq_or_ne q r with rfl | hqr
  · exact superior_irrefl _ hs
  have hval : ∀ q, ∀ᶠ T in atTop, valueP C T φ (C.welfare (law q)) - valueP C T φ y = ∑ e ∈ q, gain e := fun q => by
    have ho' : ∀ s b, b ∉ S → C.welfare (law q) s b = y s b := fun s b hb => by
      rw [hw]; split_ifs
      · exact ho s b hb
      · rfl
    filter_upwards [valueP_sub (C := C) ho' φ] with T hT
    rw [hT]
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := q)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq q (ev s) fun _ => ∑ b ∈ S, C.prob s * C.chance b * (φ (x s b) - φ (y s b))]
    split_ifs with h
    · exact Finset.sum_congr rfl fun b _ => by rw [hw, ite_eq_left h]; ring
    · exact Finset.sum_eq_zero fun b _ => by rw [hw, ite_eq_right h]; ring
  have hlt : ∑ e ∈ q, gain e < ∑ e ∈ r, gain e := by
    have h1 : ∑ e ∈ q, gain e ≤ ∑ e ∈ q ∩ r, gain e := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : q ∩ r ⊆ q)]
      have : ∑ e ∈ q \ (q ∩ r), gain e ≤ 0 := Finset.sum_nonpos fun e he => by
        have : e ∉ r := fun h => by simp_all
        exact not_lt.1 fun h => this ((hr e).2 h)
      linarith
    have h2 : ∑ e ∈ q ∩ r, gain e ≤ ∑ e ∈ r, gain e :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun e he _ => ((hr e).1 he).le
    by_cases hsub : r ⊆ q
    · obtain ⟨e, heq, her⟩ : ∃ e ∈ q, e ∉ r := by
        by_contra hc
        push Not at hc
        exact hqr (Finset.Subset.antisymm hc hsub)
      rw [Finset.inter_eq_right.2 hsub] at h1
      refine lt_of_le_of_ne h1 fun hc => ?_
      have h3 := Finset.sum_sdiff hsub (f := gain)
      have h4 : ∑ e ∈ q \ r, gain e < 0 := Finset.sum_neg (fun e he => by
        have := (Finset.mem_sdiff.1 he).2
        exact lt_of_le_of_ne (not_lt.1 fun h => this ((hr e).2 h)) (ht e)) ⟨e, Finset.mem_sdiff.2 ⟨heq, her⟩⟩
      linarith
    · obtain ⟨e, her, heq⟩ := Finset.not_subset.1 hsub
      have h3 := Finset.sum_sdiff (Finset.inter_subset_right : q ∩ r ⊆ r) (f := gain)
      have h4 : 0 < ∑ e ∈ r \ (q ∩ r), gain e := Finset.sum_pos (fun e he => (hr e).1 (Finset.mem_sdiff.1 he).1)
        ⟨e, Finset.mem_sdiff.2 ⟨her, fun h => heq (Finset.mem_inter.1 h).1⟩⟩
      linarith
  obtain ⟨T, h1, h2, h3⟩ := ((hs.1).and ((hval q).and (hval r))).exists
  have h4 : valueP C T φ (C.welfare (law r)) ≤ valueP C T φ (C.welfare (law q)) := h1 φ hφ
  linarith

theorem excess_not_justified (hf : l' ∈ C.feasible) (h : ∀ s x, C.welfare l s x ≤ C.welfare l' s x)
    (h' : ∃ s x, C.welfare l s x < C.welfare l' s x) : ¬ C.Justified l :=
  not_justified_of_superior hf (superior_of_paretoBetter ⟨h, h'⟩)

end Lex.BareVerdicts
