import Lex.BareRemedy
import Lex.BareOneNumber
import Lex.BareTransfers
import Lex.PublicDebt
import Lex.Space
import Lex.IntlGaps
import Lex.NydMxiMarkets

namespace Lex.BareTreatyCases

open Finset Contract Filter BareAnyTwo BareEnds BareRemedy

variable {W : World} {C : Contract W} {G P F : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' : C.Law}

theorem sum_const_mass (S : Finset W.Being) (a : ℝ) :
    ∑ b ∈ S, C.chance b * ∑ s ∈ C.states, C.prob s * a = Contract.mass C * ((∑ b ∈ S, C.chance b) * a) := by
  simp only [← Finset.sum_mul]
  unfold Contract.mass
  ring

theorem debt_superior_iff [DecidableEq W.Being] [Nonempty C.State] {l0 lD : C.Law} {g c : ℝ} (h : Contract.Shift C P F l0 lD g c)
    (hc : 0 < c) (hF : F.Nonempty) (h1 : ∀ s s', ∀ b ∈ P, ∀ b' ∈ F, C.welfare l0 s' b' - c < C.welfare l0 s b)
    (h2 : ∀ s s', ∀ b ∈ P, ∀ b' ∈ F, C.welfare l0 s' b' ≤ C.welfare l0 s b + g) :
    C.Superior l0 lD ↔ PublicDebt.Repays C P F g c := by
  have hm : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩
  have key := gain_loss_superior_iff (C := C) (u := C.welfare l0) (v := C.welfare lD) (P := F) (O := P) (g := fun _ _ => c)
    (x := fun _ _ => g) h.disjoint.symm (fun _ _ _ => hc.le) (fun _ _ _ => h.g_nonneg)
    (fun s b hb => by rw [h.later s b hb]; ring) (fun s b hb => by rw [h.present s b hb]; ring)
    (fun s b hb hb' => (h.rest s b hb' hb).symm)
    (fun s s' b hb b' hb' _ _ => by
      rw [h.later s b hb, h.present s' b' hb']
      constructor
      · linarith [h1 s' s b' hb' b hb]
      · linarith [h2 s' s b' hb' b hb])
    (by
      obtain ⟨b, hb⟩ := hF
      refine ⟨Classical.arbitrary _, b, hb, hc, fun s' b' hb' _ => ?_⟩
      rw [h.later _ b hb, h.present s' b' hb']
      linarith [h1 s' (Classical.arbitrary _) b' hb' b hb])
  refine key.trans ?_
  rw [sum_const_mass, sum_const_mass]
  exact mul_le_mul_iff_right₀ hm

theorem debt_levels {l0 : C.Law} {g c m : ℝ} (hg : 0 ≤ g) (hc : 0 < c) (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m) :
    (∀ s s', ∀ b ∈ P, ∀ b' ∈ F, C.welfare l0 s' b' - c < C.welfare l0 s b) ∧
      ∀ s s', ∀ b ∈ P, ∀ b' ∈ F, C.welfare l0 s' b' ≤ C.welfare l0 s b + g :=
  ⟨fun s s' b hb b' hb' => by linarith [hP s b hb, hF s' b' hb'], fun s s' b hb b' hb' => by linarith [hP s b hb, hF s' b' hb']⟩

theorem contamination_superior_iff [DecidableEq W.Being] {O : Finset W.Being} {lc lp : C.Law} {g x : C.State → W.Being → ℝ}
    (hd : Disjoint G O) (hg : ∀ s, ∀ b ∈ G, 0 ≤ g s b) (hx : ∀ s, ∀ b ∈ O, 0 ≤ x s b)
    (gain : ∀ s, ∀ b ∈ G, C.welfare lc s b = C.welfare lp s b + g s b) (harm : ∀ s, ∀ b ∈ O, C.welfare lc s b = C.welfare lp s b - x s b)
    (rest : ∀ s b, b ∉ G → b ∉ O → C.welfare lc s b = C.welfare lp s b)
    (after : ∀ s s', ∀ b ∈ G, ∀ b' ∈ O, 0 < x s' b' → C.welfare lp s' b' - x s' b' ≤ C.welfare lp s b)
    (before : ∀ s s', ∀ b ∈ G, ∀ b' ∈ O, 0 < x s' b' → C.welfare lp s' b' ≤ C.welfare lp s b + g s b)
    (struck : ∃ s, ∃ b ∈ O, 0 < x s b ∧ ∀ s', ∀ b' ∈ G, C.welfare lp s b - x s b < C.welfare lp s' b') :
    C.Superior lp lc ↔ ∑ b ∈ G, C.chance b * ∑ s ∈ C.states, C.prob s * g s b ≤
      ∑ b ∈ O, C.chance b * ∑ s ∈ C.states, C.prob s * x s b := by
  refine gain_loss_superior_iff (C := C) (u := C.welfare lp) (v := C.welfare lc) (P := O) (O := G) (g := x) (x := g) hd.symm hx hg
    (fun s b hb => by rw [harm s b hb]; ring) (fun s b hb => by rw [gain s b hb]; ring) (fun s b h1 h2 => (rest s b h2 h1).symm)
    (fun s s' b hb b' hb' h1 _ => ?_) ?_
  · rw [harm s b hb, gain s' b' hb']
    constructor
    · linarith [after s' s b' hb' b hb h1]
    · linarith [before s' s b' hb' b hb h1]
  · obtain ⟨s, b, hb, h0, hlow⟩ := struck
    refine ⟨s, b, hb, h0, fun s' b' hb' _ => ?_⟩
    rw [harm s b hb, gain s' b' hb']
    linarith [hlow s' b' hb']

theorem loss_from_below_objects {S : Finset W.Being} {m : ℝ} (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (high : ∀ s b, C.welfare l s b < C.welfare l' s b → m ≤ C.welfare l s b)
    (low : ∃ s b, C.welfare l' s b < C.welfare l s b ∧ C.welfare l' s b < m) : ¬ C.Superior l' l := by
  intro hS
  have hle : ∀ s b, min (C.welfare l' s b) m ≤ min (C.welfare l s b) m := fun s b => by
    rcases lt_or_ge (C.welfare l s b) (C.welfare l' s b) with h | h
    · rw [min_eq_right (high s b h)]; exact min_le_right _ _
    · exact min_le_min_right _ h
  obtain ⟨s, b, h1, h2⟩ := low
  have hbS : b ∈ S := by by_contra hn; rw [ho s b hn] at h1; exact lt_irrefl _ h1
  have hW := (FiniteLots.prefersP_iff (BareAnyTwo.onLots S ho)).1 hS.1 (fun z => min z m) (chooser_min m)
  refine absurd hW (not_le.2 (Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i.1 i.2) (C.weight_pos i.1 i.2).le)
    ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hbS⟩, mul_lt_mul_of_pos_left ?_ (C.weight_pos s b)⟩))
  show min (C.welfare l' s b) m < min (C.welfare l s b) m
  rw [min_eq_left h2.le]
  exact lt_min h1 h2

theorem void_treaty_superior [DecidableEq W.Being] {o y : W.Being} (ho : W.actor o) (hne : y ≠ o) {lE lV : C.Law} {g x : C.State → ℝ}
    (hg : ∀ s, 0 ≤ g s) (hx : ∀ s, 0 ≤ x s) (hbad : ∀ s, C.bad s o → 0 < x s)
    (gain : ∀ s, C.welfare lE s o = C.welfare lV s o + g s) (loss : ∀ s, C.welfare lE s y = C.welfare lV s y - x s)
    (rest : ∀ s b, b ≠ o → b ≠ y → C.welfare lE s b = C.welfare lV s b) (level : ∀ s s', C.welfare lV s y ≤ C.welfare lV s' o)
    (net : C.chance o * ∑ s ∈ C.states, C.prob s * g s ≤ C.chance y * ∑ s ∈ C.states, C.prob s * x s) :
    C.Superior lV lE ∧ (lV ∈ C.feasible → ¬ C.Justified lE) := by
  have hS : C.Superior lV lE := by
    obtain ⟨s₀, hs₀⟩ := exists_bad (C := C) ho
    refine (contamination_superior_iff (G := {o}) (O := {y}) (lc := lE) (lp := lV) (g := fun s _ => g s) (x := fun s _ => x s)
      (Finset.disjoint_singleton.2 hne.symm) (fun s _ _ => hg s) (fun s _ _ => hx s) (fun s b hb => ?_) (fun s b hb => ?_)
      (fun s b h1 h2 => rest s b (fun h => h1 (Finset.mem_singleton.2 h)) fun h => h2 (Finset.mem_singleton.2 h))
      (fun s s' b hb b' hb' h0 => ?_) (fun s s' b hb b' hb' _ => ?_)
      ⟨s₀, y, Finset.mem_singleton_self y, hbad s₀ hs₀, fun s' b' hb' => ?_⟩).2 (by simpa using net)
    · rw [Finset.mem_singleton.1 hb]; exact gain s
    · rw [Finset.mem_singleton.1 hb]; exact loss s
    · rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hb']; linarith [level s' s]
    · rw [Finset.mem_singleton.1 hb, Finset.mem_singleton.1 hb']; linarith [level s' s, hg s]
    · rw [Finset.mem_singleton.1 hb']; linarith [level s₀ s', hbad s₀ hs₀]
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem compensation_superior [DecidableEq W.Being] [DecidableEq C.State] {y : W.Being} {L : C.State → ℝ} {q : C.State → W.Being → ℝ}
    (hy : y ∉ P) (hL : ∀ s, 0 ≤ L s) (hq : ∀ s, ∀ b ∈ P, 0 ≤ q s b) (victim : ∀ s, C.welfare l' s y = C.welfare l s y + L s)
    (payer : ∀ s, ∀ b ∈ P, C.welfare l' s b = C.welfare l s b - q s b) (rest : ∀ s b, b ≠ y → b ∉ P → C.welfare l s b ≤ C.welfare l' s b)
    (after : ∀ s, ∀ b ∈ P, 0 < q s b → C.welfare l s y ≤ C.welfare l s b - q s b)
    (before : ∀ s, ∀ b ∈ P, 0 < q s b → C.welfare l s y + L s ≤ C.welfare l s b)
    (paid : ∀ s, ∑ b ∈ P, C.chance b * q s b ≤ C.chance y * L s) :
    C.Prefers l' l ∧ ((∃ s, 0 < L s ∧ ∀ b ∈ P, 0 < q s b → C.welfare l s y < C.welfare l s b - q s b) → C.Superior l' l) := by
  have hne : ∀ b ∈ P, b ≠ y := fun b hb h => hy (h ▸ hb)
  have gains : ∀ s, ∀ b ∈ insert y P, C.welfare l s b < C.welfare l' s b → b = y := fun s b hb h => by
    rcases Finset.mem_insert.1 hb with h' | h'
    · exact h'
    · rw [payer s b h'] at h; linarith [hq s b h']
  have loses : ∀ s, ∀ b ∈ insert y P, C.welfare l' s b < C.welfare l s b → b ∈ P ∧ 0 < q s b := fun s b hb h => by
    rcases Finset.mem_insert.1 hb with h' | h'
    · rw [h', victim s] at h; linarith [hL s]
    · rw [payer s b h'] at h; exact ⟨h', by linarith⟩
  have main := state_borne_superiorP (C := C) (S := insert y P) (u := C.welfare l') (v := C.welfare l)
    (fun s b hb => rest s b (fun h => hb (h ▸ Finset.mem_insert_self y P)) fun h => hb (Finset.mem_insert_of_mem h))
    (fun s b hb b' hb' h1 h2 => by
      have e := gains s b hb h1
      obtain ⟨m1, m2⟩ := loses s b' hb' h2
      rw [e, victim s, payer s b' m1]
      exact ⟨after s b' m1 m2, before s b' m1 m2⟩)
    (fun s => by
      have e : ∑ b ∈ P, C.chance b * C.welfare l' s b = ∑ b ∈ P, C.chance b * C.welfare l s b - ∑ b ∈ P, C.chance b * q s b := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b hb => by rw [payer s b hb, mul_sub]
      rw [Finset.sum_insert hy, Finset.sum_insert hy, victim s, e, mul_add]
      linarith [paid s])
  refine ⟨main.1, fun ⟨s, h0, hlow⟩ => main.2 ⟨s, Or.inr ⟨y, Finset.mem_insert_self y P, by rw [victim s]; linarith, fun b' hb' h => ?_⟩⟩⟩
  obtain ⟨m1, m2⟩ := loses s b' hb' h
  rw [payer s b' m1]; exact hlow b' m1 m2

theorem misattributed_superior [DecidableEq W.Being] {lN lC : C.Law} {y : W.Being} {L : C.State → ℝ} (h : IntlGaps.Misattributed C lN lC y P L) {w0 : ℝ}
    (hch : ∀ b ∈ insert y P, C.chance b = w0) {s₀ : C.State} (hL : 0 < L s₀) (h2 : 2 ≤ P.card) : C.Superior lC lN := by
  classical
  have hc : (0 : ℝ) < P.card := by exact_mod_cast h.payers
  have hc2 : (2 : ℝ) ≤ P.card := by exact_mod_cast h2
  have hshare : ∀ s, L s / P.card ≤ L s := fun s => div_le_self (h.loss_nonneg s) (by linarith)
  refine (compensation_superior (l := lN) (l' := lC) (P := P) (q := fun s _ => L s / P.card) h.v_not h.loss_nonneg
    (fun s _ _ => div_nonneg (h.loss_nonneg s) hc.le) h.victim h.payer (fun s b h1 h2 => (h.others s b h1 h2).ge)
    (fun s b hb _ => by linarith [h.no_overshoot s b hb, hshare s]) (fun s b hb _ => h.no_overshoot s b hb) (fun s => ?_)).2
    ⟨s₀, hL, fun b hb _ => ?_⟩
  · rw [Finset.sum_congr rfl fun b hb => by rw [hch b (Finset.mem_insert_of_mem hb)], Finset.sum_const, nsmul_eq_mul,
      hch y (Finset.mem_insert_self y P)]
    refine le_of_eq ?_
    field_simp
  · have : L s₀ / P.card < L s₀ := by rw [div_lt_iff₀ hc]; nlinarith
    linarith [h.no_overshoot s₀ b hb]

theorem spill_improves {f h : ℝ → ℝ} {a r : ℝ} (hbest : ∀ x, f x ≤ f a) (hf : DifferentiableAt ℝ f a) (hh : HasDerivAt h r a)
    (hr : 0 < r) : ∃ x, f a + h a < f x + h x := by
  by_contra hn
  push Not at hn
  have h1 : IsLocalMax f a := Filter.Eventually.of_forall hbest
  have h2 : IsLocalMax (fun x => f x + h x) a := Filter.Eventually.of_forall hn
  have e1 : deriv f a = 0 := h1.deriv_eq_zero
  have e2 := h2.hasDerivAt_eq_zero (hf.hasDerivAt.add hh)
  rw [e1, zero_add] at e2
  exact absurd e2 hr.ne'

theorem unenforced_same {ι : Type*} {pay : ι → (ι → ℝ) → ℝ → ℝ} {aN aU : ι → ℝ} (one : ∀ i o x, x ≠ aN i → pay i o x < pay i o (aN i))
    (best : ∀ i x, pay i aU x ≤ pay i aU (aU i)) {w : (ι → ℝ) → C.State → W.Being → ℝ} (hN : ∀ s b, C.welfare l s b = w aN s b)
    (hU : ∀ s b, C.welfare l' s b = w aU s b) : aU = aN ∧ ∀ s b, C.welfare l' s b = C.welfare l s b := by
  have e : aU = aN := funext fun i => by
    by_contra hne
    exact absurd (best i (aN i)) (not_le.2 (one i aU (aU i) hne))
  exact ⟨e, fun s b => by rw [hU, hN, e]⟩

def joint : Bool → Bool → ℤ := fun mine other => if mine then (if other then 2 else -1) else 0

theorem coordination : (∀ x, joint x false ≤ joint false false) ∧ (∀ x, joint x true ≤ joint true true) ∧
    joint false false < joint true true := by decide

theorem settlement_superior_iff {lW lP : C.Law} {T : C.State → ℝ} (total : ∀ s, ∑ b ∈ G, C.welfare lP s b = T s)
    (share : ∀ s, ∀ b ∈ G, C.welfare lW s b ≤ C.welfare lP s b) (out : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lW s b) :
    C.Superior lP lW ↔ ∃ s, ∑ b ∈ G, C.welfare lW s b < T s := by
  rw [BareOneNumber.handed_out_superior_iff share out]
  exact exists_congr fun s => by rw [total s]

theorem captured_three {e : W.Being} (he : W.actor e) {lN lT : C.Law} {n a x : W.Being → ℝ} (sure : ∀ s b, C.welfare lN s b = n b)
    (good : ∀ s b, ¬ C.bad s e → C.welfare lT s b = n b + a b) (bad : ∀ s b, C.bad s e → C.welfare lT s b = n b + x b) :
    ((∀ b, 0 ≤ a b ∧ 0 ≤ x b) → (∃ b, 0 < a b ∨ 0 < x b) → C.Superior lT lN) ∧
      ((∀ b, pBad C e * x b + (Contract.mass C - pBad C e) * a b ≤ 0) →
        (∃ b, pBad C e * x b + (Contract.mass C - pBad C e) * a b < 0) → C.Superior lN lT) ∧
      ∀ S : Finset W.Being, (∀ b, b ∉ S → a b = 0 ∧ x b = 0) →
        0 < ∑ b ∈ S, C.chance b * (pBad C e * x b + (Contract.mass C - pBad C e) * a b) → ¬ C.Superior lN lT := by
  classical
  have hw : ∀ s b, C.welfare lT s b = n b - if C.bad s e then - x b else - a b := fun s b => by
    split_ifs with h
    · rw [bad s b h]; ring
    · rw [good s b h]; ring
  have hmean : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.mass C * n b + (pBad C e * x b + (Contract.mass C - pBad C e) * a b) := fun b => by
    simp only [hw, mul_sub, Finset.sum_sub_distrib]
    rw [sum_event, ← Finset.sum_mul]
    change Contract.mass C * n b - (pBad C e * - x b + (Contract.mass C - pBad C e) * - a b) = _
    ring
  refine ⟨fun h hs => ?_, fun h hs => ?_, fun S hS hpos hsup => ?_⟩
  · refine (BareHarm.better_superior_iff fun s b => ?_).2 ?_
    · rw [sure, hw]; split_ifs <;> linarith [(h b).1, (h b).2]
    · obtain ⟨b, hb | hb⟩ := hs
      · obtain ⟨s, h1⟩ := exists_good (C := C) he
        exact ⟨s, b, by rw [sure, good s b h1]; linarith⟩
      · obtain ⟨s, h1⟩ := exists_bad (C := C) he
        exact ⟨s, b, by rw [sure, bad s b h1]; linarith⟩
  · refine BareHarm.sure_superior (d := n) (fun s b => (sure s b).ge) (fun b => ?_) ?_
    · rw [hmean]; exact add_le_of_nonpos_right (h b)
    · obtain ⟨b, hb⟩ := hs
      exact ⟨b, by rw [hmean]; exact add_lt_of_neg_right _ hb⟩
  · have ho : ∀ s b, b ∉ S → C.welfare lN s b = C.welfare lT s b := fun s b hb => by
      obtain ⟨h1, h2⟩ := hS b hb
      rw [sure, hw, h1, h2]; split_ifs <;> ring
    have hn := net_nonneg_of_prefersP ho hsup.1
    rw [net_eq_sum] at hn
    have e2 : ∑ b ∈ S, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare lN s b - C.welfare lT s b) =
        - ∑ b ∈ S, C.chance b * (pBad C e * x b + (Contract.mass C - pBad C e) * a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hmean, Finset.sum_congr rfl fun s _ => by rw [sure s b], ← Finset.sum_mul]
      unfold Contract.mass
      ring
    rw [e2] at hn
    linarith

theorem uneven_costs_more {ι : Type*} {Y : Finset ι} {w g : ι → ℝ} {c : ℝ → ℝ} (hc : StrictConvexOn ℝ Set.univ c) (hw : ∀ t ∈ Y, 0 < w t)
    (h1 : ∑ t ∈ Y, w t = 1) {j k : ι} (hj : j ∈ Y) (hk : k ∈ Y) (hne : g j ≠ g k) :
    c (∑ t ∈ Y, w t * g t) < ∑ t ∈ Y, w t * c (g t) := by
  have := hc.map_sum_lt hw h1 (fun t _ => Set.mem_univ (g t)) ⟨j, hj, k, hk, hne⟩
  simpa only [smul_eq_mul] using this

theorem lower_total_not_justified [Nonempty C.State] {lam M d : ℝ} (h : BareTransfers.Payback C G lam l l') (hlam : 1 ≤ lam)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hM : ∀ s, lossOf C G l l' s ≤ M)
    (htot : ∀ s, total C G l s + d ≤ total C G l' s) (hcov : (lam - 1) * M < d) : ¬ C.Justified l := by
  have key : ∀ s, lam * lossOf C G l l' s < gainOf C G l l' s := fun s => by
    have e := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
    have := mul_le_mul_of_nonneg_left (hM s) (sub_nonneg.2 hlam)
    nlinarith [htot s]
  exact BareTransfers.not_justified_of_payback h (by linarith) hout (fun s => (key s).le) ⟨Classical.arbitrary _, key _⟩

theorem total_le_of_acts {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {w : C.State → ι → ℝ} {go : C.State → ι → Prop}
    (h : Contract.Alloc C G l I base w go) (s : C.State) : total C G l s ≤ base s + ∑ i ∈ I, max (w s i) 0 := by
  classical
  rw [h.total_eq s]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  unfold Contract.gated
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem justified_total_eq_of_acts {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {w : C.State → ι → ℝ} {go ok : C.State → ι → Prop} {lE : C.Law}
    (hS : Contract.Sorting w ok) (hE : Contract.Alloc C G lE I base w ok) (hl : Contract.Alloc C G l I base w go)
    (hP : BareTransfers.Payback C G 1 l lE) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b) (hj : C.Justified l) (s : C.State) :
    total C G l s = total C G lE s := by
  classical
  have eE : ∀ s, total C G lE s = base s + ∑ i ∈ I, max (w s i) 0 := fun s => by
    rw [hE.total_eq s]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    unfold Contract.gated
    split_ifs with h
    · rw [max_eq_left (hS.pass s i h)]
    · rw [max_eq_right (hS.fail s i h)]
  have hle : ∀ s, total C G l s ≤ total C G lE s := fun s => by rw [eE s]; exact total_le_of_acts hl s
  by_contra hne
  have hg : ∀ s, 1 * lossOf C G l lE s ≤ gainOf C G l lE s := fun s => by
    have := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := lE) s
    linarith [hle s]
  refine BareTransfers.not_justified_of_payback hP zero_le_one hout hg ⟨s, ?_⟩ hj
  have := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := lE) s
  linarith [lt_of_le_of_ne (hle s) hne]

theorem recoupment_mono {M A δ : ℝ} (hδ : 0 ≤ δ) (hM : A ≤ M) (n : ℕ) :
    NydMxiMarkets.later δ (M - A) n ≤ NydMxiMarkets.later δ (M - A) (n + 1) :=
  NydMxiMarkets.later_mono (F := A) (n := n) ⟨le_rfl, hM, hδ⟩ n

section Numbers

open SmallTable

noncomputable def struckTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if s = 0 then (if l then 8 else 2) else 30) else if b = 4 then 1
  else if b = 3 then 15 - (if l then (if s = 0 then 2 else 0) else 0) else 10 - (if l then (if s = 0 then 2 else 0) else 0)

example : (mk struckTab).Superior true false := by
  classical
  have hP : ∀ b : Fin 5, b ∈ ({1, 2, 3} : Finset (Fin 5)) → b ≠ 0 ∧ b ≠ 4 := by decide
  have hr : ∀ b : Fin 5, b ≠ 0 → b ∉ ({1, 2, 3} : Finset (Fin 5)) → b = 4 := by decide
  refine (compensation_superior (C := mk struckTab) (l := false) (l' := true) (P := ({1, 2, 3} : Finset (Fin 5))) (y := (0 : Fin 5))
    (L := fun s => if s = (0 : Fin 3) then 6 else 0) (q := fun s _ => if s = (0 : Fin 3) then 2 else 0) (by decide) (fun s => ?_)
    (fun s b _ => ?_) (fun s => ?_) (fun s b hb => ?_) (fun s b h1 h2 => ?_) (fun s b hb h => ?_) (fun s b hb h => ?_) (fun s => ?_)).2
    ⟨(0 : Fin 3), ?_, fun b hb _ => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num
  · show struckTab true s 0 = struckTab false s 0 + _
    by_cases h : s = 0 <;> simp [struckTab, h]; norm_num
  · show struckTab true s b = struckTab false s b - _
    by_cases h3 : b = 3 <;> simp [struckTab, (hP b hb).1, (hP b hb).2, h3]
  · show struckTab false s b ≤ struckTab true s b
    rw [hr b h1 h2]; simp [struckTab]
  · have hs : s = (0 : Fin 3) := by by_contra hn; simp [hn] at h
    show struckTab false s 0 ≤ struckTab false s b - _
    subst hs
    by_cases h3 : b = 3 <;> simp [struckTab, (hP b hb).1, (hP b hb).2, h3] <;> norm_num
  · have hs : s = (0 : Fin 3) := by by_contra hn; simp [hn] at h
    show struckTab false s 0 + _ ≤ struckTab false s b
    subst hs
    by_cases h3 : b = 3 <;> simp [struckTab, (hP b hb).1, (hP b hb).2, h3] <;> norm_num
  · show ∑ _b ∈ ({1, 2, 3} : Finset (Fin 5)), (1 : ℝ) * (if s = (0 : Fin 3) then 2 else 0) ≤ 1 * (if s = (0 : Fin 3) then 6 else 0)
    by_cases h : s = 0 <;> simp [h]; norm_num
  · simp
  · show struckTab false 0 0 < struckTab false 0 b - _
    by_cases h3 : b = 3 <;> simp [struckTab, (hP b hb).1, (hP b hb).2, h3] <;> norm_num

noncomputable def debtTab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 14 else 10) else if b = 1 ∨ b = 2 then (if l then 6 else 8) else 5

example : (mk debtTab).Superior false true := by
  have hF : ∀ b : Fin 5, b ∈ ({1, 2} : Finset (Fin 5)) → b ≠ 0 ∧ (b = 1 ∨ b = 2) := by decide
  have hS : Contract.Shift (mk debtTab) ({0} : Finset (Fin 5)) ({1, 2} : Finset (Fin 5)) false true 4 2 :=
    { disjoint := by decide
      g_nonneg := by norm_num
      c_nonneg := by norm_num
      present := fun s b hb => by
        show debtTab true s b = debtTab false s b + 4
        rw [Finset.mem_singleton.1 hb]; norm_num [debtTab]
      later := fun s b hb => by
        show debtTab true s b = debtTab false s b - 2
        simp only [debtTab, (hF b hb).1, (hF b hb).2]; norm_num
      rest := fun s b h1 h2 => by
        show debtTab true s b = debtTab false s b
        have h0 : b ≠ 0 := fun h => h1 (Finset.mem_singleton.2 h)
        have h3 : ¬ (b = 1 ∨ b = 2) := fun h => h2 (by rcases h with h | h <;> rw [h] <;> decide)
        simp [debtTab, h0, h3] }
  have : Nonempty (mk debtTab).State := ⟨(0 : Fin 3)⟩
  refine (debt_superior_iff hS (by norm_num) ⟨(1 : Fin 5), by decide⟩ (fun s s' b hb b' hb' => ?_) fun s s' b hb b' hb' => ?_).2 ?_
  · show debtTab false s' b' - 2 < debtTab false s b
    rw [Finset.mem_singleton.1 hb]; simp only [debtTab, (hF b' hb').1, (hF b' hb').2]; norm_num
  · show debtTab false s' b' ≤ debtTab false s b + 4
    rw [Finset.mem_singleton.1 hb]; simp only [debtTab, (hF b' hb').1, (hF b' hb').2]; norm_num
  · show (∑ _b ∈ ({0} : Finset (Fin 5)), (1 : ℝ)) * 4 ≤ (∑ _b ∈ ({1, 2} : Finset (Fin 5)), (1 : ℝ)) * 2
    norm_num

noncomputable def soilTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b.val < 2 then (if l then 11 else 10) else if b = 2 then (if l then (if s = 0 then -3 else 6) else 6) else 7

example : (mk soilTab).Superior false true := by
  have hG : ∀ b : Fin 5, b ∈ ({0, 1} : Finset (Fin 5)) ↔ b.val < 2 := by decide
  refine (contamination_superior_iff (C := mk soilTab) (G := ({0, 1} : Finset (Fin 5))) (O := ({2} : Finset (Fin 5))) (lc := true)
    (lp := false) (g := fun _ _ => 1) (x := fun s _ => if s = (0 : Fin 3) then 9 else 0) (by decide) (fun _ _ _ => by norm_num)
    (fun s _ _ => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b h1 h2 => ?_) (fun s s' b hb b' hb' _ => ?_)
    (fun s s' b hb b' hb' _ => ?_) ⟨(0 : Fin 3), (2 : Fin 5), by decide, by simp, fun s' b' hb' => ?_⟩).2 ?_
  · dsimp only; split_ifs <;> norm_num
  · show soilTab true s b = soilTab false s b + 1
    simp only [soilTab, (hG b).1 hb]; norm_num
  · show soilTab true s b = soilTab false s b - _
    rw [Finset.mem_singleton.1 hb]
    by_cases h : s = 0 <;> simp [soilTab, h]; norm_num
  · show soilTab true s b = soilTab false s b
    have h3 : b ≠ 2 := fun h => h2 (Finset.mem_singleton.2 h)
    have h4 : ¬ b.val < 2 := fun h => h1 ((hG b).2 h)
    unfold soilTab
    rw [ite_eq_right h4, ite_eq_right h4, ite_eq_right h3, ite_eq_right h3]
  · show soilTab false s' b' - (if s' = (0 : Fin 3) then 9 else 0) ≤ soilTab false s b
    rw [Finset.mem_singleton.1 hb']; simp only [soilTab, (hG b).1 hb]
    by_cases h : s' = 0 <;> simp [h] <;> norm_num
  · show soilTab false s' b' ≤ soilTab false s b + 1
    rw [Finset.mem_singleton.1 hb']; simp only [soilTab, (hG b).1 hb]; norm_num
  · show soilTab false 0 2 - (if (0 : Fin 3) = 0 then 9 else 0) < soilTab false s' b'
    simp only [soilTab, (hG b').1 hb']; norm_num
  · show ∑ _b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * ∑ _s : Fin 3, (1 : ℝ) * 1 ≤
      ∑ _b ∈ ({2} : Finset (Fin 5)), (1 : ℝ) * ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 9 else 0)
    simp; norm_num

noncomputable def capturedTab (x : ℝ) (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ := 10 + if l then (if s = 0 then x else 2) else 0

theorem captured_numbers (x : ℝ) : (0 ≤ x → (mk (capturedTab x)).Superior true false) ∧ (x < -4 → (mk (capturedTab x)).Superior false true) ∧
    (-4 < x → ¬ (mk (capturedTab x)).Superior false true) := by
  classical
  have hbad : ∀ s : Fin 3, (mk (capturedTab x)).bad s (0 : Fin 5) ↔ s = (0 : Fin 3) := by
    have h0 : ∀ s : Fin 3, GroupLift.Example.badE s 0 ↔ s = 0 := fun s => by fin_cases s <;> decide
    exact h0
  have hp : pBad (mk (capturedTab x)) (0 : Fin 5) = 1 := by
    have h1 : chanceOf (mk (capturedTab x)) (fun s => (mk (capturedTab x)).bad s (0 : Fin 5)) = 1 := by
      rw [chance_eq (fun s : Fin 3 => if s = 0 then 1 else 0) fun s => by
        by_cases h : s = 0
        · exact Or.inl ⟨(hbad s).2 h, by simp [h]⟩
        · exact Or.inr ⟨fun h' => h ((hbad s).1 h'), by simp [h]⟩]
      simp
    exact h1
  obtain ⟨t1, t2, t3⟩ := captured_three (C := mk (capturedTab x)) (e := (0 : Fin 5)) trivial (lN := false) (lT := true) (n := fun _ => 10)
    (a := fun _ => 2) (x := fun _ => x) (fun s b => by show capturedTab x false s b = 10; simp [capturedTab])
    (fun s b h => by
      show capturedTab x true s b = 10 + 2
      have h' : ¬ s = (0 : Fin 3) := fun e => h ((hbad s).2 e)
      simp [capturedTab, h'])
    (fun s b h => by
      show capturedTab x true s b = 10 + x
      have h' : s = (0 : Fin 3) := (hbad s).1 h
      simp [capturedTab, h'])
  rw [hp, mass_three] at t2 t3
  refine ⟨fun h => t1 (fun _ => ⟨by norm_num, h⟩) ⟨(0 : Fin 5), Or.inl (by norm_num)⟩,
    fun h => t2 (fun _ => by linarith) ⟨(0 : Fin 5), by linarith⟩, fun h => t3 (Finset.univ : Finset (Fin 5))
      (fun b hb => absurd (Finset.mem_univ _) hb) ?_⟩
  show 0 < ∑ _b : Fin 5, (1 : ℝ) * (1 * x + (3 - 1) * 2)
  simp; linarith

end Numbers

end Lex.BareTreatyCases
