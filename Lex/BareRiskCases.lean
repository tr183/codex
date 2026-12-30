import Lex.BareEnds
import Lex.BareHarm
import Lex.Finance
import Lex.PublicDebt
import Lex.International
import Lex.CoreInstances
import Lex.SmallTable

namespace Lex.BareRiskCases

open Finset Contract Filter FiniteLots BareAnyTwo BareEnds

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {u v : C.State → W.Being → ℝ}

theorem chanceOf_le_mass (E : C.State → Prop) : chanceOf C E ≤ Contract.mass C := by
  classical
  unfold chanceOf Contract.mass
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le

theorem price_prefers_iff [Nonempty C.State] {E : C.State → Prop} {m c D : ℝ} (hG : G.Nonempty)
    (ho : ∀ s b, b ∉ G → u s b = v s b) (hD : 0 < D) (hc : 0 ≤ c)
    (hv : ∀ s, ∀ b ∈ G, E s ∧ v s b = m - D ∨ ¬ E s ∧ v s b = m) (hu : ∀ s, ∀ b ∈ G, u s b = m - c) :
    PrefersP C u v ↔ Contract.mass C * c ≤ D * chanceOf C E := by
  classical
  have hv' : ∀ s, ∀ b ∈ G, v s b = m - if E s then D else 0 := fun s b hb => by
    rcases hv s b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rcases le_or_gt c D with hcD | hcD
  · rw [event_prefers_iff (E := E) (E' := fun _ => False) (D' := 0) hG ho hD hc le_rfl hcD hD.le hv'
      fun s b hb => by rw [hu s b hb]; simp, chanceOf_false]
    constructor <;> intro h <;> linarith
  · have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩
    obtain ⟨b, hb⟩ := hG
    refine iff_of_false (below_not_prefersP ho (t := m - D) (fun s b hb => ?_) ⟨Classical.arbitrary _, b, hb, ?_⟩) (not_le.2 ?_)
    · rcases hv s b hb with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]; linarith
    · rw [hu _ b hb]; linarith
    · calc D * chanceOf C E ≤ D * Contract.mass C := mul_le_mul_of_nonneg_left (chanceOf_le_mass E) hD.le
        _ = Contract.mass C * D := mul_comm _ _
        _ < Contract.mass C * c := mul_lt_mul_of_pos_left hcD hP

theorem price_superior_iff [Nonempty C.State] {E : C.State → Prop} {m c D : ℝ} (hG : G.Nonempty)
    (ho : ∀ s b, b ∉ G → u s b = v s b) (hc : 0 < c) (hcD : c < D)
    (hv : ∀ s, ∀ b ∈ G, E s ∧ v s b = m - D ∨ ¬ E s ∧ v s b = m) (hu : ∀ s, ∀ b ∈ G, u s b = m - c) :
    SuperiorP C u v ↔ Contract.mass C * c ≤ D * chanceOf C E := by
  rw [← price_prefers_iff hG ho (hc.trans hcD) hc.le hv hu]
  refine ⟨fun h => h.1, fun h => ?_⟩
  have hv2 : ∀ s, ∀ b ∈ G, v s b = m - D ∨ v s b = m := fun s b hb => (hv s b hb).imp And.right And.right
  obtain ⟨b, hb⟩ := hG
  exact (ends_superiorP_iff ho (by linarith) hv2 fun s b hb => by rw [hu s b hb]; linarith).2
    ⟨((ends_prefersP_iff ho (by linarith) hv2).1 h).2, Or.inr ⟨Classical.arbitrary _, b, hb, by rw [hu _ b hb]; constructor <;> linarith⟩⟩

theorem audit_prefers_iff [Nonempty C.State] {lN lA : C.Law} {w0 m κ : ℝ} {mis : C.State → Prop}
    (h : PublicDebt.Audit C G lN lA w0 m κ mis) (hG : G.Nonempty) (hm : 0 < m) (hκ : 0 ≤ κ) :
    C.Prefers lA lN ↔ Contract.mass C * κ ≤ m * chanceOf C mis :=
  price_prefers_iff hG h.outside hm hκ (fun s b hb => by
    rw [h.none s b hb]; by_cases hs : mis s <;> simp [hs]) h.audited

theorem audit_superior_iff [Nonempty C.State] {lN lA : C.Law} {w0 m κ : ℝ} {mis : C.State → Prop}
    (h : PublicDebt.Audit C G lN lA w0 m κ mis) (hG : G.Nonempty) (hκ : 0 < κ) (hκm : κ < m) :
    C.Superior lA lN ↔ Contract.mass C * κ ≤ m * chanceOf C mis :=
  price_superior_iff hG h.outside hκ hκm (fun s b hb => by
    rw [h.none s b hb]; by_cases hs : mis s <;> simp [hs]) h.audited

theorem discretion_iff {lD lR : C.Law} {w0 D ρ : ℝ} {o : W.Being} (outside : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lD s b)
    (disc : ∀ s, ∀ b ∈ G, C.bad s o ∧ C.welfare lD s b = w0 - D ∨ ¬ C.bad s o ∧ C.welfare lD s b = w0)
    (rule : ∀ s, ∀ b ∈ G, C.welfare lR s b = w0 - ρ) (ho : W.actor o) (hρ : 0 < ρ) (hG : G.Nonempty) : C.Superior lD lR ↔ D ≤ ρ := by
  obtain ⟨b, hb⟩ := hG
  constructor
  · intro hS
    by_contra hn
    obtain ⟨s, hs⟩ := exists_bad (C := C) ho
    refine below_not_prefersP (C := C) (S := G) (u := C.welfare lD) (v := C.welfare lR) (t := w0 - ρ)
      (fun s b hb => (outside s b hb).symm) (fun s b hb => (rule s b hb).ge) ⟨s, b, hb, ?_⟩ hS.1
    rcases disc s b hb with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]; linarith
    · exact absurd hs h
  · intro hle
    have hw : ∀ s b, C.welfare lR s b ≤ C.welfare lD s b := fun s b => by
      by_cases hb : b ∈ G
      · rcases disc s b hb with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h, rule s b hb] <;> linarith
      · exact (outside s b hb).le
    obtain ⟨s, hs⟩ := exists_good (C := C) ho
    refine (BareHarm.better_superior_iff hw).2 ⟨s, b, ?_⟩
    rcases disc s b hb with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hs
    · rw [h, rule s b hb]; linarith

theorem capture_test {b o : W.Being} {κ D : ℝ} {caught : C.State → Prop} (hD : 0 ≤ D)
    (hu : ∀ s, caught s ∧ u s b = v s b - κ + D ∨ ¬ caught s ∧ u s b = v s b - κ) (capture : ∀ s, caught s → ¬ C.bad s o)
    (h : ∑ s ∈ C.states, C.prob s * v s b ≤ ∑ s ∈ C.states, C.prob s * u s b) :
    Contract.mass C * κ ≤ chanceOf C caught * D ∧ Contract.mass C * κ ≤ (Contract.mass C - pBad C o) * D := by
  classical
  have e : ∀ s, u s b = v s b - κ + if caught s then D else 0 := fun s => by
    rcases hu s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have e1 : ∑ s ∈ C.states, C.prob s * u s b = ∑ s ∈ C.states, C.prob s * v s b - Contract.mass C * κ + chanceOf C caught * D := by
    simp only [e, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    have h3 : ∑ s ∈ C.states, C.prob s * (if caught s then D else 0) = chanceOf C caught * D := by
      unfold chanceOf
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    rw [h3]; rfl
  have h1 : Contract.mass C * κ ≤ chanceOf C caught * D := by linarith
  have h2 : chanceOf C caught + pBad C o ≤ Contract.mass C := by
    unfold pBad chanceOf Contract.mass
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun s _ h1 h2 => capture s h1 h2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun s _ _ => (C.prob_pos s).le
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right (by linarith) hD)⟩

theorem own_event_superior {E E' : W.Being → C.State → Prop} {m c D D' : W.Being → ℝ}
    (hc : ∀ b, 0 ≤ c b) (hD' : ∀ b, 0 ≤ D' b) (hcD : ∀ b, c b ≤ D b) (hDD : ∀ b, D' b ≤ D b)
    (hv : ∀ s b, E b s ∧ C.welfare l s b = m b - D b ∨ ¬ E b s ∧ C.welfare l s b = m b)
    (hu : ∀ s b, E' b s ∧ C.welfare l' s b = m b - D' b ∨ ¬ E' b s ∧ C.welfare l' s b = m b - c b)
    (hle : ∀ b, (Contract.mass C - chanceOf C (E' b)) * c b + chanceOf C (E' b) * D' b ≤ chanceOf C (E b) * D b)
    (hlt : ∃ b, (Contract.mass C - chanceOf C (E' b)) * c b + chanceOf C (E' b) * D' b < chanceOf C (E b) * D b) :
    C.Superior l' l := by
  classical
  have ev : ∀ s b, C.welfare l s b = m b - if E b s then D b else 0 := fun s b => by
    rcases hv s b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have eu : ∀ s b, C.welfare l' s b = m b - if E' b s then D' b else c b := fun s b => by
    rcases hu s b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have e1 : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b = Contract.mass C * m b - chanceOf C (E b) * D b := fun b => by
    simp only [ev, mul_sub, Finset.sum_sub_distrib]
    rw [sum_event, ← Finset.sum_mul]; unfold Contract.mass; ring
  have e2 : ∀ b, ∑ s ∈ C.states, C.prob s * min (C.welfare l' s b) (m b) =
      Contract.mass C * m b - ((Contract.mass C - chanceOf C (E' b)) * c b + chanceOf C (E' b) * D' b) := fun b => by
    have : ∀ s, min (C.welfare l' s b) (m b) = m b - if E' b s then D' b else c b := fun s => by
      rw [eu s b, min_eq_left (by split_ifs <;> linarith [hc b, hD' b])]
    simp only [this, mul_sub, Finset.sum_sub_distrib]
    rw [sum_event, ← Finset.sum_mul]; unfold Contract.mass; ring
  have hD : ∀ b, 0 ≤ D b := fun b => (hc b).trans (hcD b)
  refine each_ends_superior (lo := fun b => m b - D b) (hi := m) (fun b => by linarith [hD b])
    (fun s b => (hv s b).imp And.right And.right) (fun s b => ?_) (fun b => ?_) ?_
  · rw [eu s b]; split_ifs <;> linarith [hcD b, hDD b]
  · rw [e1, e2]; linarith [hle b]
  · obtain ⟨b, hb⟩ := hlt
    exact ⟨b, by rw [e1, e2]; linarith⟩

theorem paid_force_superior {lD lP : C.Law} {w c : W.Being → ℝ} (paid : ∀ s b, C.welfare lP s b = w b - c b)
    (fair : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b ≤ ∑ s ∈ C.states, C.prob s * (w b - c b))
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) : C.Superior lP lD :=
  BareHarm.sure_superior (d := fun b => w b - c b) (fun s b => (paid s b).ge) (fun b => by rw [Finset.sum_mul]; exact fair b)
    (by obtain ⟨b, hb⟩ := hlt; exact ⟨b, by rw [Finset.sum_mul]; exact hb⟩)

theorem sureLoss_case {lD lP : C.Law} {w V c : W.Being → ℝ} (h : International.SureLoss C lD lP w V c)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) : C.Superior lP lD :=
  paid_force_superior h.paid h.fair hlt

theorem security_case {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) : C.Superior lS lN :=
  paid_force_superior h.deterred h.fair hlt

noncomputable def kindWt {K : Type*} (C : Contract W) (G : Finset W.Being) (kind : C.State → W.Being → K) (k : K) (E : C.State → Prop) : ℝ := by
  classical exact ∑ i ∈ (C.states ×ˢ G).filter (fun i => kind i.1 i.2 = k), if E i.1 then C.prob i.1 * C.chance i.2 else 0

theorem kindWt_eq {K : Type*} [DecidableEq K] {kind : C.State → W.Being → K} {k : K} {E : C.State → Prop} [DecidablePred E] :
    kindWt C G kind k E = ∑ s ∈ C.states, ∑ b ∈ G, if kind s b = k ∧ E s then C.prob s * C.chance b else 0 := by
  classical
  unfold kindWt
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : kind s b = k <;> by_cases h2 : E s <;> simp [h1, h2]

open Classical in

theorem kinds_superior {K : Type*} {kind : C.State → W.Being → K} {E E' : C.State → Prop} {m c D D' : K → ℝ}
    (ho : ∀ s b, b ∉ G → v s b ≤ u s b) (hc : ∀ k, 0 ≤ c k) (hD' : ∀ k, 0 ≤ D' k) (hcD : ∀ k, c k ≤ D k) (hDD : ∀ k, D' k ≤ D k)
    (hv : ∀ s, ∀ b ∈ G, v s b = m (kind s b) - if E s then D (kind s b) else 0)
    (hu : ∀ s, ∀ b ∈ G, u s b = m (kind s b) - if E' s then D' (kind s b) else c (kind s b))
    (hle : ∀ k, kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k ≤ kindWt C G kind k E * D k)
    (hlt : ∃ k, kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k < kindWt C G kind k E * D k) :
    SuperiorP C u v := by
  have hD : ∀ k, 0 ≤ D k := fun k => (hc k).trans (hcD k)
  have ev : ∀ k, ∑ i ∈ (BareExchange.posG C G).filter (fun i => kind i.1 i.2 = k), BareExchange.wtP C i * v i.1 i.2 =
      ∑ i ∈ (BareExchange.posG C G).filter (fun i => kind i.1 i.2 = k), BareExchange.wtP C i * m k - kindWt C G kind k E * D k := fun k => by
    unfold kindWt
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    rw [hv i.1 i.2 (Finset.mem_product.1 h1).2, h2]
    unfold BareExchange.wtP
    split_ifs <;> ring
  have eu : ∀ k, ∑ i ∈ (BareExchange.posG C G).filter (fun i => kind i.1 i.2 = k), BareExchange.wtP C i * u i.1 i.2 =
      ∑ i ∈ (BareExchange.posG C G).filter (fun i => kind i.1 i.2 = k), BareExchange.wtP C i * m k -
        (kindWt C G kind k (fun s => ¬ E' s) * c k + kindWt C G kind k E' * D' k) := fun k => by
    unfold kindWt
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    rw [hu i.1 i.2 (Finset.mem_product.1 h1).2, h2]
    unfold BareExchange.wtP
    by_cases h : E' i.1 <;> simp [h] <;> ring
  have hw : ∀ k, Weak ((BareExchange.posG C G).filter fun i => kind i.1 i.2 = k) (BareExchange.wtP C) (fun q => u q.1 q.2) (fun q => v q.1 q.2) := fun k => by
    refine ExchangeMoves.exchange_weak (fun i _ => BareExchange.wtP_nonneg i) (fun i hi j hj hg hl => ?_) (by rw [ev, eu]; linarith [hle k])
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hi
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hj
    have hi2 := (Finset.mem_product.1 a1).2
    have hj2 := (Finset.mem_product.1 b1).2
    rw [hv _ _ hi2, hu _ _ hi2, a2] at hg
    rw [hv _ _ hj2, hu _ _ hj2, b2] at hl
    rw [hv _ _ hi2, hu _ _ hi2, hv _ _ hj2, hu _ _ hj2, a2, b2]
    have := hc k; have := hD' k; have := hcD k; have := hDD k; have := hD k
    constructor
    · split_ifs at hg hl ⊢ <;> linarith
    · split_ifs at hg hl ⊢ <;> linarith
  refine BareExchange.superiorP_of_table ho (BareExchange.sup_of_classes (fun i => kind i.1 i.2) hw ?_)
  obtain ⟨k, hk⟩ := hlt
  exact ⟨k, hw k, id, chooser_id, by simp only [id]; rw [ev, eu]; linarith⟩

theorem runRisk_case {imp : C.State → W.Being → Prop} {run : C.State → Prop} {lu lg : C.Law} {f : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : Finance.RunRisk C G imp run lu lg f c₁ c₂) (hf : StrictMono f) (h1 : 1 < c₁) (h12 : c₁ ≤ c₂) (hrun : ∃ s, run s) (hG : G.Nonempty) :
    C.Superior lg lu := by
  classical
  have hwt : ∀ k E, 0 ≤ kindWt C G (fun s b => decide (imp s b)) k E := fun k E =>
    Finset.sum_nonneg fun i _ => by split_ifs; exacts [mul_nonneg (C.prob_pos _).le (C.chance_pos _).le, le_rfl]
  have hf1 : ∀ k : Bool, f 1 < if k then f c₁ else f c₂ := fun k => by
    cases k
    · exact hf (h1.trans_le h12)
    · exact hf h1
  refine kinds_superior (C := C) (G := G) (kind := fun s b => decide (imp s b)) (E := run) (E' := fun _ => False)
    (m := fun k => if k then f c₁ else f c₂) (c := fun _ => 0) (D := fun k => (if k then f c₁ else f c₂) - f 1) (D' := fun _ => 0)
    (fun s b hb => (h.outside s b hb).ge) (fun _ => le_rfl) (fun _ => le_rfl) (fun k => by linarith [hf1 k]) (fun k => by linarith [hf1 k])
    (fun s b hb => ?_) (fun s b hb => ?_) (fun k => ?_) ?_
  · by_cases hs : run s
    · rw [h.panic s b hb hs]; simp [hs]
    · rw [h.calm s b hb hs]; by_cases hi : imp s b <;> simp [hs, hi]
  · rw [h.guaranteed s b hb]; by_cases hi : imp s b <;> simp [hi]
  · simp only [mul_zero, add_zero]; exact mul_nonneg (hwt _ _) (by linarith [hf1 k])
  · obtain ⟨s, hs⟩ := hrun
    obtain ⟨b, hb⟩ := hG
    refine ⟨decide (imp s b), ?_⟩
    simp only [mul_zero, add_zero]
    refine mul_pos ?_ (by linarith [hf1 (decide (imp s b))])
    unfold kindWt
    refine Finset.sum_pos' (fun i _ => ?_) ⟨(s, b), ?_, ?_⟩
    · split_ifs
      exacts [mul_nonneg (C.prob_pos _).le (C.chance_pos _).le, le_rfl]
    · simp [hb, C.mem_states s]
    · rw [ite_eq_left hs]
      exact mul_pos (C.prob_pos s) (C.chance_pos b)

theorem chain_cost_idle [Nonempty C.State] {fail : C.State → Prop} {x y : ℝ} (hy : 0 ≤ y)
    (h : Contract.mass C * x ≤ chanceOf C fail * y) : x ≤ y := by
  have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩
  exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right (chanceOf_le_mass fail) hy)) hP

theorem limit_superior [Nonempty C.State] {fail : C.State → Prop} {g c L L' : ℝ} (hG : G.Nonempty)
    (ho : ∀ s b, b ∉ G → u s b = v s b) (hL' : 0 ≤ L') (hLL : L' ≤ L)
    (hv : ∀ s, ∀ b ∈ G, fail s ∧ v s b = g - L ∨ ¬ fail s ∧ v s b = g)
    (hu : ∀ s, ∀ b ∈ G, fail s ∧ u s b = g - c - L' ∨ ¬ fail s ∧ u s b = g - c)
    (h : Contract.mass C * c < chanceOf C fail * (L - L')) : SuperiorP C u v := by
  classical
  have hx := chain_cost_idle (sub_nonneg.2 hLL) h.le
  rcases le_or_gt 0 c with hc | hc
  · have hD : 0 < L := by
      by_contra hn
      have : L - L' ≤ 0 := by linarith
      have h1 := mul_nonpos_of_nonneg_of_nonpos (chanceOf_nonneg (C := C) fail) this
      have h2 : 0 ≤ Contract.mass C * c := mul_nonneg (Finset.sum_nonneg fun s _ => (C.prob_pos s).le) hc
      linarith
    refine event_superior (E := fail) (E' := fail) (m := g) (c := c) (D := L) (D' := c + L') hG ho hD hc (by linarith)
      (by linarith) (by linarith) (fun s b hb => ?_) (fun s b hb => ?_) (by linarith)
    · rcases hv s b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · rcases hu s b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]; ring
  · obtain ⟨b, hb⟩ := hG
    refine (BareHarm.better_superiorP_iff fun s b => ?_).2 ⟨Classical.arbitrary _, b, ?_⟩
    · by_cases hb : b ∈ G
      · rcases hv s b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu s b hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          first | exact absurd h1 h3 | exact absurd h3 h1 | (rw [h2, h4]; linarith)
      · exact (ho s b hb).ge
    · rcases hv (Classical.arbitrary _) b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hu (Classical.arbitrary _) b hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        first | exact absurd h1 h3 | exact absurd h3 h1 | (rw [h2, h4]; linarith)

theorem chain_superior [Nonempty C.State] {lU lE : C.Law} {fail : C.State → Prop} {g gE lam : ℝ} {K xU xE : ℕ → ℝ} {n : ℕ}
    (h : CoreInstances.Chain C G lU lE fail g gE lam K xU xE n) (hlam : 0 ≤ lam) (hG : G.Nonempty)
    (hm : Contract.mass C * (g - gE) < chanceOf C fail * (lam * n)) : C.Superior lE lU :=
  limit_superior (fail := fail) (g := g) (c := g - gE) (L := lam * (n + 1)) (L' := lam) hG h.outside hlam
    (by nlinarith [mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) n)])
    (fun s b hb => by rw [h.unlimited s b hb, h.failed_unlimited]; by_cases hs : fail s <;> simp [hs])
    (fun s b hb => by rw [h.limited s b hb, h.failed_limited]; by_cases hs : fail s <;> simp [hs])
    (by rw [show lam * ((n : ℝ) + 1) - lam = lam * n by ring]; exact hm)

theorem deposits_iff {early : C.State → W.Being → Prop} {x y x' y' : ℝ} (ho : ∀ s b, b ∉ G → u s b = v s b)
    (h2 : x' ≤ y) (h3 : x ≤ y') (h4 : y' ≤ y)
    (hv : ∀ s, ∀ b ∈ G, early s b ∧ v s b = x ∨ ¬ early s b ∧ v s b = y)
    (hu : ∀ s, ∀ b ∈ G, early s b ∧ u s b = x' ∨ ¬ early s b ∧ u s b = y') :
    PrefersP C u v ↔ 0 ≤ net C G u v := by
  refine prefersP_iff_net ho fun s b s' b' hg hl => ?_
  have hb : b ∈ G := by by_contra hn; rw [ho s b hn] at hg; exact lt_irrefl _ hg
  have hb' : b' ∈ G := by by_contra hn; rw [ho s' b' hn] at hl; exact lt_irrefl _ hl
  rcases hv s b hb with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hu s b hb with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;>
    first
    | exact absurd a1 a3
    | exact absurd a3 a1
    | (rw [a2, a4] at hg
       rcases hv s' b' hb' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rcases hu s' b' hb' with ⟨b3, b4⟩ | ⟨b3, b4⟩ <;>
         first
         | exact absurd b1 b3
         | exact absurd b3 b1
         | (rw [b2, b4] at hl; rw [a2, a4, b2, b4]; constructor <;> linarith))

theorem deposits_superior_iff {early : C.State → W.Being → Prop} {x y x' y' : ℝ} (ho : ∀ s b, b ∉ G → u s b = v s b)
    (h1 : x < x') (h2 : x' < y) (h3 : x ≤ y') (h4 : y' ≤ y)
    (hv : ∀ s, ∀ b ∈ G, early s b ∧ v s b = x ∨ ¬ early s b ∧ v s b = y)
    (hu : ∀ s, ∀ b ∈ G, early s b ∧ u s b = x' ∨ ¬ early s b ∧ u s b = y') (some : ∃ s, ∃ b ∈ G, early s b) :
    SuperiorP C u v ↔ 0 ≤ net C G u v := by
  rw [← deposits_iff ho h2.le h3 h4 hv hu]
  refine ⟨fun h => h.1, fun h => ?_⟩
  have hv2 : ∀ s, ∀ b ∈ G, v s b = x ∨ v s b = y := fun s b hb => (hv s b hb).imp And.right And.right
  obtain ⟨s, b, hb, he⟩ := some
  refine (ends_superiorP_iff ho (h1.trans h2) hv2 fun s b hb => ?_).2 ⟨((ends_prefersP_iff ho (h1.trans h2) hv2).1 h).2,
    Or.inr ⟨s, b, hb, ?_⟩⟩
  · rcases hu s b hb with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]; exact h1.le; exact h3
  · rcases hu s b hb with ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact ⟨h1.ne', h2.ne⟩
    · exact absurd he e

section Numbers

open SmallTable

theorem three (f : Fin 3 → ℝ) {Law : Type} {tab : Law → Fin 3 → Fin 5 → ℝ} : ∑ s ∈ (mk tab).states, (mk tab).prob s * f s = f 0 + f 1 + f 2 := by
  show ∑ s : Fin 3, (1 : ℝ) * f s = _
  simp only [one_mul, Fin.sum_univ_three]

noncomputable def auditTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ := if l then 20 - 3 else if s = 0 then 20 - 9 else 20

example : (mk auditTab).Superior true false := by
  classical
  have h3 : chanceOf (mk auditTab) (fun s => s = (0 : Fin 3)) = 1 := by
    rw [chance_eq (fun s : Fin 3 => if s = 0 then 1 else 0) fun s => by by_cases h : s = 0 <;> simp [h]]; simp
  refine (price_superior_iff (C := mk auditTab) (G := (Finset.univ : Finset (Fin 5))) (E := fun s => s = (0 : Fin 3)) (m := 20) (c := 3)
    (D := 9) ⟨(0 : Fin 5), Finset.mem_univ _⟩ (fun s b hb => absurd (Finset.mem_univ _) hb) (by norm_num) (by norm_num) (fun s b _ => ?_)
    fun s b _ => ?_).2 ?_
  · show s = (0 : Fin 3) ∧ auditTab false s b = 20 - 9 ∨ ¬ s = (0 : Fin 3) ∧ auditTab false s b = 20
    by_cases h : s = 0 <;> simp [auditTab, h]
  · show auditTab true s b = 20 - 3
    simp [auditTab]
  · rw [h3, mass_three]; norm_num

noncomputable def draftTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then 20 - (if b.val < 3 then 2 else 0) else 20 - (if b.val = s.val then 9 else 0)

example : (mk draftTab).Superior true false := by
  refine paid_force_superior (C := mk draftTab) (w := fun _ => 20) (c := fun b : Fin 5 => if b.val < 3 then 2 else 0) (fun s b => ?_)
    (fun b => ?_) ⟨(0 : Fin 5), ?_⟩
  · show draftTab true s b = _
    simp [draftTab]
  · refine le_trans (le_of_eq (three fun s => draftTab false s b)) (le_trans ?_ (le_of_eq (three fun _ => 20 - if b.val < 3 then 2 else 0).symm))
    fin_cases b <;> norm_num [draftTab]
  · refine lt_of_le_of_lt (le_of_eq (three fun s => draftTab false s 0)) (lt_of_lt_of_le ?_
      (le_of_eq (three fun _ => 20 - if (0 : Fin 5).val < 3 then 2 else 0).symm))
    norm_num [draftTab]

noncomputable def limitTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  if l then (if s = 0 then 20 - 2 - 4 else 20 - 2) else if s = 0 then 20 - 12 else 20

example : SuperiorP (mk limitTab) (limitTab true) (limitTab false) := by
  classical
  have h3 : chanceOf (mk limitTab) (fun s => s = (0 : Fin 3)) = 1 := by
    rw [chance_eq (fun s : Fin 3 => if s = 0 then 1 else 0) fun s => by by_cases h : s = 0 <;> simp [h]]; simp
  refine limit_superior (C := mk limitTab) (G := (Finset.univ : Finset (Fin 5))) (fail := fun s => s = (0 : Fin 3)) (g := 20) (c := 2)
    (L := 12) (L' := 4) ⟨(0 : Fin 5), Finset.mem_univ _⟩ (fun s b hb => absurd (Finset.mem_univ _) hb) (by norm_num) (by norm_num)
    (fun s b _ => ?_) (fun s b _ => ?_) ?_
  · by_cases h : s = (0 : Fin 3) <;> simp [limitTab, h]
  · by_cases h : s = (0 : Fin 3) <;> simp [limitTab, h]
  · rw [h3, mass_three]; norm_num

noncomputable def depositTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s.val ≤ b.val then (if l then 3 else 1) else (if l then 4 else 5)

example : PrefersP (mk depositTab) (fun s b => if b.val < 2 then depositTab true s b else 0)
    (fun s b => if b.val < 2 then depositTab false s b else 0) := by
  have hm : ∀ b : Fin 5, b ∈ ({0, 1} : Finset (Fin 5)) ↔ b.val < 2 := by decide
  refine (deposits_iff (C := mk depositTab) (G := ({0, 1} : Finset (Fin 5))) (early := fun s b => s.val ≤ b.val) (x := 1) (y := 5)
    (x' := 3) (y' := 4) (fun s b hb => ?_) (by norm_num) (by norm_num) (by norm_num) (fun s b hb => ?_) (fun s b hb => ?_)).2 ?_
  · have : ¬ b.val < 2 := fun h => hb ((hm b).2 h)
    simp [this]
  · have := (hm b).1 hb
    by_cases h : s.val ≤ b.val <;> simp [depositTab, h, this]
  · have := (hm b).1 hb
    by_cases h : s.val ≤ b.val <;> simp [depositTab, h, this]
  · show (0 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 3)) ×ˢ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * 1 *
      ((if i.2.val < 2 then depositTab true i.1 i.2 else 0) - (if i.2.val < 2 then depositTab false i.1 i.2 else 0))
    rw [Finset.sum_product]
    simp only [Fin.sum_univ_three]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num [depositTab]

noncomputable def kindTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  (if b.val = s.val then 15 else 20) - if l then (if s = 1 then 2 else 1) else (if s = 0 then (if b.val = s.val then 6 else 11) else 0)

example : SuperiorP (mk kindTab) (kindTab true) (kindTab false) := by
  have key : ∀ (k : Bool) (E : Fin 3 → Prop) [DecidablePred E], kindWt (mk kindTab) (Finset.univ : Finset (Fin 5))
      (fun (s : Fin 3) (b : Fin 5) => decide (b.val = s.val)) k E =
      ((∑ s : Fin 3, ∑ b : Fin 5, if decide (b.val = s.val) = k ∧ E s then 1 else 0 : ℕ) : ℝ) := fun k E _ => by
    refine kindWt_eq.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact one_mul 1
    · rfl
  have e1 := (key true (fun s => s = 0)).trans (congrArg _ (show _ = 1 by decide))
  have e2 := (key true (fun s => ¬ s = 1)).trans (congrArg _ (show _ = 2 by decide))
  have e3 := (key true (fun s => s = 1)).trans (congrArg _ (show _ = 1 by decide))
  have f1 := (key false (fun s => s = 0)).trans (congrArg _ (show _ = 4 by decide))
  have f2 := (key false (fun s => ¬ s = 1)).trans (congrArg _ (show _ = 8 by decide))
  have f3 := (key false (fun s => s = 1)).trans (congrArg _ (show _ = 4 by decide))
  refine kinds_superior (C := mk kindTab) (G := (Finset.univ : Finset (Fin 5))) (kind := fun (s : Fin 3) (b : Fin 5) => decide (b.val = s.val))
    (E := fun s => s = (0 : Fin 3)) (E' := fun s => s = (1 : Fin 3)) (m := fun k => if k then 15 else 20) (c := fun _ => 1)
    (D := fun k => if k then 6 else 11) (D' := fun _ => 2) (fun s b hb => absurd (Finset.mem_univ _) hb) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun k => by cases k <;> norm_num) (fun k => by cases k <;> norm_num) (fun s b _ => ?_) (fun s b _ => ?_)
    (fun k => ?_) ⟨true, ?_⟩
  · by_cases h : b.val = s.val <;> by_cases h0 : s = (0 : Fin 3) <;> simp [kindTab, h, h0]
  · by_cases h : b.val = s.val <;> by_cases h0 : s = (1 : Fin 3) <;> simp [kindTab, h, h0]
  · cases k
    · refine le_trans (le_of_eq (congrArg₂ (· + ·) (congrArg (· * _) f2) (congrArg (· * _) f3))) (le_trans ?_ (le_of_eq (congrArg (· * _) f1.symm)))
      norm_num
    · refine le_trans (le_of_eq (congrArg₂ (· + ·) (congrArg (· * _) e2) (congrArg (· * _) e3))) (le_trans ?_ (le_of_eq (congrArg (· * _) e1.symm)))
      norm_num
  · refine lt_of_eq_of_lt (congrArg₂ (· + ·) (congrArg (· * _) e2) (congrArg (· * _) e3)) (lt_of_lt_of_eq ?_ (congrArg (· * _) e1.symm))
    norm_num

end Numbers

end Lex.BareRiskCases
