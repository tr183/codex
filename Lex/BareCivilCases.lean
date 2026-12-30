import Lex.BareExchange
import Lex.BareAnyTwo
import Lex.Contracts
import Lex.ContractsII
import Lex.Obligations
import Lex.Corporations
import Lex.Insolvency
import Lex.Space
import Lex.International
import Lex.SmallTable

namespace Lex.BareCivilCases

open Finset Contract FiniteLots BareExchange

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem pairNoBetter_iff {x y : W.Being} {s : C.State} : PairNoBetter C l l' x y s ↔
    min (C.welfare l s x) (C.welfare l s y) ≤ min (C.welfare l' s x) (C.welfare l' s y) ∧
      C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩)
    · exact ⟨min_le_min h1 h2, by linarith⟩
    · exact ⟨(min_le_right _ _).trans (le_min h1 h2), h3⟩
    · exact ⟨(min_le_left _ _).trans (le_min h1 h2), h3⟩
  · rintro ⟨h1, h2⟩
    rcases le_total (C.welfare l s x) (C.welfare l s y) with h | h
    · rw [min_eq_left h, le_min_iff] at h1; exact Or.inr ⟨Or.inr h1, h2⟩
    · rw [min_eq_right h, le_min_iff] at h1; exact Or.inr ⟨Or.inl h1, h2⟩

theorem consentDefect_pair {x y : W.Being} (h : Contracts.ConsentDefect C x y l l') (s : C.State) :
    PairNoBetter C l l' x y s := by
  by_cases hb : C.bad s x
  · exact Or.inr ⟨Or.inl (h.victim_low s hb), h.no_gain s hb⟩
  · exact Or.inl (h.else_le s hb)

theorem exploitativeTerm_pair {x y : W.Being} {g c : ℝ} (h : Contracts.ExploitativeTerm C x y g c l l') (hc : 0 ≤ c)
    (hg : g ≤ c) (s : C.State) : PairNoBetter C l l' x y s := by
  refine Or.inr ⟨Or.inl ⟨?_, ?_⟩, ?_⟩ <;> have h1 := h.drafter s <;> have h2 := h.reader s <;> have h3 := h.weaker s <;> linarith

theorem lossyTransfer_pair {x y : W.Being} {w : C.State → Prop} (h : ContractsII.LossyTransfer C x y l l' w) (s : C.State) :
    PairNoBetter C l l' x y s := by
  by_cases hb : w s
  · exact Or.inr ⟨Or.inl (h.loser s hb), (h.loss s hb).le⟩
  · exact Or.inl (h.other s hb)

theorem knownMistake_pair {x y : W.Being} {t : C.State → ℝ} (h : ContractsII.KnownMistake C x y l l' t) (s : C.State) :
    PairNoBetter C l l' x y s := by
  have h1 := h.knower s; have h2 := h.mistaken s; have h3 := h.nonneg s; have h4 := h.means s
  exact Or.inr ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩

theorem bothSides_pair {a₁ a₂ x y : W.Being} {t : C.State → ℝ} (h : Obligations.BothSides C a₁ a₂ x y l l' t) (s : C.State) :
    PairNoBetter C l l' x y s := by
  have h1 := h.winner s; have h2 := h.loser s; have h3 := h.nonneg s; have h4 := h.means s
  exact Or.inr ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩

theorem reimbursement_pair {r v : W.Being} {e : C.State → ℝ} (h : Obligations.Reimbursement C r v l l' e) (s : C.State) :
    PairNoBetter C l l' r v s := by
  have h1 := h.rescuer s; have h2 := h.victim s; have h3 := h.nonneg s; have h4 := h.means s
  exact Or.inr ⟨Or.inr ⟨by linarith, by linarith⟩, by linarith⟩

theorem pair_third_superior {x y z : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hpair : ∀ s, PairNoBetter C l l' x y s) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hz : z ≠ x) (hz' : z ≠ y) (hs : ∃ s, C.welfare l s z < C.welfare l' s z) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hs
  have key : ∀ T, x ∈ W.upto T → y ∈ W.upto T → z ∈ W.upto T → C.value T id l < C.value T id l' := fun T hx hy hzT => by
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => id (C.welfare l s b))
        (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch]) (hpair s).total
        (fun b _ hbx hby => hrest s b hbx hby)
    · rw [← Finset.add_sum_erase _ _ hzT, ← Finset.add_sum_erase (W.upto T) (fun b => C.prob s₀ * C.chance b * id (C.welfare l' s₀ b)) hzT]
      refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs₀ (C.weight_pos s₀ z)) ?_
      exact sum_pair_le (Finset.mem_erase.2 ⟨hz.symm, hx⟩) (Finset.mem_erase.2 ⟨hz'.symm, hy⟩) hxy
        (fun b => C.prob s₀ * C.chance b) (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
        (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch]) (hpair s₀).total (fun b _ hbx hby => hrest s₀ b hbx hby)
  have h : C.Superior l' l := by
    refine ⟨prefers_of_pair hxy hch hpair hrest, id, chooser_id, ?_⟩
    filter_upwards [eventually_mem_pair x y, Filter.eventually_ge_atTop (W.gen z)] with T hT hzT
    exact key T hT.1 hT.2 (W.mem_upto.2 hzT)
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem pierce_superior {k : W.Being} {V : Finset W.Being} {calm : C.State → Prop}
    (hout : ∀ s b, b ∉ V → b ≠ k → C.welfare l s b ≤ C.welfare l' s b)
    (hV : ∀ s, ∀ v ∈ V, C.welfare l s v ≤ C.welfare l' s v)
    (hcalm : ∀ s, calm s → C.welfare l s k ≤ C.welfare l' s k)
    (hpaid : ∀ s, ¬ calm s → (∀ v ∈ V, C.welfare l s v < C.welfare l' s v →
        C.welfare l s v ≤ C.welfare l' s k ∧ C.welfare l' s v ≤ C.welfare l s k) ∧
      C.chance k * (C.welfare l s k - C.welfare l' s k) ≤ ∑ v ∈ V, C.chance v * (C.welfare l' s v - C.welfare l s v))
    (hk : k ∉ V)
    (hs : ∃ s, calm s ∧ ∃ b, (b ∈ V ∨ b = k) ∧ C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have hsplit : ∀ (s : C.State) (m : C.Law), ∑ i ∈ posG C (insert k V) with i.1 = s, wtP C i * lev C m i =
      C.prob s * (C.chance k * C.welfare m s k + ∑ v ∈ V, C.chance v * C.welfare m s v) := fun s m => by
    rw [sum_state (C := C) (G := insert k V) s fun q => wtP C q * lev C m q, Finset.sum_insert hk, mul_add, Finset.mul_sum]
    simp only [wtP, lev, mul_assoc]
  have hdiff : ∀ s, 0 ≤ C.chance k * (C.welfare l' s k - C.welfare l s k) +
      ∑ v ∈ V, C.chance v * (C.welfare l' s v - C.welfare l s v) := fun s => by
    by_cases hc : calm s
    · exact add_nonneg (mul_nonneg (C.chance_pos k).le (sub_nonneg.2 (hcalm s hc)))
        (Finset.sum_nonneg fun v hv => mul_nonneg (C.chance_pos v).le (sub_nonneg.2 (hV s v hv)))
    · have := (hpaid s hc).2
      nlinarith
  have hsd : ∀ s, ∑ v ∈ V, C.chance v * (C.welfare l' s v - C.welfare l s v) =
      ∑ v ∈ V, C.chance v * C.welfare l' s v - ∑ v ∈ V, C.chance v * C.welfare l s v := fun s => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => mul_sub _ _ _
  refine superior_of_exchange (G := insert k V) (fun q => q.1) (lev C l)
    (fun s b hb => hout s b (fun h => hb (Finset.mem_insert_of_mem h)) fun h => hb (h ▸ Finset.mem_insert_self k V))
    (fun φ _ => le_rfl) ?_ ?_ (Or.inl ?_)
  · rintro ⟨s, a⟩ ha ⟨s', b⟩ hb (hss : s = s') (h1 : C.welfare l s a < C.welfare l' s a) (h2 : C.welfare l' s' b < C.welfare l s' b)
    subst hss
    have hb' := (Finset.mem_product.1 hb).2
    have ha' := (Finset.mem_product.1 ha).2
    rcases Finset.mem_insert.1 hb' with rfl | hbV
    · by_cases hc : calm s
      · exact absurd (hcalm s hc) (not_le.2 h2)
      · rcases Finset.mem_insert.1 ha' with rfl | haV
        · exact absurd h1 (not_lt.2 h2.le)
        · exact (hpaid s hc).1 a haV h1
    · exact absurd (hV s b hbV) (not_le.2 h2)
  · intro s
    rw [hsplit s l, hsplit s l']
    refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    have h1 := hdiff s; rw [hsd s] at h1; linarith
  · obtain ⟨s, hc, b, hb, hlt⟩ := hs
    refine ⟨s, ?_⟩
    rw [hsplit s l, hsplit s l']
    refine mul_lt_mul_of_pos_left ?_ (C.prob_pos s)
    rcases hb with hb | rfl
    · have h1 := mul_le_mul_of_nonneg_left (hcalm s hc) (C.chance_pos k).le
      have h2 : ∑ v ∈ V, C.chance v * C.welfare l s v < ∑ v ∈ V, C.chance v * C.welfare l' s v :=
        Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (hV s v hv) (C.chance_pos v).le)
          ⟨b, hb, mul_lt_mul_of_pos_left hlt (C.chance_pos b)⟩
      linarith
    · have h1 := mul_lt_mul_of_pos_left hlt (C.chance_pos b)
      have h2 : ∑ v ∈ V, C.chance v * C.welfare l s v ≤ ∑ v ∈ V, C.chance v * C.welfare l' s v :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hV s v hv) (C.chance_pos v).le
      linarith

section Priced

open Corporations

theorem priced_expect {b : W.Being} {w c k : ℝ} {r : C.State → ℝ} (hU : ∀ s, C.welfare l s b = w + r s)
    (hL : ∀ s, C.welfare l' s b = w + max (r s) (-c) - k)
    (hk : k * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * shortfall c (r s)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    C.expect φ l b ≤ C.expect φ l' b := by
  rcases C.states.eq_empty_or_nonempty with he | hne
  · simp [Contract.expect, he]
  have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  set K := (∑ s ∈ C.states, C.prob s * shortfall c (r s)) / ∑ s ∈ C.states, C.prob s with hK
  have hKk : k ≤ K := by rw [hK, le_div_iff₀ hP]; exact hk
  have hK0 : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (shortfall_nonneg _ _)) hP.le
  have hfair : K * ∑ s ∈ C.states, C.prob s = ∑ s ∈ C.states, C.prob s * shortfall c (r s) := by
    rw [hK]; field_simp
  have h := priced_every_chooser (S := C.states) (π := C.prob) (fun s _ => (C.prob_pos s).le) hφ (w := w) hK0 hfair
  unfold Contract.expect
  simp only [hU, hL]
  exact h.trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (C.prob_pos s).le)

theorem priced_prefers {I : Finset W.Being} {w c k : ℝ} {r : C.State → ℝ} (hU : ∀ s, ∀ b ∈ I, C.welfare l s b = w + r s)
    (hL : ∀ s, ∀ b ∈ I, C.welfare l' s b = w + max (r s) (-c) - k)
    (hk : k * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * shortfall c (r s))
    (hout : ∀ s b, b ∉ I → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  prefers_of_expect fun φ hφ b => by
    by_cases hb : b ∈ I
    · exact priced_expect (fun s => hU s b hb) (fun s => hL s b hb) hk hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.prob_pos s).le

open Classical in

theorem priced_prefers_iff {I : Finset W.Being} (hI : I.Nonempty) {w c k : ℝ} {r : C.State → ℝ}
    (hU : ∀ s, ∀ b ∈ I, C.welfare l s b = w + r s) (hL : ∀ s, ∀ b ∈ I, C.welfare l' s b = w + max (r s) (-c) - k)
    (hout : ∀ s b, b ∉ I → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l' l ↔ k * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * shortfall c (r s) := by
  refine ⟨fun h => ?_, fun h => priced_prefers hU hL h fun s b hb => (hout s b hb).le⟩
  obtain ⟨T, hT⟩ := ((Filter.eventually_ge_atTop (I.sup W.gen)).and h).exists
  have h1 := hT.2 id chooser_id
  have hbT : ∀ b ∈ I, W.gen b ≤ T := fun b hb => (Finset.le_sup hb).trans hT.1
  have e1 := value_split (C := C) (G := I) hbT id (C.welfare l)
  have e2 := value_split (C := C) (G := I) hbT id (C.welfare l')
  have e3 : ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ I, C.prob s * C.chance b * id (C.welfare l' s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T with b ∉ I, C.prob s * C.chance b * id (C.welfare l s b) :=
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by rw [hout s b (Finset.mem_filter.1 hb).2]
  have h2 : valueP C T id (C.welfare l) ≤ valueP C T id (C.welfare l') := h1
  rw [e1, e2, e3] at h2
  have h3 : ∑ i ∈ posG C I, wtP C i * (C.welfare l i.1 i.2) ≤ ∑ i ∈ posG C I, wtP C i * (C.welfare l' i.1 i.2) :=
    le_of_add_le_add_right h2
  have h4 : ∑ i ∈ posG C I, wtP C i * (C.welfare l' i.1 i.2) - ∑ i ∈ posG C I, wtP C i * (C.welfare l i.1 i.2) =
      (∑ b ∈ I, C.chance b) * (∑ s ∈ C.states, C.prob s * shortfall c (r s) - k * ∑ s ∈ C.states, C.prob s) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_product_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum (a := k), ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [wtP]
    rw [hU s b hb, hL s b hb, max_eq_add_shortfall]
    ring
  have hpos : 0 < ∑ b ∈ I, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) hI
  have h5 : 0 ≤ (∑ b ∈ I, C.chance b) * (∑ s ∈ C.states, C.prob s * shortfall c (r s) - k * ∑ s ∈ C.states, C.prob s) := by
    rw [← h4]; linarith
  linarith [nonneg_of_mul_nonneg_right h5 hpos]

end Priced

theorem sure_expect {b : W.Being}
    (h : (∃ M, (∀ s, C.welfare l' s b = M) ∧ C.expWelfare l b ≤ C.expWelfare l' b) ∨ ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : C.expect φ l b ≤ C.expect φ l' b := by
  rcases h with ⟨M, hM, hle⟩ | h
  · rcases C.states.eq_empty_or_nonempty with he | hne
    · simp [Contract.expect, he]
    have hP : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
    have hJ := jensen_states (C := C) hφ.2 fun s => C.welfare l s b
    have e : C.expect φ l' b = Contract.mass C * φ M := by
      unfold Contract.expect Contract.mass; simp only [hM]; rw [Finset.sum_mul]
    rw [e]
    refine hJ.trans (mul_le_mul_of_nonneg_left (hφ.1 ?_) hP.le)
    rw [div_le_iff₀ hP]
    have e2 : C.expWelfare l' b = M * Contract.mass C := by
      unfold Contract.expWelfare Contract.mass; simp only [hM]; rw [← Finset.sum_mul, mul_comm]
    exact hle.trans_eq e2
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le

theorem sure_prefers
    (h : ∀ b, (∃ M, (∀ s, C.welfare l' s b = M) ∧ C.expWelfare l b ≤ C.expWelfare l' b) ∨
      ∀ s, C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  prefers_of_expect fun _ hφ b => sure_expect (h b) hφ

theorem sure_superior
    (h : ∀ b, (∃ M, (∀ s, C.welfare l' s b = M) ∧ C.expWelfare l b ≤ C.expWelfare l' b) ∨
      ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ b, C.expWelfare l b < C.expWelfare l' b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h := superior_of_expect (fun _ hφ b => sure_expect (h b) hφ) hs
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem sureLoss_case {w V c : W.Being → ℝ} (h : International.SureLoss C l l' w V c) (b : W.Being) :
    (∃ M, (∀ s, C.welfare l' s b = M) ∧ C.expWelfare l b ≤ C.expWelfare l' b) := by
  refine ⟨w b - c b, fun s => h.paid s b, (h.fair b).trans_eq ?_⟩
  exact Finset.sum_congr rfl fun s _ => by rw [h.paid]

theorem shield_case {k : W.Being} {V : Finset W.Being} {base : W.Being → ℝ} {h a : ℝ}
    (hD : Corporations.PartialVehicle C k V l' l base h a (fun _ => False)) (hbase : ∀ v ∈ V, base v = base k) (ha : 0 ≤ a) (hah : a ≤ h) :
    BareAnyTwo.Borne (C := C) (C.welfare l') (C.welfare l) ∧ C.Prefers l' l := by
  classical
  have hoth : ∀ s b, b ≠ k → b ∉ V → C.welfare l' s b = C.welfare l s b := fun s b h1 h2 => (hD.others s b (by simp [h1, h2])).symm
  have heq : ∀ b, b = k ∨ b ∈ V → C.chance b = C.chance k := fun b hb => hD.equal b (by simpa using hb)
  have hV : ∀ s v, v ∈ V → (C.bad s k ∧ C.welfare l' s v = base k - h + a ∧ C.welfare l s v = base k) ∨ C.welfare l' s v = C.welfare l s v :=
    fun s v hv => by
      by_cases hs : C.bad s k
      · exact Or.inl ⟨hs, by rw [(hD.shield_bad s hs).1 v hv, hbase v hv], by rw [(hD.pierced_paid s hs not_false).1 v hv, hbase v hv]⟩
      · exact Or.inr (by rw [(hD.shield_good s hs).1 v hv, (hD.pierced_quiet s (Or.inl hs)).1 v hv])
  have hk : ∀ s, (C.bad s k ∧ C.welfare l' s k = base k - V.card * a ∧ C.welfare l s k = base k - V.card * h) ∨
      C.welfare l' s k = C.welfare l s k := fun s => by
    by_cases hs : C.bad s k
    · exact Or.inl ⟨hs, (hD.shield_bad s hs).2, (hD.pierced_paid s hs not_false).2⟩
    · exact Or.inr (by rw [(hD.shield_good s hs).2, (hD.pierced_quiet s (Or.inl hs)).2])
  have hB : BareAnyTwo.Borne (C := C) (C.welfare l') (C.welfare l) := by
    intro s b s' b' h1 h2
    have hbk : b = k := by
      by_contra hb
      by_cases hv : b ∈ V
      · rcases hV s b hv with ⟨_, e1, e2⟩ | e <;> linarith
      · exact h1.ne' (hoth s b hb hv)
    have hbV : b' ∈ V := by
      by_contra hv
      by_cases hb : b' = k
      · subst hb
        have := mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg (α := ℝ) V.card)
        rcases hk s' with ⟨_, e1, e2⟩ | e <;> linarith
      · exact h2.ne (hoth s' b' hb hv)
    subst hbk
    have hn : (1 : ℝ) ≤ V.card := by exact_mod_cast Finset.card_pos.2 ⟨b', hbV⟩
    rcases hk s with ⟨_, e1, e2⟩ | e
    · rcases hV s' b' hbV with ⟨_, f1, f2⟩ | f
      · rw [e1, e2, f1, f2]
        have hh : 0 ≤ h := ha.trans hah
        constructor <;> nlinarith
      · linarith
    · linarith
  refine ⟨hB, (BareAnyTwo.prefers_iff_net (S := insert k V) (fun s b hb => by
    rw [Finset.mem_insert, not_or] at hb; exact hoth s b hb.1 hb.2) hB).2 ?_⟩
  unfold BareAnyTwo.net
  rw [Finset.sum_product]
  refine Finset.sum_nonneg fun s _ => ?_
  have e : ∀ b ∈ insert k V, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) =
      C.prob s * C.chance k * (C.welfare l' s b - C.welfare l s b) := fun b hb => by rw [heq b (Finset.mem_insert.1 hb)]
  dsimp only
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos k)).le (le_of_eq ?_)
  rw [Finset.sum_insert hD.controller_not_victim]
  by_cases hs : C.bad s k
  · rw [(hD.shield_bad s hs).2, (hD.pierced_paid s hs not_false).2, Finset.sum_congr rfl fun v hv => by
      rw [(hD.shield_bad s hs).1 v hv, (hD.pierced_paid s hs not_false).1 v hv], Finset.sum_congr rfl fun v _ =>
        (show base v - h + a - base v = a - h by ring), Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [(hD.shield_good s hs).2, (hD.pierced_quiet s (Or.inl hs)).2, Finset.sum_congr rfl fun v hv => by
      rw [(hD.shield_good s hs).1 v hv, (hD.pierced_quiet s (Or.inl hs)).1 v hv, sub_self], Finset.sum_const_zero]
    ring

theorem leveled_superior {m : C.State → ℝ} (hI : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hm : ∀ s, ∑ b ∈ G, C.chance b * C.welfare l s b ≤ m s * ∑ b ∈ G, C.chance b)
    (hs : ∃ s, ∃ b ∈ G, C.welfare l s b ≠ m s) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have hlev : ∀ i ∈ posG C G, lev C l' i = m i.1 := fun i hi => hI i.1 i.2 (Finset.mem_product.1 hi).2
  have hsum : ∀ s, ∑ i ∈ posG C G with i.1 = s, wtP C i * lev C l i ≤ ∑ i ∈ posG C G with i.1 = s, wtP C i * lev C l' i := fun s => by
    rw [sum_state (C := C) (G := G) s fun q => wtP C q * lev C l q, sum_state (C := C) (G := G) s fun q => wtP C q * lev C l' q]
    have h1 := mul_le_mul_of_nonneg_left (hm s) (C.prob_pos s).le
    have h2 : ∑ b ∈ G, wtP C (s, b) * lev C l' (s, b) = C.prob s * (m s * ∑ b ∈ G, C.chance b) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by dsimp only [wtP, lev]; rw [hI s b hb]; ring
    rw [h2]
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by dsimp only [wtP, lev]; ring
  refine superior_of_exchange (fun q => q.1) (lev C l) hout (fun φ _ => le_rfl) ?_ hsum ?_
  · intro i hi j hj (hij : i.1 = j.1) h1 h2
    rw [hlev i hi] at h1 ⊢; rw [hlev j hj] at h2 ⊢; rw [hij] at h1 ⊢
    exact ⟨h1.le, h2.le⟩
  · obtain ⟨s, b, hb, hne⟩ := hs
    by_cases hlow : ∃ a ∈ G, C.welfare l s a < m s
    · obtain ⟨a, ha, hlt⟩ := hlow
      refine Or.inr ⟨(s, a), Finset.mem_product.2 ⟨C.mem_states s, ha⟩, ?_, fun j hj hjs _ => ?_⟩
      · rw [hlev _ (Finset.mem_product.2 ⟨C.mem_states s, ha⟩)]; exact hlt
      · rw [hlev j hj, show j.1 = s from hjs]; exact hlt
    · exfalso
      push Not at hlow
      have : m s * ∑ b ∈ G, C.chance b < ∑ b ∈ G, C.chance b * C.welfare l s b := by
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum (fun a ha => ?_) ⟨b, hb, ?_⟩
        · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hlow a ha) (C.chance_pos a).le
        · rw [mul_comm]; exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (hlow b hb) (Ne.symm hne)) (C.chance_pos b)
      exact absurd (hm s) (not_le.2 this)

theorem insolvencyRace_case {m : C.State → ℝ} {w0 : ℝ} (h : Insolvency.Race C G l l' m w0) (hw : 0 ≤ w0) (s : C.State) :
    ∑ b ∈ G, C.chance b * C.welfare l s b ≤ m s * ∑ b ∈ G, C.chance b := by
  rw [Finset.sum_congr rfl fun b hb => by rw [h.chance b hb], ← Finset.mul_sum,
    Finset.sum_congr rfl fun b hb => h.chance b hb, Finset.sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (h.race_le s) hw]

theorem waste_superior [DecidableEq W.Being] {base : W.Being → ℝ} {v w0 : ℝ} {win : C.State → W.Being} {e : C.State → W.Being → ℝ}
    (hw0 : ∀ b ∈ G, C.chance b = w0) (hwin : ∀ s, win s ∈ G)
    (hrace : ∀ s, ∀ b ∈ G, C.welfare l s b = base b + (if b = win s then v else 0) - e s b)
    (hshare : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b + v / G.card)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (he : ∀ s, ∀ b ∈ G, 0 ≤ e s b) (hw : ∃ s, ∃ b ∈ G, 0 < e s b)
    (ho : ∀ a ∈ G, ∀ b ∈ G, mean C l a < base a + v / G.card → base b + v / G.card < mean C l b →
      mean C l a ≤ base b + v / G.card ∧ base a + v / G.card ≤ mean C l b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s0, b0, hb0, hpos⟩ := hw
  have hst : C.states.Nonempty := ⟨s0, C.mem_states s0⟩
  have hw0p : 0 < w0 := hw0 b0 hb0 ▸ C.chance_pos b0
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 ⟨b0, hb0⟩
  have hmass : 0 < Contract.mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hst
  have hstate : ∀ s, ∑ b ∈ G, C.welfare l s b = ∑ b ∈ G, base b + v - ∑ b ∈ G, e s b := fun s => by
    rw [Finset.sum_congr rfl (hrace s), Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' G (win s),
      ite_eq_left (hwin s)]
  have key : ∑ b ∈ G, C.chance b * mean C l b < ∑ b ∈ G, C.chance b * (base b + v / G.card) := by
    have h1 : ∑ b ∈ G, C.chance b * (base b + v / G.card) = w0 * (∑ b ∈ G, base b + v) := by
      rw [Finset.sum_congr rfl fun b hb => by rw [hw0 b hb], ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
      field_simp
    have h2 : (∑ b ∈ G, C.chance b * mean C l b) * Contract.mass C =
        w0 * ∑ s ∈ C.states, C.prob s * (∑ b ∈ G, base b + v - ∑ b ∈ G, e s b) := by
      rw [Finset.sum_congr rfl fun b hb => by rw [hw0 b hb], ← Finset.mul_sum, mul_assoc, Finset.sum_mul]
      congr 1
      have : ∀ b ∈ G, mean C l b * Contract.mass C = C.expWelfare l b := fun b _ => by
        unfold mean; field_simp
      rw [Finset.sum_congr rfl this]
      unfold Contract.expWelfare
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, hstate s]
    have h3 : ∑ s ∈ C.states, C.prob s * (∑ b ∈ G, base b + v - ∑ b ∈ G, e s b) <
        Contract.mass C * (∑ b ∈ G, base b + v) := by
      unfold Contract.mass
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (by linarith [Finset.sum_nonneg (he s)]) (C.prob_pos s).le)
        ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
      linarith [Finset.sum_pos' (he s0) ⟨b0, hb0, hpos⟩]
    rw [h1]
    refine lt_of_mul_lt_mul_right (a := Contract.mass C) ?_ hmass.le
    rw [h2, mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith [mul_comm (Contract.mass C) (∑ b ∈ G, base b + v)]) hw0p
  exact insured_superior hst hshare hout ho key.le (Or.inl key)

section Numbers

open SmallTable

noncomputable def wP : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  if b = 1 then (if l then 5 else if s = 2 then 5 else 1)
  else if b = 0 then (if l then (if s = 1 then 1 else 5) else 5) else 5

theorem numbers : (mk wP).Superior true false ∧ ¬ (mk wP).Justified false ∧ wP true 1 0 < wP true 0 0 := by
  have h := pierce_superior (C := mk wP) (l := false) (l' := true) (k := (0 : Fin 5)) (V := {(1 : Fin 5)})
    (calm := fun s => s ≠ (1 : Fin 3))
    (fun s b hb hb' => by
      have h1 : b ≠ (1 : Fin 5) := fun h => hb (Finset.mem_singleton.2 h)
      show wP false s b ≤ wP true s b
      simp [wP, h1, hb'])
    (fun s v hv => by
      rw [Finset.mem_singleton.1 hv]
      show wP false s 1 ≤ wP true s 1
      simp only [wP]; norm_num; split_ifs <;> norm_num)
    (fun s hs => by
      show wP false s 0 ≤ wP true s 0
      simp [wP, hs])
    (fun s hs => by
      obtain rfl : s = 1 := not_not.1 hs
      refine ⟨fun v hv _ => ?_, ?_⟩
      · rw [Finset.mem_singleton.1 hv]
        show wP false 1 1 ≤ wP true 1 0 ∧ wP true 1 1 ≤ wP false 1 0
        norm_num [wP]
      · rw [Finset.sum_singleton]
        show (1 : ℝ) * (wP false 1 0 - wP true 1 0) ≤ 1 * (wP true 1 1 - wP false 1 1)
        norm_num [wP])
    (by decide)
    ⟨(0 : Fin 3), by decide, (1 : Fin 5), Or.inl (Finset.mem_singleton.2 rfl), by
      show wP false 0 1 < wP true 0 1
      norm_num [wP]⟩
  exact ⟨h.1, h.2 trivial, by norm_num [wP]⟩

end Numbers

end Lex.BareCivilCases
