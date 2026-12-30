import Lex.BareCourtCases
import Lex.Evidence
import Lex.CourtsChain
import Lex.APGRows

namespace Lex.BareSanctions

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts BareCourtCases

variable {W : World} {C : Contract W} {l l' : C.Law}

section Point

variable {V Q : Finset W.Being} {w h : W.Being → ℝ} {wA x y : ℝ} {H H' A B : W.Being → C.State → Prop}

open Classical in
theorem own_harm {i : W.Being} (h1 : ∀ s, C.welfare l s i = w i - if H i s then h i else 0)
    (h2 : ∀ s, C.welfare l' s i = w i - if H' i s then h i else 0) :
    own C (C.welfare l') (C.welfare l) i = h i * (pr C (H i) - pr C (H' i)) := by
  unfold own pr
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h1, h2]
  split_ifs <;> ring

open Classical in
theorem own_pen {j : W.Being} (h1 : ∀ s, C.welfare l s j = wA - if A j s then y else 0)
    (h2 : ∀ s, C.welfare l' s j = wA - if B j s then x else 0) :
    own C (C.welfare l') (C.welfare l) j = y * pr C (A j) - x * pr C (B j) := by
  unfold own pr
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h1, h2]
  split_ifs <;> ring

open Classical in

theorem net_point (hd : Disjoint V Q)
    (hV : ∀ i ∈ V, ∀ s, C.welfare l s i = w i - if H i s then h i else 0)
    (hV' : ∀ i ∈ V, ∀ s, C.welfare l' s i = w i - if H' i s then h i else 0)
    (hQ : ∀ j ∈ Q, ∀ s, C.welfare l s j = wA - if A j s then y else 0)
    (hQ' : ∀ j ∈ Q, ∀ s, C.welfare l' s j = wA - if B j s then x else 0) :
    net C (V.disjUnion Q hd) (C.welfare l') (C.welfare l) =
      ∑ j ∈ Q, C.chance j * (y * pr C (A j) - x * pr C (B j)) -
        ∑ i ∈ V, C.chance i * h i * (pr C (H' i) - pr C (H i)) := by
  rw [net_eq_sum, Finset.sum_disjUnion, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [own_pen (hQ j hj) (hQ' j hj)]
  · exact Finset.sum_congr rfl fun i hi => by rw [own_harm (hV i hi) (hV' i hi)]; ring

open Classical in

theorem lighter_iff (hd : Disjoint V Q) (hx : 0 ≤ x) (hxy : x ≤ y) (hh : ∀ i ∈ V, 0 ≤ h i)
    (hV : ∀ i ∈ V, ∀ s, C.welfare l s i = w i - if H i s then h i else 0)
    (hV' : ∀ i ∈ V, ∀ s, C.welfare l' s i = w i - if H' i s then h i else 0)
    (hQ : ∀ j ∈ Q, ∀ s, C.welfare l s j = wA - if A j s then y else 0)
    (hQ' : ∀ j ∈ Q, ∀ s, C.welfare l' s j = wA - if B j s then x else 0)
    (ho : ∀ s b, b ∉ V → b ∉ Q → C.welfare l' s b = C.welfare l s b)
    (hdet : ∀ i ∈ V, pr C (H i) ≤ pr C (H' i)) (hstand : ∀ i ∈ V, wA - x ≤ w i - h i ∧ wA ≤ w i) :
    C.Prefers l' l ↔ ∑ i ∈ V, C.chance i * h i * (pr C (H' i) - pr C (H i)) ≤
      ∑ j ∈ Q, C.chance j * (y * pr C (A j) - x * pr C (B j)) := by
  rw [prefers_iff_of_moves (S := V.disjUnion Q hd) (lo := wA - x) (hi := wA) (fun s b hb => ?_) (by linarith)
    (fun b hb => ?_), net_point hd hV hV' hQ hQ', sub_nonneg]
  · rw [Finset.mem_disjUnion, not_or] at hb; exact ho s b hb.1 hb.2
  · rcases Finset.mem_disjUnion.1 hb with hb | hb
    · refine Or.inr ⟨w b - h b, w b, by linarith [hh b hb], fun s => ?_,
        Or.inr ⟨(hstand b hb).1, (hstand b hb).2, ?_⟩⟩
      · rw [hV b hb, hV' b hb]; constructor <;> split_ifs <;> simp
      · rw [own_harm (hV b hb) (hV' b hb)]
        exact mul_nonpos_of_nonneg_of_nonpos (hh b hb) (by linarith [hdet b hb])
    · refine Or.inl fun s => ?_
      rw [hQ b hb, hQ' b hb]
      constructor <;> intro h' <;> split_ifs at h' ⊢ <;> first | (exfalso; linarith) | constructor <;> linarith

open Classical in

theorem heavier_not_justified (hd : Disjoint V Q) (hx : 0 ≤ x) (hxy : x ≤ y) (hh : ∀ i ∈ V, 0 ≤ h i)
    (hV : ∀ i ∈ V, ∀ s, C.welfare l s i = w i - if H i s then h i else 0)
    (hV' : ∀ i ∈ V, ∀ s, C.welfare l' s i = w i - if H' i s then h i else 0)
    (hQ : ∀ j ∈ Q, ∀ s, C.welfare l s j = wA - if A j s then y else 0)
    (hQ' : ∀ j ∈ Q, ∀ s, C.welfare l' s j = wA - if B j s then x else 0)
    (ho : ∀ s b, b ∉ V → b ∉ Q → C.welfare l' s b = C.welfare l s b)
    (hdet : ∀ i ∈ V, pr C (H i) ≤ pr C (H' i)) (hstand : ∀ i ∈ V, wA - x ≤ w i - h i ∧ wA ≤ w i)
    (hlt : ∑ i ∈ V, C.chance i * h i * (pr C (H' i) - pr C (H i)) <
      ∑ j ∈ Q, C.chance j * (y * pr C (A j) - x * pr C (B j))) (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  have ho' : ∀ s b, b ∉ V.disjUnion Q hd → C.welfare l' s b = C.welfare l s b := fun s b hb => by
    rw [Finset.mem_disjUnion, not_or] at hb; exact ho s b hb.1 hb.2
  refine not_justified_of_superior hf ⟨(lighter_iff hd hx hxy hh hV hV' hQ hQ' ho hdet hstand).2 hlt.le, id, chooser_id, ?_⟩
  filter_upwards [value_id_sub ho'] with T hT
  rw [net_point hd hV hV' hQ hQ'] at hT
  linarith

open Classical in

theorem rule_iff (hd : Disjoint V Q) (hy : 0 ≤ y) (hh : ∀ i ∈ V, 0 ≤ h i)
    (hV : ∀ i ∈ V, ∀ s, C.welfare l s i = w i - if H i s then h i else 0)
    (hV' : ∀ i ∈ V, ∀ s, C.welfare l' s i = w i - if H' i s then h i else 0)
    (hQ : ∀ j ∈ Q, ∀ s, C.welfare l s j = wA) (hQ' : ∀ j ∈ Q, ∀ s, C.welfare l' s j = wA - if B j s then y else 0)
    (ho : ∀ s b, b ∉ V → b ∉ Q → C.welfare l' s b = C.welfare l s b)
    (hdet : ∀ i ∈ V, pr C (H' i) ≤ pr C (H i)) (hstand : ∀ i ∈ V, w i - h i ≤ wA - y ∧ w i ≤ wA) :
    C.Prefers l' l ↔ ∑ j ∈ Q, C.chance j * (y * pr C (B j)) ≤
      ∑ i ∈ V, C.chance i * h i * (pr C (H i) - pr C (H' i)) := by
  have hnet := net_point (l := l) (l' := l') (wA := wA) (x := y) (y := 0) (A := fun _ _ => False) (B := B) hd hV hV'
    (fun j hj s => by rw [hQ j hj, ite_eq_right not_false, sub_zero]) hQ'
  rw [prefers_iff_of_moves (S := V.disjUnion Q hd) (lo := wA - y) (hi := wA) (fun s b hb => ?_) (by linarith)
    (fun b hb => ?_), hnet]
  · rw [← sub_nonneg (b := ∑ j ∈ Q, _)]
    have e : ∑ j ∈ Q, C.chance j * (0 * pr C (fun _ => False) - y * pr C (B j)) -
        ∑ i ∈ V, C.chance i * h i * (pr C (H' i) - pr C (H i)) =
        ∑ i ∈ V, C.chance i * h i * (pr C (H i) - pr C (H' i)) - ∑ j ∈ Q, C.chance j * (y * pr C (B j)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
  · rw [Finset.mem_disjUnion, not_or] at hb; exact ho s b hb.1 hb.2
  · rcases Finset.mem_disjUnion.1 hb with hb | hb
    · refine Or.inr ⟨w b - h b, w b, by linarith [hh b hb], fun s => ?_,
        Or.inl ⟨(hstand b hb).1, (hstand b hb).2, ?_⟩⟩
      · rw [hV b hb, hV' b hb]; constructor <;> split_ifs <;> simp
      · rw [own_harm (hV b hb) (hV' b hb)]
        exact mul_nonneg (hh b hb) (by linarith [hdet b hb])
    · refine Or.inl fun s => ?_
      rw [hQ b hb, hQ' b hb]
      constructor <;> intro h' <;> split_ifs at h' ⊢ <;> first | (exfalso; linarith) | constructor <;> linarith

end Point

theorem idle_not_justified (hf : l' ∈ C.feasible) (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (h' : ∃ s b, C.welfare l s b < C.welfare l' s b) : ¬ C.Justified l := excess_not_justified hf h h'

theorem idle_avg {cap : W.Being → Prop} (hf : l' ∈ C.feasible) (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b)
    (h' : ∃ s b, C.welfare l s b < C.welfare l' s b) : ¬ APCommonFactor.JustifiedF C cap (APCommonFactor.kG C) l := fun hj =>
  hj.2 _ hf (APGRows.superiorG_of_le_lt cap h h')

theorem least_sufficient {l₀ : C.Law} (h0 : l₀ ∈ C.feasible)
    (hm : ∀ k ∈ C.feasible, k = l₀ ∨ ((∀ s b, C.welfare k s b ≤ C.welfare l₀ s b) ∧ ∃ s b, C.welfare k s b < C.welfare l₀ s b) ∨
      ∃ S : Finset W.Being, (∀ s b, b ∉ S → C.welfare k s b = C.welfare l₀ s b) ∧
        net C S (C.welfare k) (C.welfare l₀) < 0) :
    C.Justified l₀ ∧ ∀ k ∈ C.feasible, (∀ s b, C.welfare k s b ≤ C.welfare l₀ s b) →
      (∃ s b, C.welfare k s b < C.welfare l₀ s b) → ¬ C.Justified k := by
  refine ⟨⟨h0, fun k hk hs => ?_⟩, fun k _ h h' => idle_not_justified h0 h h'⟩
  rcases hm k hk with rfl | ⟨h, -⟩ | ⟨S, ho, hn⟩
  · exact superior_irrefl _ hs
  · exact not_superior_of_le h hs
  · exact not_superior_of_net_neg ho hn hs

theorem unannounced_not_justified {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} (hr : S.Retroactive l) : ¬ C.Justified l := fun hj => by
  obtain ⟨out, hout⟩ := hC.outcome
  have e : ∀ s b, C.welfare (S.prosp l) s b = C.welfare l s b + (S.sanction l s b - min (S.sanction l s b) (S.prescribed l s b)) :=
    fun s b => by rw [hout, hout, S.sanction_prosp, DueProcess.deters_nothing hA l]; ring
  obtain ⟨s, b, hlt⟩ := hr
  refine excess_not_justified (l' := S.prosp l) (S.prosp_feasible l hj.1) (fun s b => ?_) ⟨s, b, ?_⟩ hj
  · rw [e]; linarith [min_le_left (S.sanction l s b) (S.prescribed l s b)]
  · rw [e, min_eq_right hlt.le]; linarith

theorem transfer_superior (R : Courts.Transfer C l l') (hp : R.Progressive)
    (hlt : 0 < net C (R.parties.disjUnion R.payers R.disjoint) (C.welfare l') (C.welfare l)) : C.Superior l' l := by
  refine superior_of_moves (lo := R.t) (hi := R.t) (fun s x hx => ?_) le_rfl (fun x hx => Or.inl fun s => ?_) hlt
  · rw [Finset.mem_disjUnion, not_or] at hx; exact (R.other s x hx.1 hx.2).ge
  · rcases Finset.mem_disjUnion.1 hx with hx | hx
    · have h1 := R.party_le s x hx
      have h2 := R.fee_nonneg s x
      have h3 := R.party_l' s x hx
      exact ⟨fun _ => ⟨by linarith, h1⟩, fun h => by linarith⟩
    · have h1 := hp s x hx
      have h2 := R.tax_nonneg s x
      have h3 := R.payer_l' s x hx
      exact ⟨fun h => by linarith, fun _ => ⟨h1, by linarith⟩⟩

open Classical in

theorem verdicts_superior (V : DueProcess.Verdicts C l l') (h1 : V.wA ≤ V.wV) (h2 : V.wA - V.pen ≤ V.wV - V.harm)
    (hc : pr C V.conv' ≤ pr C V.conv)
    (hlt : C.chance V.victim * V.harm * (pr C (fun s => V.off' s ∧ ¬ V.conv' s) - pr C fun s => V.off s ∧ ¬ V.conv s) <
      C.chance V.accused * V.pen * (pr C V.conv - pr C V.conv')) : C.Superior l' l := by
  have hd : Disjoint ({V.accused} : Finset W.Being) {V.victim} := by simpa using V.ne
  have e1 := own_harm (C := C) (l := l) (l' := l') (i := V.accused) (w := fun _ => V.wA) (h := fun _ => V.pen)
    (H := fun _ => V.conv) (H' := fun _ => V.conv') (fun s => by rw [V.acc]) (fun s => by rw [V.acc'])
  have e2 := own_harm (C := C) (l := l) (l' := l') (i := V.victim) (w := fun _ => V.wV) (h := fun _ => V.harm)
    (H := fun _ s => V.off s ∧ ¬ V.conv s) (H' := fun _ s => V.off' s ∧ ¬ V.conv' s)
    (fun s => by rw [V.vic]; congr) (fun s => by rw [V.vic']; congr)
  have hnet : net C (({V.accused} : Finset W.Being).disjUnion {V.victim} hd) (C.welfare l') (C.welfare l) =
      C.chance V.accused * (V.pen * (pr C V.conv - pr C V.conv')) + C.chance V.victim *
        (V.harm * (pr C (fun s => V.off s ∧ ¬ V.conv s) - pr C fun s => V.off' s ∧ ¬ V.conv' s)) := by
    rw [net_eq_sum, Finset.sum_disjUnion, Finset.sum_singleton, Finset.sum_singleton, e1, e2]
  by_cases hs : 0 ≤ pr C (fun s => V.off' s ∧ ¬ V.conv' s) - pr C fun s => V.off s ∧ ¬ V.conv s
  · refine superior_of_moves (S := ({V.accused} : Finset W.Being).disjUnion {V.victim} hd) (lo := V.wA - V.pen)
      (hi := V.wA) (fun s x hx => ?_) (by linarith [V.pen_pos]) (fun x hx => ?_) (by rw [hnet]; nlinarith)
    · rw [Finset.mem_disjUnion, not_or, Finset.mem_singleton, Finset.mem_singleton] at hx
      exact (V.other s x hx.1 hx.2).ge
    · rcases Finset.mem_disjUnion.1 hx with hx | hx <;> rw [Finset.mem_singleton.1 hx]
      · refine Or.inr ⟨V.wA - V.pen, V.wA, by linarith [V.pen_pos], fun s => ?_, Or.inl ⟨le_rfl, le_rfl, ?_⟩⟩
        · rw [V.acc, V.acc']; constructor <;> split_ifs <;> simp
        · rw [e1]; exact mul_nonneg V.pen_pos.le (by linarith)
      · refine Or.inr ⟨V.wV - V.harm, V.wV, by linarith [V.harm_pos], fun s => ?_, Or.inr ⟨h2, h1, ?_⟩⟩
        · rw [V.vic, V.vic']; constructor <;> split_ifs <;> simp
        · rw [e2]; exact mul_nonpos_of_nonneg_of_nonpos V.harm_pos.le (by linarith)
  · have hp := V.pen_pos
    have hq := V.harm_pos
    refine superior_of_moves (S := ({V.accused} : Finset W.Being).disjUnion {V.victim} hd) (lo := max V.wA V.wV)
      (hi := max V.wA V.wV) (fun s x hx => ?_) le_rfl (fun x hx => ?_) ?_
    · rw [Finset.mem_disjUnion, not_or, Finset.mem_singleton, Finset.mem_singleton] at hx
      exact (V.other s x hx.1 hx.2).ge
    · rcases Finset.mem_disjUnion.1 hx with hx | hx <;> rw [Finset.mem_singleton.1 hx]
      · refine Or.inr ⟨V.wA - V.pen, V.wA, by linarith, fun s => ?_,
          Or.inl ⟨by linarith [le_max_left V.wA V.wV], le_max_left _ _, ?_⟩⟩
        · rw [V.acc, V.acc']; constructor <;> split_ifs <;> simp
        · rw [e1]; exact mul_nonneg hp.le (by linarith)
      · refine Or.inr ⟨V.wV - V.harm, V.wV, by linarith, fun s => ?_,
          Or.inl ⟨by linarith [le_max_right V.wA V.wV], le_max_right _ _, ?_⟩⟩
        · rw [V.vic, V.vic']; constructor <;> split_ifs <;> simp
        · rw [e2]; exact mul_nonneg hq.le (by linarith)
    · rw [hnet]
      have a1 := mul_nonneg (C.chance_pos V.accused).le (mul_nonneg hp.le (sub_nonneg.2 hc))
      have a2 := mul_pos (C.chance_pos V.victim) (mul_pos hq (neg_pos.2 (not_le.1 hs)))
      nlinarith

theorem burden_old (B : Evidence.Burden C) (hlt : pr C B.claim < pr C fun s => ¬ B.claim s) :
    C.Superior B.onClaimant B.onDefendant := by
  classical
  have hk := B.k_pos
  refine burden_superior (cl := B.claimant) (df := B.defendant) (V := B.claim) (kA := B.k) (kD := B.k) B.ne.symm
    (fun s x h1 h2 => (B.other s x h2 h1).ge) (fun s => ?_) (fun s => ?_) (lo := B.w - B.k) (hi := B.w) (by linarith)
    (Or.inl fun s => ?_) (Or.inl fun s => ?_) ?_
  · rw [B.welC_cl, B.welD_cl]
  · rw [B.welC_df, B.welD_df]; ring
  · rw [B.welC_df, B.welD_df]
    constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (exfalso; linarith) | constructor <;> linarith
  · rw [B.welC_cl, B.welD_cl]
    constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (exfalso; linarith) | constructor <;> linarith
  · rw [B.chance_eq]
    exact mul_lt_mul_of_pos_left hlt (mul_pos (C.chance_pos _) hk)

theorem ladder_justified_iff (Lad : Courts.Ladder C) (hp : Lad.Progressive) (hE : StrictAnti Lad.E) (hV : 0 < Lad.stake)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔
      ∀ m ≤ Lad.K, n < m → (Lad.E n - Lad.E m) * Lad.stake < ((m : ℝ) - n) * Lad.perRung := by
  classical
  have key : ∀ m k (hmk : m ≤ k) (hk : k ≤ Lad.K), net C (Lad.parties.disjUnion Lad.payers Lad.disjoint)
      (C.welfare (Lad.lay k)) (C.welfare (Lad.lay m)) = (Lad.E m - Lad.E k) * Lad.stake - ((k : ℝ) - m) * Lad.perRung :=
    fun m k hmk hk => by
      rw [← Courts.Ladder.reform_gain (Lad := Lad) hmk hk, ← Courts.Ladder.reform_burden (Lad := Lad) hmk hk]
      exact reform_net (Lad.reform m k hmk hk)
  have hb : ∀ m k, m < k → k ≤ Lad.K → ¬ C.Superior (Lad.lay m) (Lad.lay k) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ N in atTop, C.value N φ (Lad.lay m) < C.value N φ (Lad.lay k) := fun m k hmk hk => by
    have hg : 0 < (Lad.reform m k hmk.le hk).gain := by
      rw [Courts.Ladder.reform_gain]; exact mul_pos (sub_pos.2 (hE hmk)) hV
    have hq := Courts.Ladder.reform_progressive hp hmk.le hk
    exact ⟨(Lad.reform m k hmk.le hk).not_superior_back hq hg, _, chooser_min Lad.t,
      ((Lad.reform m k hmk.le hk).eventually_value_min_sub hq).mono fun T hT => by
        have h2 : C.value T (fun x => min x Lad.t) (Lad.lay k) - C.value T (fun x => min x Lad.t) (Lad.lay m) = _ := hT
        linarith⟩
  have out : ∀ m k, m ≤ Lad.K → k ≤ Lad.K → ∀ s x, x ∉ Lad.parties.disjUnion Lad.payers Lad.disjoint →
      C.welfare (Lad.lay m) s x = C.welfare (Lad.lay k) s x := fun m k hm hk s x hx => by
    rw [Finset.mem_disjUnion, not_or] at hx
    rw [Lad.other m hm s x hx.1 hx.2, Lad.other k hk s x hx.1 hx.2]
  rw [layers_iff (S := Lad.parties.disjUnion Lad.payers Lad.disjoint) hn
    (fun k => ⟨Lad.only_lay k, fun ⟨m, hm, e⟩ => e ▸ Lad.feasible_lay m hm⟩) (fun m hm => out m n hm hn)
    (fun m hm hnm => ⟨⟨Lad.t, Lad.t, le_rfl, reform_moves (Lad.reform n m hnm.le hm)
      (Courts.Ladder.reform_progressive hp hnm.le hm) (Courts.Ladder.reform_lowers hE.antitone hnm.le hm)⟩,
      (hb n m hnm hm).2⟩) fun m hmn => (hb m n hmn hn).2]
  refine forall_congr' fun m => forall_congr' fun hm => forall_congr' fun hnm => ?_
  rw [key n m hnm.le hm, sub_neg]

end Lex.BareSanctions
