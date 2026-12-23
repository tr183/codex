import Lex.Assemble
import Lex.Axioms
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Corporations

open Contract (lot lot_mono lot_id_lt cut_le cut_lt_min jensen_pool share_le share_lt_min exists_lt_avg lot_comp_equiv
  gsum expect_eq_lot value_sub_eq_gsum prefers_of_gsum superior_of_gsum superior_of_expect' gsum_equal
  not_justified_of_superior ctrlPower power_le_ctrlPower cap_of_ctrlCap)

section Bridge

variable {W : World} {C : Contract W}

theorem prob_nonneg' : ∀ s ∈ C.states, 0 ≤ C.prob s := fun s _ => (C.prob_pos s).le

end Bridge

section WhyEntities

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

theorem pool_every_investor {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {x : ι → σ → ℝ} {j0 : ι} (hj0 : j0 ∈ J) (hid : ∀ j ∈ J, lot S π φ (x j) = lot S π φ (x j0)) :
    lot S π φ (x j0) ≤ lot S π φ (fun s => (∑ j ∈ J, x j s) / J.card) := by
  have hn : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.2 ⟨j0, hj0⟩
  have h := share_le hπ hφ (J := J) (x := x) (y := fun s => (∑ j ∈ J, x j s) / J.card) (fun s _ => le_rfl)
  rw [Finset.sum_congr rfl hid, Finset.sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h hn

theorem pool_every_investor_of_equiv {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {x : ι → σ → ℝ}
    {j0 : ι} (hj0 : j0 ∈ J)
    (hid : ∀ j ∈ J, ∃ e : σ ≃ σ, (∀ s, s ∈ S ↔ e s ∈ S) ∧ (∀ s, π (e s) = π s) ∧ x j = x j0 ∘ e)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    lot S π φ (x j0) ≤ lot S π φ (fun s => (∑ j ∈ J, x j s) / J.card) := by
  refine pool_every_investor hπ hφ hj0 fun j hj => ?_
  obtain ⟨e, hS, hπe, hx⟩ := hid j hj
  rw [hx]
  exact lot_comp_equiv e hS hπe φ (x j0)

theorem diversified_sure {ι : Type*} {J : Finset ι} {x : ι → σ → ℝ} {m : ℝ}
    (hd : ∀ s ∈ S, (∑ j ∈ J, x j s) / J.card = m) (φ : ℝ → ℝ) :
    lot S π φ (fun s => (∑ j ∈ J, x j s) / J.card) = (∑ s ∈ S, π s) * φ m := by
  unfold lot
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s hs => by
    show π s * φ ((∑ j ∈ J, x j s) / J.card) = π s * φ m
    rw [hd s hs]

theorem pooling_lets_risky_go {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {X : ι → σ → ℝ} {w m : ℝ}
    (hrisky : ∀ j ∈ J, ∃ s ∈ S, 0 < π s ∧ X j s < 0)
    (hd : ∀ s ∈ S, (∑ j ∈ J, (w + X j s)) / J.card = w + m) :
    (∀ j ∈ J, lot S π (fun z => min z w) (fun s => w + X j s) < lot S π (fun z => min z w) (fun _ => w)) ∧
    (0 ≤ m → ∀ φ, Chooser φ →
      lot S π φ (fun _ => w) ≤ lot S π φ (fun s => (∑ j ∈ J, (w + X j s)) / J.card)) ∧
    (0 < m → 0 < ∑ s ∈ S, π s → ∀ φ, StrictMono φ →
      lot S π φ (fun _ => w) < lot S π φ (fun s => (∑ j ∈ J, (w + X j s)) / J.card)) := by
  have hconst : ∀ φ : ℝ → ℝ, lot S π φ (fun _ => w) = (∑ s ∈ S, π s) * φ w := fun φ => by
    unfold lot; rw [Finset.sum_mul]
  have hpool := diversified_sure (π := π) (J := J) (x := fun j s => w + X j s) hd
  refine ⟨fun j hj => ?_, fun hm φ hφ => ?_, fun hm hS φ hφ => ?_⟩
  · obtain ⟨s, hs, hπs, hX⟩ := hrisky j hj
    exact cut_lt_min hπ (fun _ _ => le_rfl) ⟨s, hs, hπs, by linarith⟩
  · rw [hconst, hpool]
    exact mul_le_mul_of_nonneg_left (hφ.1 (by linarith)) (Finset.sum_nonneg hπ)
  · rw [hconst, hpool]
    exact mul_lt_mul_of_pos_left (hφ (by linarith)) hS

def shortfall (c r : ℝ) : ℝ := max (-c - r) 0

theorem shortfall_nonneg (c r : ℝ) : 0 ≤ shortfall c r := le_max_right _ _

theorem max_eq_add_shortfall (r c : ℝ) : max r (-c) = r + shortfall c r := by
  unfold shortfall
  rcases le_total r (-c) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem ll_dominates (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Monotone φ) (w c : ℝ) (r : σ → ℝ) :
    lot S π φ (fun s => w + r s) ≤ lot S π φ (fun s => w + max (r s) (-c)) :=
  lot_mono hπ hφ fun s _ => by linarith [le_max_left (r s) (-c)]

theorem ll_participation (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Monotone φ) {w c : ℝ} {r : σ → ℝ}
    (h : lot S π φ (fun _ => w) ≤ lot S π φ (fun s => w + r s)) :
    lot S π φ (fun _ => w) ≤ lot S π φ (fun s => w + max (r s) (-c)) :=
  h.trans (ll_dominates hπ hφ w c r)

def exR : Bool → ℝ := fun s => if s then 3 else -10

theorem ll_example :
    lot univ (fun _ => (1 : ℝ) / 2) id (fun s => 0 + exR s) < 0 ∧
    0 < lot univ (fun _ => (1 : ℝ) / 2) id (fun s => 0 + max (exR s) (-1)) ∧
    lot univ (fun _ => (1 : ℝ) / 2) id (fun s => 0 + max (exR s) (-1) - 9 / 2) < 0 ∧
    (9 / 2 : ℝ) * ∑ _s : Bool, (1 : ℝ) / 2 = ∑ s : Bool, (1 : ℝ) / 2 * shortfall 1 (exR s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [lot, exR, shortfall, Fintype.sum_bool]

theorem priced_mean {w c k : ℝ} {r : σ → ℝ}
    (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * shortfall c (r s)) :
    ∑ s ∈ S, π s * (w + max (r s) (-c) - k) = ∑ s ∈ S, π s * (w + r s) := by
  have e : ∀ s, π s * (w + max (r s) (-c) - k) = π s * (w + r s) + π s * shortfall c (r s) - k * π s :=
    fun s => by rw [max_eq_add_shortfall]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hk]
  ring

theorem priced_every_chooser (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ) {w c k : ℝ} (hk0 : 0 ≤ k)
    {r : σ → ℝ} (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * shortfall c (r s)) :
    lot S π φ (fun s => w + r s) ≤ lot S π φ (fun s => w + max (r s) (-c) - k) := by
  refine cut_le hπ hφ (t := w - c - k) (fun s _ => by linarith [le_max_right (r s) (-c)])
    (fun s _ hlt => ?_) (priced_mean hk).ge
  rcases le_total (r s) (-c) with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h] at hlt ⊢; linarith

theorem priced_strict (hπ : ∀ s ∈ S, 0 ≤ π s) {w c k : ℝ} (hk0 : 0 ≤ k) {r : σ → ℝ}
    (hs : ∃ s ∈ S, 0 < π s ∧ k < shortfall c (r s)) :
    lot S π (fun z => min z (w - c - k)) (fun s => w + r s) <
      lot S π (fun z => min z (w - c - k)) (fun s => w + max (r s) (-c) - k) := by
  obtain ⟨s0, hs0, hπ0, hlt⟩ := hs
  refine cut_lt_min hπ (fun s _ => by linarith [le_max_right (r s) (-c)]) ⟨s0, hs0, hπ0, ?_⟩
  have hpos : 0 < shortfall c (r s0) := lt_of_le_of_lt hk0 hlt
  have e : shortfall c (r s0) = -c - r s0 := by
    unfold shortfall at hpos ⊢
    rcases le_total (-c - r s0) 0 with h | h
    · rw [max_eq_right h] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact max_eq_left h
  linarith

theorem jensen_lot (hπ : ∀ s ∈ S, 0 ≤ π s) (hS : 0 < ∑ s ∈ S, π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (X : σ → ℝ) : lot S π φ X ≤ (∑ s ∈ S, π s) * φ ((∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) :=
  Contract.jensen_lot hπ hS hφ X

theorem priced_only_good (hπ : ∀ s ∈ S, 0 ≤ π s) (hS : 0 < ∑ s ∈ S, π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hφs : StrictMono φ) {w c k : ℝ} {r : σ → ℝ} (hk : k * ∑ s ∈ S, π s = ∑ s ∈ S, π s * shortfall c (r s))
    (hinv : lot S π φ (fun _ => w) ≤ lot S π φ (fun s => w + max (r s) (-c) - k)) :
    0 ≤ ∑ s ∈ S, π s * r s := by
  have h1 := jensen_lot hπ hS hφ (fun s => w + max (r s) (-c) - k)
  have hconst : lot S π φ (fun _ => w) = (∑ s ∈ S, π s) * φ w := by unfold lot; rw [Finset.sum_mul]
  rw [hconst] at hinv
  rw [priced_mean hk] at h1
  have h2 := le_of_mul_le_mul_left (hinv.trans h1) hS
  have h3 := hφs.le_iff_le.1 h2
  rw [le_div_iff₀ hS] at h3
  have e : ∑ s ∈ S, π s * (w + r s) = w * ∑ s ∈ S, π s + ∑ s ∈ S, π s * r s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  linarith

end WhyEntities

section WhyEntitiesVeil

variable {W : World} {C : Contract W}

structure Pool (C : Contract W) (G : Finset W.Being) (lA lP : C.Law) (x : W.Being → C.State → ℝ) : Prop where
  equal : ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b'
  alone : ∀ s, ∀ b ∈ G, C.welfare lA s b = x b s
  pooled : ∀ s, ∀ b ∈ G, C.welfare lP s b = (∑ c ∈ G, x c s) / G.card
  others : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lA s b

variable {G : Finset W.Being} {lA lP : C.Law} {x : W.Being → C.State → ℝ}

theorem Pool.sum_alone (hP : Pool C G lA lP x) (φ : ℝ → ℝ) :
    ∑ b ∈ G, C.expect φ lA b = ∑ b ∈ G, lot C.states C.prob φ (x b) :=
  Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by rw [hP.alone s b hb]

theorem Pool.sum_pooled (hP : Pool C G lA lP x) (φ : ℝ → ℝ) :
    ∑ b ∈ G, C.expect φ lP b = G.card * lot C.states C.prob φ (fun s => (∑ c ∈ G, x c s) / G.card) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by rw [hP.pooled s b hb]

theorem Pool.prefers (hP : Pool C G lA lP x) : C.Prefers lP lA := by
  refine prefers_of_gsum G (fun s b hb => (hP.others s b hb).symm) fun φ hφ => ?_
  rcases G.eq_empty_or_nonempty with he | ⟨b0, hb0⟩
  · simp [gsum, he]
  have hc : ∀ b ∈ G, C.chance b = C.chance b0 := fun b hb => hP.equal b hb b0 hb0
  rw [gsum_equal hc, gsum_equal hc, hP.sum_alone, hP.sum_pooled]
  exact mul_le_mul_of_nonneg_left (share_le prob_nonneg' hφ fun s _ => le_rfl) (C.chance_pos b0).le

theorem Pool.superior (hP : Pool C G lA lP x) {s0 : C.State} {b1 b2 : W.Being} (hb1 : b1 ∈ G) (hb2 : b2 ∈ G)
    (hne : x b1 s0 ≠ x b2 s0) : C.Superior lP lA := by
  obtain ⟨j, hj, hlt⟩ := exists_lt_avg (x := fun b => x b s0) hb1 hb2 hne
  have hc : ∀ b ∈ G, C.chance b = C.chance b1 := fun b hb => hP.equal b hb b1 hb1
  refine superior_of_gsum G (fun s b hb => (hP.others s b hb).symm) (fun φ hφ => ?_) (chooser_min ((∑ c ∈ G, x c s0) / G.card)) ?_
  · rw [gsum_equal hc, gsum_equal hc, hP.sum_alone, hP.sum_pooled]
    exact mul_le_mul_of_nonneg_left (share_le prob_nonneg' hφ fun s _ => le_rfl) (C.chance_pos b1).le
  · rw [gsum_equal hc, gsum_equal hc, hP.sum_alone, hP.sum_pooled]
    exact mul_lt_mul_of_pos_left (share_lt_min prob_nonneg' (fun s _ => le_rfl) (C.mem_states s0)
      (C.prob_pos s0) hj hlt) (C.chance_pos b1)

theorem Pool.not_justified (hP : Pool C G lA lP x) (hf : lP ∈ C.feasible) {s0 : C.State} {b1 b2 : W.Being}
    (hb1 : b1 ∈ G) (hb2 : b2 ∈ G) (hne : x b1 s0 ≠ x b2 s0) : ¬ C.Justified lA :=
  not_justified_of_superior hf (hP.superior hb1 hb2 hne)

structure Priced (C : Contract W) (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ) : Prop where
  price_nonneg : 0 ≤ k
  fair : k * ∑ s ∈ C.states, C.prob s = ∑ s ∈ C.states, C.prob s * shortfall c (r s)
  unlimited : ∀ s, ∀ b ∈ I, C.welfare lU s b = w + r s
  limited : ∀ s, ∀ b ∈ I, C.welfare lL s b = w + max (r s) (-c) - k
  others : ∀ s b, b ∉ I → C.welfare lL s b = C.welfare lU s b

variable {I : Finset W.Being} {lU lL : C.Law} {w c k : ℝ} {r : C.State → ℝ}

theorem Priced.expect_le (hV : Priced C I lU lL w c k r) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ lU b ≤ C.expect φ lL b := by
  by_cases hb : b ∈ I
  · rw [expect_eq_lot, expect_eq_lot]
    have e1 : (fun s => C.welfare lU s b) = fun s => w + r s := funext fun s => hV.unlimited s b hb
    have e2 : (fun s => C.welfare lL s b) = fun s => w + max (r s) (-c) - k := funext fun s => hV.limited s b hb
    rw [e1, e2]
    exact priced_every_chooser prob_nonneg' hφ hV.price_nonneg hV.fair
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hV.others s b hb])

theorem Priced.prefers (hV : Priced C I lU lL w c k r) : C.Prefers lL lU :=
  Contract.prefers_of_expect fun _ hφ b => hV.expect_le hφ b

theorem Priced.superior (hV : Priced C I lU lL w c k r) {b0 : W.Being} (hb0 : b0 ∈ I) {s0 : C.State}
    (hs0 : k < shortfall c (r s0)) : C.Superior lL lU := by
  refine superior_of_expect' (fun _ hφ b => hV.expect_le hφ b) (chooser_min (w - c - k)) (b0 := b0) ?_
  rw [expect_eq_lot, expect_eq_lot]
  have e1 : (fun s => C.welfare lU s b0) = fun s => w + r s := funext fun s => hV.unlimited s b0 hb0
  have e2 : (fun s => C.welfare lL s b0) = fun s => w + max (r s) (-c) - k :=
    funext fun s => hV.limited s b0 hb0
  rw [e1, e2]
  exact priced_strict prob_nonneg' hV.price_nonneg ⟨s0, C.mem_states s0, C.prob_pos s0, hs0⟩

theorem Priced.not_justified (hV : Priced C I lU lL w c k r) (hf : lL ∈ C.feasible) {b0 : W.Being}
    (hb0 : b0 ∈ I) {s0 : C.State} (hs0 : k < shortfall c (r s0)) : ¬ C.Justified lU :=
  not_justified_of_superior hf (hV.superior hb0 hs0)

end WhyEntitiesVeil

section JudgmentProof

variable {X : Type*}

def socialCost (c q : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + q x * h

def EfficientCare (c q : X → ℝ) (h : ℝ) (x : X) : Prop := Minimizes (socialCost c q h) x

def cappedCost (c q : X → ℝ) (h A : ℝ) (x : X) : ℝ := c x + q x * min h A

theorem judgmentProof_more_risk {c q : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Minimizes (cappedCost c q h A) xA) (hs : EfficientCare c q h xs) : q xs ≤ q xA := by
  have h1 := hxA xs
  have h2 := hs xA
  unfold cappedCost at h1
  unfold socialCost at h2
  rw [min_eq_right hA.le] at h1
  nlinarith

theorem minimumCapital_iff {c q : X → ℝ} {h A : ℝ} (hA : h ≤ A) {x : X} :
    Minimizes (cappedCost c q h A) x ↔ EfficientCare c q h x := by
  simp only [EfficientCare, Minimizes, cappedCost, socialCost, min_eq_left hA]

theorem mandatoryInsurance_iff {c q : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + q y * h) x ↔ EfficientCare c q h x := Iff.rfl

theorem assetless_subsidiary {c q : X → ℝ} {h : ℝ} (h0 : 0 ≤ h) : cappedCost c q h 0 = c := by
  funext x
  simp only [cappedCost, min_eq_right h0, mul_zero, add_zero]

theorem socialCost_le_of_efficient {c q : X → ℝ} {h : ℝ} {xs : X} (hs : EfficientCare c q h xs) (x : X) :
    socialCost c q h xs ≤ socialCost c q h x := hs x

def exCare : Bool → ℝ := fun x => if x then 1 else 0

noncomputable def exProb : Bool → ℝ := fun x => if x then 0 else 1 / 2

theorem judgmentProof_example :
    EfficientCare exCare exProb 10 true ∧ ¬ EfficientCare exCare exProb 10 false ∧
      Minimizes (cappedCost exCare exProb 10 1) false ∧
      Minimizes (cappedCost exCare exProb 10 10) true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun y => ?_⟩
  · cases y <;> norm_num [socialCost, exCare, exProb]
  · have := he true
    norm_num [socialCost, exCare, exProb] at this
  · cases y <;> norm_num [cappedCost, exCare, exProb]
  · cases y <;> norm_num [cappedCost, exCare, exProb]

end JudgmentProof

section TortsVeil

variable {W : World} {C : Contract W}

structure Reciprocal (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (K : ℝ) : Prop where
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (base b - K)

structure Insured (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (K : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare l s b = base b - K

variable {G : Finset W.Being} {l l' : C.Law} {base : W.Being → ℝ} {K K' : ℝ}

theorem insured_expect_le (hR : Reciprocal C G l base K) (hI : Insured C G l' base K') (hK : K' ≤ K)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ l b ≤ C.expect φ l' b := by
  by_cases hb : b ∈ G
  · rw [expect_eq_lot, expect_eq_lot]
    have e2 : (fun s => C.welfare l' s b) = fun _ => base b - K' := funext fun s => hI.sure s b hb
    rw [e2]
    refine cut_le prob_nonneg' hφ (t := base b - K') (fun _ _ => le_rfl) (fun _ _ _ => rfl) ?_
    show ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * (base b - K')
    rw [hR.mean b hb]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith) (C.prob_pos s).le
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hout s b hb])

theorem insured_prefers (hR : Reciprocal C G l base K) (hI : Insured C G l' base K') (hK : K' ≤ K)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l :=
  Contract.prefers_of_expect fun _ hφ b => insured_expect_le hR hI hK hout hφ b

theorem insured_superior (hR : Reciprocal C G l base K) (hI : Insured C G l' base K') (hK : K' < K)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) : C.Superior l' l := by
  refine superior_of_expect' (fun _ hφ b => insured_expect_le hR hI hK.le hout hφ b) chooser_id (b0 := b0) ?_
  show ∑ s ∈ C.states, C.prob s * C.welfare l s b0 < ∑ s ∈ C.states, C.prob s * C.welfare l' s b0
  have e : ∑ s ∈ C.states, C.prob s * C.welfare l' s b0 = ∑ s ∈ C.states, C.prob s * (base b0 - K') :=
    Finset.sum_congr rfl fun s _ => by rw [hI.sure s b0 hb0]
  rw [hR.mean b0 hb0, e]
  exact Finset.sum_lt_sum_of_nonempty hst fun s _ => mul_lt_mul_of_pos_left (by linarith) (C.prob_pos s)

theorem tortShield_not_justified {X : Type*} {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : EfficientCare c q h xs) (hne : ¬ EfficientCare c q h xA) {lL lM : C.Law}
    (hR : Reciprocal C G lL base (socialCost c q h xA)) (hI : Insured C G lM base (socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lL s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lM ∈ C.feasible) : C.Superior lM lL ∧ ¬ C.Justified lL := by
  have hlt : socialCost c q h xs < socialCost c q h xA := by
    obtain ⟨y, hy⟩ := not_forall.1 hne
    exact lt_of_le_of_lt (hs y) (not_le.1 hy)
  have hsup := insured_superior hR hI hlt hout hb0 hst
  exact ⟨hsup, not_justified_of_superior hf hsup⟩

structure Vehicle (C : Contract W) (k : W.Being) (V : Finset W.Being) (lS lP : C.Law) (base : W.Being → ℝ)
    (h a : ℝ) : Prop where
  controller_not_victim : k ∉ V
  shield_bad : ∀ s, C.bad s k →
    (∀ v ∈ V, C.welfare lS s v = base v - h + a) ∧ C.welfare lS s k = base k - V.card * a
  shield_good : ∀ s, ¬ C.bad s k → (∀ v ∈ V, C.welfare lS s v = base v) ∧ C.welfare lS s k = base k
  pierced : ∀ s, (∀ v ∈ V, C.welfare lP s v = base v) ∧ C.welfare lP s k = base k
  others : ∀ s b, b ∉ V → b ≠ k → C.welfare lP s b = C.welfare lS s b

variable {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {h a : ℝ}

theorem Vehicle.paretoBetter (hD : Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) : C.ParetoBetter lP lS := by
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible k hk).1
  obtain ⟨v, hv⟩ := hV
  refine General.paretoBetter_of_group (fun s b hbV => ?_) (fun s b hbV => ?_) ⟨s₀, v, hv, ?_⟩
  · rw [(hD.pierced s).1 b hbV]
    by_cases hs : C.bad s k
    · rw [(hD.shield_bad s hs).1 b hbV]; linarith
    · rw [(hD.shield_good s hs).1 b hbV]
  · by_cases hbk : b = k
    · subst hbk
      by_cases hs : C.bad s b
      · rw [(hD.shield_bad s hs).2, (hD.pierced s).2]
        have : 0 ≤ (V.card : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha
        linarith
      · rw [(hD.shield_good s hs).2, (hD.pierced s).2]
    · rw [hD.others s b hbV hbk]
  · rw [(hD.shield_bad s₀ hs₀).1 v hv, (hD.pierced s₀).1 v hv]
    linarith

theorem Vehicle.superior (hD : Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) : C.Superior lP lS :=
  Contract.superior_of_paretoBetter (hD.paretoBetter hk ha hah hV)

theorem Vehicle.not_justified (hD : Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) (hf : lP ∈ C.feasible) : ¬ C.Justified lS :=
  not_justified_of_superior hf (hD.superior hk ha hah hV)

theorem selfish_refrains {l : C.Law} {s : C.State} (hk : W.actor k) (hs : C.selfish s k)
    {uses : C.Action → Bool} {a0 : C.Action} (ha0 : uses a0 = false) {r g : ℝ}
    (hpay : ∀ a, C.payoffIf l s k a = r + if uses a = true then g else 0) (hg : g < 0) :
    uses (C.act l s k) = false := by
  by_contra hu
  have hu' : uses (C.act l s k) = true := by simpa using hu
  have h1 := C.self_interest l s k hk hs a0
  rw [hpay, hpay, ha0, hu'] at h1
  simp at h1
  linarith

theorem selfish_uses {l : C.Law} {s : C.State} (hk : W.actor k) (hs : C.selfish s k)
    {uses : C.Action → Bool} {a1 : C.Action} (ha1 : uses a1 = true) {r g : ℝ}
    (hpay : ∀ a, C.payoffIf l s k a = r + if uses a = true then g else 0) (hg : 0 < g) :
    uses (C.act l s k) = true := by
  by_contra hu
  have hu' : uses (C.act l s k) = false := by simpa using hu
  have h1 := C.self_interest l s k hk hs a1
  rw [hpay, hpay, ha1, hu'] at h1
  simp at h1
  linarith

theorem shield_escape_pierce_deters {lS' lP' : C.Law} {s : C.State} (hk : W.actor k) (hs : C.selfish s k)
    {uses : C.Action → Bool} {a0 a1 : C.Action} (ha0 : uses a0 = false) (ha1 : uses a1 = true) {r m D A : ℝ}
    (hpS : ∀ a, C.payoffIf lS' s k a = r + if uses a = true then m - min D A else 0)
    (hpP : ∀ a, C.payoffIf lP' s k a = r + if uses a = true then m - D else 0)
    (hesc : min D A < m) (hdet : m < D) :
    uses (C.act lS' s k) = true ∧ uses (C.act lP' s k) = false :=
  ⟨selfish_uses hk hs ha1 hpS (by linarith), selfish_refrains hk hs ha0 hpP (by linarith)⟩

open Classical in

structure PartialVehicle (C : Contract W) (k : W.Being) (V : Finset W.Being) (lS lP : C.Law)
    (base : W.Being → ℝ) (h a : ℝ) (det : C.State → Prop) : Prop where
  controller_not_victim : k ∉ V
  equal : ∀ b ∈ insert k V, C.chance b = C.chance k
  shield_bad : ∀ s, C.bad s k →
    (∀ v ∈ V, C.welfare lS s v = base v - h + a) ∧ C.welfare lS s k = base k - V.card * a
  shield_good : ∀ s, ¬ C.bad s k → (∀ v ∈ V, C.welfare lS s v = base v) ∧ C.welfare lS s k = base k
  pierced_quiet : ∀ s, (¬ C.bad s k ∨ det s) →
    (∀ v ∈ V, C.welfare lP s v = base v) ∧ C.welfare lP s k = base k
  pierced_paid : ∀ s, C.bad s k → ¬ det s →
    (∀ v ∈ V, C.welfare lP s v = base v) ∧ C.welfare lP s k = base k - V.card * h
  others : ∀ s b, b ∉ insert k V → C.welfare lP s b = C.welfare lS s b

theorem PartialVehicle.util_prefers {det : C.State → Prop} (hD : PartialVehicle C k V lS lP base h a det)
    (hh : 0 < h) (hV : V.Nonempty) {s0 : C.State} (hs0 : C.bad s0 k) (hd0 : det s0) :
    ∀ᶠ T in Filter.atTop, C.value T id lS < C.value T id lP := by
  classical
  set G := insert k V with hG
  have hsum : ∀ (l : C.Law), gsum C G id l =
      C.chance k * ∑ s ∈ C.states, C.prob s * (C.welfare l s k + ∑ v ∈ V, C.welfare l s v) := by
    intro l
    rw [gsum_equal hD.equal]
    congr 1
    unfold Contract.expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, Finset.sum_insert hD.controller_not_victim]
    rfl
  have esum : ∑ v ∈ V, (base v - h + a) = ∑ v ∈ V, base v - V.card * h + V.card * a := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
  have hstate : ∀ s, C.welfare lS s k + ∑ v ∈ V, C.welfare lS s v ≤
      C.welfare lP s k + ∑ v ∈ V, C.welfare lP s v := by
    intro s
    by_cases hb : C.bad s k
    · obtain ⟨h1, h2⟩ := hD.shield_bad s hb
      rw [h2, Finset.sum_congr rfl h1]
      by_cases hd : det s
      · obtain ⟨h3, h4⟩ := hD.pierced_quiet s (Or.inr hd)
        rw [h4, Finset.sum_congr rfl h3, esum]
        have : 0 ≤ (V.card : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
        linarith
      · obtain ⟨h3, h4⟩ := hD.pierced_paid s hb hd
        rw [h4, Finset.sum_congr rfl h3, esum]
        linarith
    · obtain ⟨h1, h2⟩ := hD.shield_good s hb
      obtain ⟨h3, h4⟩ := hD.pierced_quiet s (Or.inl hb)
      rw [h2, h4, Finset.sum_congr rfl h1, Finset.sum_congr rfl h3]
  have hstrict : C.welfare lS s0 k + ∑ v ∈ V, C.welfare lS s0 v <
      C.welfare lP s0 k + ∑ v ∈ V, C.welfare lP s0 v := by
    obtain ⟨h1, h2⟩ := hD.shield_bad s0 hs0
    obtain ⟨h3, h4⟩ := hD.pierced_quiet s0 (Or.inr hd0)
    rw [h2, h4, Finset.sum_congr rfl h1, Finset.sum_congr rfl h3, esum]
    have : 0 < (V.card : ℝ) * h := mul_pos (by exact_mod_cast hV.card_pos) hh
    linarith
  have hgs : gsum C G id lS < gsum C G id lP := by
    rw [hsum, hsum]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hstate s)
      (C.prob_pos s).le) ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left hstrict (C.prob_pos s0)⟩) (C.chance_pos k)
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have := value_sub_eq_gsum G (fun s b hb => (hD.others s b hb).symm) hT id
  linarith

end TortsVeil

section Rule

variable {W : World} {C : Contract W}

theorem limited_liability_rule {I G : Finset W.Being} {lU lL lR : C.Law} {w c k : ℝ} {r : C.State → ℝ}
    (hV : Priced C I lU lR w c k r) {b0 : W.Being} (hb0 : b0 ∈ I) {s0 : C.State}
    (hs0 : k < shortfall c (r s0)) {X : Type*} {cc q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : EfficientCare cc q h xs) (hne : ¬ EfficientCare cc q h xA) {base : W.Being → ℝ}
    (hR : Reciprocal C G lL base (socialCost cc q h xA)) (hI : Insured C G lR base (socialCost cc q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lL s b) {g0 : W.Being} (hg0 : g0 ∈ G)
    (hf : lR ∈ C.feasible) :
    C.Superior lR lU ∧ C.Superior lR lL ∧ ¬ C.Justified lU ∧ ¬ C.Justified lL := by
  have h1 := hV.superior hb0 hs0
  have h2 := tortShield_not_justified hs hne hR hI hout hg0 ⟨s0, C.mem_states s0⟩ hf
  exact ⟨h1, h2.1, not_justified_of_superior hf h1, h2.2⟩

end Rule

theorem transfer_not_favoured {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w h a : ℝ} (ha : 0 ≤ a)
    (hah : a ≤ h) : φ (w - h) + φ w ≤ φ (w - a) + φ (w - h + a) := by
  rcases (ha.trans hah).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := le_antisymm (h0 ▸ hah) ha
    subst ha0
    rw [← h0]
    simp
  set θ := a / h with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ha hpos.le
  have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, hθ, div_le_one hpos]; exact hah
  have c1 := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hθ0 hθ1 (by ring)
  have c2 := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hθ1 hθ0 (by ring)
  simp only [smul_eq_mul] at c1 c2
  have e1 : θ * (w - h) + (1 - θ) * w = w - a := by rw [hθ]; field_simp; ring
  have e2 : (1 - θ) * (w - h) + θ * w = w - h + a := by rw [hθ]; field_simp; ring
  rw [e1] at c1
  rw [e2] at c2
  linarith

section NoStanding

variable {W : World} {C : Contract W}

theorem entityRight_rejected {l l' : C.Law} (hl : l ∈ C.feasible) (hP : C.ParetoBetter l l') :
    ¬ C.Justified l' :=
  fun hj => hj.efficient ⟨l, hl, hP⟩

theorem entityRight_rejected_group {l l' : C.Law} (G : Finset W.Being) (hl : l ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l' ≤ gsum C G φ l) {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0)
    (h0 : gsum C G φ0 l' < gsum C G φ0 l) : ¬ C.Justified l' :=
  not_justified_of_superior hl (superior_of_gsum G hout hG hφ0 h0)

theorem entityRight_instrument {l l' : C.Law} (hl' : l' ∈ C.feasible) (hP : C.ParetoBetter l' l) :
    ¬ C.Justified l :=
  fun hj => hj.efficient ⟨l', hl', hP⟩

theorem entity_interest_irrelevant {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hf hf' h

end NoStanding

section Governance

variable {A : Type*}

theorem owner_ranks_by_residual (R : A → ℝ) {θ w : ℝ} (hθ : 0 < θ) (a a' : A) :
    w + θ * R a ≤ w + θ * R a' ↔ R a ≤ R a' := by
  rw [add_le_add_iff_left]
  exact mul_le_mul_iff_of_pos_left hθ

theorem owner_control_efficient (F : ℝ) (R : A → ℝ) {θ w : ℝ} (hθ : 0 < θ) (a : A) :
    Maximizes (fun b => w + θ * R b) a ↔ Maximizes (fun b => F + R b) a := by
  unfold Maximizes
  refine forall_congr' fun b => ?_
  rw [owner_ranks_by_residual R hθ, add_le_add_iff_left]

def divert (g q f d : ℝ) : ℝ := g * d - q * (1 + f) * d

theorem divert_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → divert g q f d ≤ divert g q f 0) ↔ g ≤ q * (1 + f) := by
  unfold divert
  constructor
  · intro h
    have := h D hD.le le_rfl
    nlinarith
  · intro h d hd _
    nlinarith

theorem no_governance_diverts {g f D : ℝ} (hg : 0 < g) {d : ℝ} (hd : d < D) : divert g 0 f d < divert g 0 f D := by
  unfold divert
  nlinarith

theorem bad_manager_threshold {g μ q f : ℝ} (hμ : 0 ≤ μ) (h : g + μ ≤ q * (1 + f)) : g ≤ q * (1 + f) := by
  linarith

end Governance

section GovernanceVeil

variable {W : World} {C : Contract W}

structure Agency (C : Contract W) (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ)
    (u0 V lam D κ sN sG : ℝ) : Prop where
  manager_not_owner : M ∉ O
  payN : sN + (1 - lam) * D = u0
  payG : sG = u0
  managerN : ∀ s, C.welfare lN s M = sN + (1 - lam) * D
  managerG : ∀ s, C.welfare lG s M = sG
  ownersN : ∀ s, ∀ b ∈ O, C.welfare lN s b = base b + (V - D - sN) / O.card
  ownersG : ∀ s, ∀ b ∈ O, C.welfare lG s b = base b + (V - κ - sG) / O.card
  others : ∀ s b, b ∉ O → b ≠ M → C.welfare lG s b = C.welfare lN s b

variable {O : Finset W.Being} {M : W.Being} {lN lG : C.Law} {base : W.Being → ℝ} {u0 V lam D κ sN sG : ℝ}

theorem Agency.owners_totals (hA : Agency C O M lN lG base u0 V lam D κ sN sG) :
    V - D - sN = V - u0 - lam * D ∧ V - κ - sG = V - u0 - κ := by
  constructor
  · have := hA.payN; linarith
  · rw [hA.payG]; ring

theorem Agency.superior (hA : Agency C O M lN lG base u0 V lam D κ sN sG) (hκ : κ < lam * D) (hO : O.Nonempty)
    (hst : Nonempty C.State) : C.Superior lG lN := by
  obtain ⟨e1, e2⟩ := hA.owners_totals
  have hn : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have hown : (V - D - sN) / O.card < (V - κ - sG) / O.card := by
    rw [e1, e2]; exact div_lt_div_of_pos_right (by linarith) hn
  obtain ⟨s₀⟩ := hst
  obtain ⟨b₀, hb₀⟩ := hO
  refine Contract.superior_of_paretoBetter (General.paretoBetter_of_group (fun s b hbO => ?_) (fun s b hbO => ?_)
    ⟨s₀, b₀, hb₀, ?_⟩)
  · rw [hA.ownersN s b hbO, hA.ownersG s b hbO]; linarith
  · by_cases hbM : b = M
    · subst hbM
      rw [hA.managerN, hA.managerG, hA.payN, hA.payG]
    · rw [hA.others s b hbO hbM]
  · rw [hA.ownersN s₀ b₀ hb₀, hA.ownersG s₀ b₀ hb₀]; linarith

end GovernanceVeil

section CommonControl

variable {W : World} {C : Contract W} {K : Type*} [DecidableEq K]

theorem split_evades {κ σ : ℝ} {m : ℕ} (hm : 0 < m) (hcap : σ ≤ m * κ) :
    σ / m ≤ κ ∧ ∑ _i ∈ Finset.range m, σ / m = σ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨by rw [div_le_iff₀ hm']; linarith, ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem badPower_eq (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (badK : K → Prop)
    [DecidablePred badK] (l : C.Law) (s : C.State) (d : Domain) :
    ∑ h ∈ H with badK (ctrl h), C.power l s d h =
      ∑ c ∈ (H.image ctrl) with badK c, ctrlPower C ctrl H l s d c := by
  have hmaps : ∀ h ∈ H.filter (fun h => badK (ctrl h)), ctrl h ∈ (H.image ctrl).filter badK := by
    intro h hh
    obtain ⟨hh, hb⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem ctrl hh, hb⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hbc := (Finset.mem_filter.1 hc).2
  unfold ctrlPower
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext h
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hh, -, he⟩; exact ⟨hh, he⟩
  · rintro ⟨hh, he⟩; exact ⟨hh, he ▸ hbc, he⟩

open Classical in

structure BadHands (C : Contract W) (owner : W.Being ⊕ W.Entity → W.Being) (H : Finset (W.Being ⊕ W.Entity))
    (F : C.State → W.Being → (Domain → ℝ) → ℝ) : Prop where
  welfare : ∀ l s b, C.welfare l s b = F s b (fun d => ∑ h ∈ H with C.bad s (owner h), C.power l s d h)

variable {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
  {F : C.State → W.Being → (Domain → ℝ) → ℝ}

open Classical in

theorem BadHands.welfare_eq (hB : BadHands C owner H F) (ctrlK : W.Being ⊕ W.Entity → K)
    (badK : C.State → K → Prop) (hfac : ∀ s h, C.bad s (owner h) ↔ badK s (ctrlK h)) {l l' : C.Law}
    (hagg : ∀ s d c, ctrlPower C ctrlK H l' s d c = ctrlPower C ctrlK H l s d c) (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b := by
  rw [hB.welfare, hB.welfare]
  congr 1
  funext d
  have e : ∀ L : C.Law, ∑ h ∈ H with C.bad s (owner h), C.power L s d h =
      ∑ h ∈ H with badK s (ctrlK h), C.power L s d h := fun L => by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [Finset.mem_filter, hfac]
  rw [e, e, badPower_eq ctrlK H (badK s) l' s d, badPower_eq ctrlK H (badK s) l s d]
  exact Finset.sum_congr rfl fun c _ => hagg s d c

open Classical in

theorem BadHands.commonControl_justified_iff (hB : BadHands C owner H F) {l l' : C.Law} (hf : l ∈ C.feasible)
    (hf' : l' ∈ C.feasible) (hagg : ∀ s d c, ctrlPower C owner H l' s d c = ctrlPower C owner H l s d c) :
    C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hf hf' (hB.welfare_eq owner (fun s c => C.bad s c) (fun _ _ => Iff.rfl) hagg)

end CommonControl

section AIRun

variable {W : World} {C : Contract W}

open Classical in

theorem Vehicle.expect_victim {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {base : W.Being → ℝ} {h a : ℝ}
    (hD : Vehicle C k V lS lP base h a) {v : W.Being} (hv : v ∈ V) :
    C.expect id lS v = ∑ s ∈ C.states, C.prob s * (if C.bad s k then base v - h + a else base v) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : C.bad s k
  · rw [ite_eq_left hs, ← (hD.shield_bad s hs).1 v hv]; rfl
  · rw [ite_eq_right hs, ← (hD.shield_good s hs).1 v hv]; rfl

theorem kind_irrelevant (hE : C.EqualBadChance) {k k' : W.Being} (hk : W.actor k) (hk' : W.actor k') {V : Finset W.Being}
    {lS lP lS' lP' : C.Law} {base : W.Being → ℝ} {h a : ℝ} (hD : Vehicle C k V lS lP base h a)
    (hD' : Vehicle C k' V lS' lP' base h a) {v : W.Being} (hv : v ∈ V) :
    C.expect id lS v = C.expect id lS' v := by
  rw [hD.expect_victim hv, hD'.expect_victim hv]
  exact Contract.same_chance hE hk hk' _ _

structure LineageControl (C : Contract W) : Prop where
  together : ∀ s b b', W.lineage b = W.lineage b' → (C.bad s b ↔ C.bad s b')

open Classical in

theorem lineage_justified_iff {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
    {F : C.State → W.Being → (Domain → ℝ) → ℝ} (hB : BadHands C owner H F) (hL : LineageControl C)
    {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (hagg : ∀ s d L, ctrlPower C (fun h => W.lineage (owner h)) H l' s d L =
      ctrlPower C (fun h => W.lineage (owner h)) H l s d L) :
    C.Justified l ↔ C.Justified l' := by
  have hfac : ∀ s h, C.bad s (owner h) ↔ ∃ b, W.lineage b = W.lineage (owner h) ∧ C.bad s b :=
    fun s h => ⟨fun hb => ⟨owner h, rfl, hb⟩, fun ⟨b, hbL, hb⟩ => (hL.together s b (owner h) hbL).1 hb⟩
  have hw := hB.welfare_eq (fun h => W.lineage (owner h)) (fun s L => ∃ b, W.lineage b = L ∧ C.bad s b) hfac hagg
  exact General.justified_iff_congr hf hf' hw

end AIRun

section CoreControl

variable {W : World} {C : Contract W} {H : Finset (W.Being ⊕ W.Entity)} {F : C.State → W.Being → (Domain → ℝ) → ℝ}

open Classical in

theorem BadHands.control_justified_iff (K : Control C) (hB : BadHands C K.owner H F) {l l' : C.Law}
    (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (hagg : ∀ s d c, ctrlPower C K.owner H l' s d c = ctrlPower C K.owner H l s d c) :
    C.Justified l ↔ C.Justified l' :=
  hB.commonControl_justified_iff hf hf' hagg

theorem LineageControl.same_bad (hL : LineageControl C) (K : Control C)
    (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b))) {b b' : W.Being} (h : K.Same b b') (s : C.State) :
    C.bad s b ↔ C.bad s b' :=
  h.elim (fun hl => hL.together s b b' hl) fun ho => by rw [hown s b, hown s b', ho]

end CoreControl

section Needed

theorem pool_needs_alike :
    lot (univ : Finset Unit) (fun _ => (1 : ℝ)) id
        (fun s => (∑ j : Bool, (fun (j : Bool) (_ : Unit) => if j then (2 : ℝ) else 0) j s) /
          (univ : Finset Bool).card) <
      lot (univ : Finset Unit) (fun _ => (1 : ℝ)) id (fun _ => if true then (2 : ℝ) else 0) := by
  norm_num [lot, Fintype.sum_bool]

theorem undiversified_creditor_worse {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) {v k : ℝ}
    {sf : σ → ℝ} (hs : ∃ s ∈ S, 0 < π s ∧ k < sf s) :
    lot S π (fun z => min z v) (fun s => v + k - sf s) < lot S π (fun z => min z v) (fun _ => v) := by
  obtain ⟨s, hsS, hπs, hlt⟩ := hs
  exact cut_lt_min hπ (fun _ _ => le_rfl) ⟨s, hsS, hπs, by linarith⟩

end Needed

namespace Models

abbrev world2 : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives _ := by simp [Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (by decide)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

noncomputable abbrev mk (wf : Bool → Fin 2 → Fin 2 → ℝ) (h0 : ∀ l s b, 0 ≤ wf l s b)
    (h50 : ∀ l s b, wf l s b ≤ 50) : Contract world2 :=
  Assemble.assemble Bool Set.univ
    { State := Fin 2, states := Finset.univ, bad := fun s b => s = b, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨if b = 0 then 1 else 0, by fin_cases b <;> decide⟩⟩
      animal_lower := fun _ _ h _ => by apply le_of_lt; simp at h }
    { welfare := fun l s b => wf l s b, suffering := fun _ _ _ => 0, share := fun l s b => wf l s b
      good := fun _ x _ => x, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 100, regen := fun _ x => x + 100
      welfare_eq := fun _ _ _ => by simp, good_mono_share := fun _ _ => fun _ _ h => h
      regen_mono := fun _ => fun _ _ h => by simpa using h, share_nonneg := h0
      budget := fun l s _ _ g _ => by
        calc ∑ b ∈ g, wf l s b ≤ ∑ b : Fin 2, wf l s b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => h0 l s b
          _ ≤ 100 := by rw [Fin.sum_univ_two]; linarith [h50 l s 0, h50 l s 1] }
    (N := .basic (chk := False) (nd := ∅) (aff := ∅))

noncomputable def wfV : Bool → Fin 2 → Fin 2 → ℝ := fun l s b =>
  if l = false ∧ s = 0 then (if b = 0 then 9 else 7) else 10

noncomputable abbrev cV : Contract world2 :=
  mk wfV (fun l s b => by unfold wfV; split_ifs <;> norm_num) (fun l s b => by unfold wfV; split_ifs <;> norm_num)

theorem vehicle_consistent :
    Vehicle cV 0 {1} false true (fun _ => 10) 4 1 ∧ cV.Superior true false ∧ cV.Justified true ∧
      ¬ cV.Justified false := by
  have hD : Vehicle cV 0 {1} false true (fun _ => 10) 4 1 := by
    refine ⟨by decide, fun s hs => ?_, fun s hs => ?_, fun s => ?_, fun s b h1 h2 => ?_⟩
    · have hs' : s = 0 := hs
      subst hs'
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hv
        subst hv
        norm_num [wfV]
      · norm_num [wfV]
    · have hs' : s ≠ 0 := hs
      exact ⟨fun v _ => by simp [wfV, hs'], by simp [wfV, hs']⟩
    · exact ⟨fun v _ => by simp [wfV], by simp [wfV]⟩
    · fin_cases b <;> simp_all
  have hle : ∀ l s b, cV.welfare l s b ≤ cV.welfare true s b := fun l s b => by
    show wfV l s b ≤ wfV true s b
    cases l <;> fin_cases s <;> fin_cases b <;> norm_num [wfV]
  exact ⟨hD, hD.superior trivial (by norm_num) (by norm_num) ⟨1, by simp⟩,
    ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le (hle l)⟩,
    hD.not_justified trivial (by norm_num) (by norm_num) ⟨1, by simp⟩ (Set.mem_univ _)⟩

noncomputable def wfP : Bool → Fin 2 → Fin 2 → ℝ := fun l s b =>
  if b = 1 then 10 else if l then (if s = 0 then 7 else 11) else (if s = 0 then 5 else 13)

noncomputable abbrev cP : Contract world2 :=
  mk wfP (fun l s b => by unfold wfP; split_ifs <;> norm_num) (fun l s b => by unfold wfP; split_ifs <;> norm_num)

noncomputable def rP : Fin 2 → ℝ := fun s => if s = 0 then -5 else 3

theorem priced_consistent : Priced cP {0} false true 10 1 2 rP ∧ cP.Superior true false := by
  have hV : Priced cP {0} false true 10 1 2 rP := by
    refine ⟨by norm_num, ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_⟩
    · show (2 : ℝ) * ∑ _s : Fin 2, (1 : ℝ) = ∑ s : Fin 2, (1 : ℝ) * shortfall 1 (rP s)
      norm_num [Fin.sum_univ_two, shortfall, rP]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfP false s 0 = 10 + rP s
      fin_cases s <;> norm_num [wfP, rP]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfP true s 0 = 10 + max (rP s) (-1) - 2
      fin_cases s <;> norm_num [wfP, rP]
    · have hb1 : b = 1 := by fin_cases b <;> simp_all
      subst hb1
      show wfP true s 1 = wfP false s 1
      simp [wfP]
  exact ⟨hV, hV.superior (b0 := 0) (by simp) (s0 := 0) (by norm_num [shortfall, rP])⟩

noncomputable def wfPool : Bool → Fin 2 → Fin 2 → ℝ := fun l s b => if l then 8 else if s = b then 4 else 12

noncomputable abbrev cPool : Contract world2 :=
  mk wfPool (fun l s b => by unfold wfPool; split_ifs <;> norm_num)
    (fun l s b => by unfold wfPool; split_ifs <;> norm_num)

theorem pool_consistent :
    Pool cPool univ false true (fun b s => if s = b then 4 else 12) ∧ cPool.Superior true false := by
  have hP : Pool cPool univ false true (fun b s => if s = b then 4 else 12) := by
    refine ⟨fun _ _ _ _ => rfl, fun s b _ => rfl, fun s b _ => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
    show wfPool true s b = (∑ c : Fin 2, if s = c then (4 : ℝ) else 12) / (univ : Finset (Fin 2)).card
    fin_cases s <;> norm_num [wfPool, Fin.sum_univ_two]
  exact ⟨hP, hP.superior (s0 := 0) (Finset.mem_univ 0) (Finset.mem_univ 1) (by norm_num)⟩

noncomputable def wfA : Bool → Fin 2 → Fin 2 → ℝ := fun l _ b => if b = 1 then 5 else if l then 14 else 13

noncomputable abbrev cA : Contract world2 :=
  mk wfA (fun l s b => by unfold wfA; split_ifs <;> norm_num) (fun l s b => by unfold wfA; split_ifs <;> norm_num)

theorem agency_consistent :
    Agency cA {0} 1 false true (fun _ => 0) 5 20 (1 / 2) 4 1 3 5 ∧ cA.Superior true false := by
  have hA : Agency cA {0} 1 false true (fun _ => 0) 5 20 (1 / 2) 4 1 3 5 := by
    refine ⟨by decide, by norm_num, rfl, fun s => ?_, fun s => ?_, fun s b hb => ?_, fun s b hb => ?_,
      fun s b h1 h2 => ?_⟩
    · show wfA false s 1 = 3 + (1 - 1 / 2) * 4
      norm_num [wfA]
    · show wfA true s 1 = 5
      simp [wfA]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfA false s 0 = 0 + (20 - 4 - 3) / ({0} : Finset (Fin 2)).card
      norm_num [wfA]
    · rw [Finset.mem_singleton] at hb; subst hb
      show wfA true s 0 = 0 + (20 - 1 - 5) / ({0} : Finset (Fin 2)).card
      norm_num [wfA]
    · fin_cases b <;> simp_all
  exact ⟨hA, hA.superior (by norm_num) ⟨0, by simp⟩ ⟨0⟩⟩

noncomputable def wfT : Bool → Fin 2 → Fin 2 → ℝ := fun l s b => if l then 9 else if s = b then 0 else 10

noncomputable abbrev cT : Contract world2 :=
  mk wfT (fun l s b => by unfold wfT; split_ifs <;> norm_num) (fun l s b => by unfold wfT; split_ifs <;> norm_num)

theorem tort_consistent :
    Reciprocal cT univ false (fun _ => 10) (socialCost exCare exProb 10 false) ∧
      Insured cT univ true (fun _ => 10) (socialCost exCare exProb 10 true) ∧ ¬ cT.Justified false := by
  have hR : Reciprocal cT univ false (fun _ => 10) (socialCost exCare exProb 10 false) := by
    refine ⟨fun b _ => ?_⟩
    show ∑ s : Fin 2, (1 : ℝ) * wfT false s b = ∑ _s : Fin 2, (1 : ℝ) * (10 - socialCost exCare exProb 10 false)
    fin_cases b <;> norm_num [wfT, Fin.sum_univ_two, socialCost, exCare, exProb]
  have hI : Insured cT univ true (fun _ => 10) (socialCost exCare exProb 10 true) := by
    refine ⟨fun s b _ => ?_⟩
    show wfT true s b = 10 - socialCost exCare exProb 10 true
    norm_num [wfT, socialCost, exCare, exProb]
  obtain ⟨hs, hne, -, -⟩ := judgmentProof_example
  exact ⟨hR, hI, (tortShield_not_justified hs hne hR hI (fun s b hb => absurd (Finset.mem_univ b) hb)
    (Finset.mem_univ 0) ⟨0, Finset.mem_univ 0⟩ (Set.mem_univ _)).2⟩

noncomputable abbrev c0 : Contract world2 :=
  mk (fun _ _ _ => 10) (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num)

theorem badHands_lineage_consistent :
    BadHands c0 (fun h => Sum.elim id (fun _ => 0) h) univ (fun _ _ _ => 10) ∧ LineageControl c0 :=
  ⟨⟨fun _ _ _ => rfl⟩, ⟨fun s b b' h => by
    have : b = b' := h
    subst this
    exact Iff.rfl⟩⟩

end Models

section ControlTogether

variable {W : World} {C : Contract W}

def ControlTogether (C : Contract W) (K : Control C) : Prop :=
  ∀ s b b', K.Same b b' → (C.bad s b ↔ C.bad s b')

theorem ControlTogether.lineageControl {K : Control C} (h : ControlTogether C K) :
    LineageControl C :=
  ⟨fun s b b' hl => h s b b' (Or.inl hl)⟩

end ControlTogether

@[deprecated (since := "2026-12-11")] alias Minimizes := Lex.Minimizes
@[deprecated (since := "2026-12-11")] alias Maximizes := Lex.Maximizes

theorem disinterested_adopts_iff {κ : Type*} {J : Finset κ} (hJ : J.Nonempty) {x θ : κ → ℝ}
    (hx : ∀ i ∈ J, 0 < x i) (hθ : ∀ i ∈ J, 0 < θ i) {q Δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ := by
  have htot : 0 < ∑ i ∈ J, x i := Finset.sum_pos hx hJ
  by_cases hΔ : 0 < Δ
  · have hall : J.filter (fun i => 0 < θ i * Δ) = J :=
      Finset.filter_true_of_mem fun i hi => mul_pos (hθ i hi) hΔ
    rw [hall]
    simp only [hΔ, iff_true]
    nlinarith
  · have hnone : J.filter (fun i => 0 < θ i * Δ) = ∅ := by
      refine Finset.filter_false_of_mem fun i hi h => hΔ ?_
      by_contra h'
      rw [not_lt] at h'
      nlinarith [hθ i hi]
    rw [hnone, Finset.sum_empty]
    simp only [hΔ, iff_false, not_lt]
    exact mul_nonneg hq0 htot.le

end Lex.Corporations
