import Lex.BareCivilCases
import Lex.Markets
import Lex.Finance
import Lex.CareInsured

namespace Lex.BareDeals

open Finset Contract FiniteLots BareExchange

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem exit_superior {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) {leaves : C.State → Prop}
    (hstay : ∀ s, ¬ leaves s → ∀ b, C.welfare l s b ≤ C.welfare l' s b)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hmin : ∀ s, leaves s → min (C.welfare l s x) (C.welfare l s y) ≤ min (C.welfare l' s x) (C.welfare l' s y))
    (hsum : ∀ s, leaves s → C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hs : ∃ s, min (C.welfare l s x) (C.welfare l s y) < min (C.welfare l' s x) (C.welfare l' s y) ∨
      C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine pair_superior hxy hch (fun s => ?_) (fun s => ?_) hrest hs
  · by_cases h : leaves s
    · exact hmin s h
    · exact min_le_min (hstay s h x) (hstay s h y)
  · by_cases h : leaves s
    · exact hsum s h
    · exact add_le_add (hstay s h x) (hstay s h y)

theorem abused_exit {x y : W.Being} {alt out P : C.State → ℝ} {leaves : C.State → Prop} (hx : W.actor x)
    (hstay : ∀ s, ¬ leaves s → ∀ b, C.welfare l s b ≤ C.welfare l' s b)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hlx : ∀ s, leaves s → C.welfare l' s x = alt s + P s) (hly : ∀ s, leaves s → C.welfare l' s y = out s - P s)
    (hprice : ∀ s, leaves s → C.welfare l s x ≤ alt s + P s) (hbetter : ∀ s, leaves s → C.welfare l s y ≤ out s - P s)
    (habuse : ∀ s, C.bad s x → leaves s ∧ C.welfare l s y < out s - P s) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine wrong_undone (y := y) hx (fun s b => ?_) fun s hs => by rw [hly s (habuse s hs).1]; exact (habuse s hs).2
  by_cases h : leaves s
  · by_cases hbx : b = x
    · subst hbx; rw [hlx s h]; exact hprice s h
    · by_cases hby : b = y
      · subst hby; rw [hly s h]; exact hbetter s h
      · exact hrest s b hbx hby
  · exact hstay s h b

theorem irreversible_breaks_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {y : W.Being} {z : W.Liberty}
    (h : ¬ C.free l y z) (hby : bySurrender l y z) (hirr : irreversible l y z) :
    ¬ NoSurrenderEnforced C bySurrender irreversible l := fun hr => hr y z h hby hirr

open Contracts in

theorem enforced_promise {bu se : W.Being} {v p : ℝ} {cost : C.State → ℝ} {q q' : C.State → Bool}
    (hN : Plays C bu se v p cost l 0 false q) (hE : Plays C bu se v p cost l' p true q') (hv : p ≤ v)
    (hc : ∀ s, q' s = true → cost s ≤ p) (hs : ∃ s, q' s = true ∧ (p < v ∨ cost s < p))
    (hrest : ∀ s b, b ≠ bu → b ≠ se → C.welfare l s b ≤ C.welfare l' s b) :
    C.ParetoBetter l' l := by
  have h0 : ∀ s, C.welfare l s bu = 0 ∧ C.welfare l s se = 0 := fun s => by
    obtain ⟨h1, h2⟩ := hN s
    exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
  have h1 : ∀ s, 0 ≤ C.welfare l' s bu ∧ 0 ≤ C.welfare l' s se := fun s => by
    obtain ⟨e1, e2⟩ := hE s
    rw [e1, e2]
    cases hq : q' s
    · simp [buyerPay, sellerWelfare]
    · exact ⟨by simpa [buyerPay] using hv, by simpa [sellerWelfare] using hc s hq⟩
  obtain ⟨s₀, hq, hg⟩ := hs
  refine Contract.paretoBetter_of_pair (fun s => by rw [(h0 s).1]; exact (h1 s).1) (fun s => by rw [(h0 s).2]; exact (h1 s).2)
    hrest ⟨s₀, ?_⟩
  obtain ⟨e1, e2⟩ := hE s₀
  rw [(h0 s₀).1, (h0 s₀).2, e1, e2, hq]
  exact hg.imp (fun h => by simpa [buyerPay] using h) fun h => by simpa [sellerWelfare] using h

open Contracts in

theorem performance_total_iff (v c p D : ℝ) (q : Bool) :
    (∀ p' D' t q', buyerPay v p' D' t q' + sellerWelfare p' c D' t q' ≤ buyerPay v p D true q + sellerWelfare p c D true q) ↔
      (c < v → q = true) ∧ (v < c → q = false) := by
  have e : ∀ p' D' t q', buyerPay v p' D' t q' + sellerWelfare p' c D' t q' = if t = true ∧ q' = true then v - c else 0 := by
    intro p' D' t q'
    cases t <;> cases q' <;> simp [buyerPay, sellerWelfare]
  simp only [e, true_and]
  constructor
  · intro h
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · by_contra hq
      have := h 0 0 true true
      simp only [Bool.not_eq_true] at hq
      rw [hq] at this
      simp at this
      linarith
    · by_contra hq
      have := h 0 0 false false
      simp only [Bool.not_eq_false] at hq
      rw [hq] at this
      simp at this
      linarith
  · rintro ⟨h1, h2⟩ _ _ t q'
    rcases lt_trichotomy c v with h | h | h
    · rw [h1 h]; split_ifs <;> simp_all
    · subst h; split_ifs <;> simp
    · rw [h2 h]; split_ifs <;> simp_all

section Markets

open Markets

variable [Fintype W.Being] {Q : Type} [Fintype Q] {E : C.State → Economy W.Being Q} {alloc : C.Law → C.State → W.Being → Q → ℝ}

theorem market_beaten_only_by_failure {s : C.State} {p : Q → ℝ} (hp : (E s).Equilibrium p (alloc l s))
    (hle : ∀ b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ b, C.welfare l s b < C.welfare l' s b) :
    ¬ (E s).Feasible (alloc l' s) ∨ (∃ b, C.welfare l s b < (E s).u b (alloc l s b)) ∨
      (∃ b, (E s).u b (alloc l' s b) < C.welfare l' s b) ∨ ∃ b, ¬ LNS ((E s).u b) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b, hb⟩ := hlt
  exact (hp.paretoEfficient h4).2 _ h1
    ⟨fun c => (h2 c).trans ((hle c).trans (h3 c)), b, (h2 b).trans_lt (hb.trans_le (h3 b))⟩

theorem market_or_better [Nonempty W.Being] {s : C.State} (hf : (E s).Feasible (alloc l s))
    (hown : ∀ b, C.welfare l s b ≤ (E s).u b (alloc l s b)) (hu : ∀ b, LNS ((E s).u b)) (hc : ∀ b, ConvexPrefs ((E s).u b))
    (hcont : ∀ b, ContinuousOn ((E s).u b) {y | 0 ≤ y}) (hint : ∀ b g, 0 < alloc l s b g) :
    (∃ ω : W.Being → Q → ℝ, (∀ g, ∑ b, ω b g = ∑ b, (E s).endow b g) ∧
        ∃ p, ((E s).withEndow ω).Equilibrium p (alloc l s)) ∨
      ∃ y, (E s).Feasible y ∧ ∀ l', (∀ b, (E s).u b (y b) ≤ C.welfare l' s b) →
        (∀ s', s' ≠ s → ∀ b, C.welfare l s' b ≤ C.welfare l' s' b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  by_cases h : (E s).ParetoEfficient (alloc l s)
  · exact Or.inl (h.equilibrium_after_redistribution hu hc hcont hint)
  · right
    unfold Economy.ParetoEfficient at h
    push Not at h
    obtain ⟨y, hy, hdom, b₀, hb₀⟩ := h hf
    refine ⟨y, hy, fun l' h1 h2 => ?_⟩
    have hS : C.Superior l' l := superior_of_paretoBetter ⟨fun s' b => by
      by_cases hs : s' = s
      · subst hs; exact (hown b).trans ((hdom b).trans (h1 b))
      · exact h2 s' hs b, s, b₀, (hown b₀).trans_lt (hb₀.trans_le (h1 b₀))⟩
    exact ⟨hS, fun hf' => not_justified_of_superior hf' hS⟩

end Markets

open Classical in

theorem deposits_superior {early : C.State → W.Being → Prop} {x y x' y' : ℝ}
    (hl : ∀ s, ∀ b ∈ G, C.welfare l s b = if early s b then x else y)
    (hl' : ∀ s, ∀ b ∈ G, C.welfare l' s b = if early s b then x' else y')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (h2 : x' ≤ y') (h3 : y' ≤ y)
    (hgain : (y - y') * ∑ i ∈ (posG C G).filter (fun i => ¬ early i.1 i.2), wtP C i <
      (x' - x) * ∑ i ∈ (posG C G).filter (fun i => early i.1 i.2), wtP C i) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hsum : ∑ i ∈ posG C G, wtP C i * lev C l i < ∑ i ∈ posG C G, wtP C i * lev C l' i := by
    rw [← Finset.sum_filter_add_sum_filter_not (posG C G) (fun i => early i.1 i.2) fun i => wtP C i * lev C l i,
      ← Finset.sum_filter_add_sum_filter_not (posG C G) (fun i => early i.1 i.2) fun i => wtP C i * lev C l' i]
    have e : ∀ (m : C.Law) (a c : ℝ), (∀ s, ∀ b ∈ G, C.welfare m s b = if early s b then a else c) →
        ∑ i ∈ (posG C G).filter (fun i => early i.1 i.2), wtP C i * lev C m i =
          a * ∑ i ∈ (posG C G).filter (fun i => early i.1 i.2), wtP C i ∧
        ∑ i ∈ (posG C G).filter (fun i => ¬ early i.1 i.2), wtP C i * lev C m i =
          c * ∑ i ∈ (posG C G).filter (fun i => ¬ early i.1 i.2), wtP C i := fun m a c hm => by
      constructor <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i hi => ?_ <;>
        have hi' := Finset.mem_filter.1 hi <;> dsimp only [lev] <;>
        rw [hm i.1 i.2 (Finset.mem_product.1 hi'.1).2]
      · rw [ite_eq_left hi'.2]; ring
      · rw [ite_eq_right hi'.2]; ring
    rw [(e l x y hl).1, (e l x y hl).2, (e l' x' y' hl').1, (e l' x' y' hl').2]
    linarith
  refine superior_of_exchange (fun _ => ()) (lev C l) hout (fun φ _ => le_rfl) ?_ (fun k => ?_) (Or.inl ⟨(), ?_⟩)
  · rintro ⟨s, a⟩ ha ⟨s', b⟩ hb _ (hi : C.welfare l s a < C.welfare l' s a) (hj : C.welfare l' s' b < C.welfare l s' b)
    show C.welfare l s a ≤ C.welfare l' s' b ∧ C.welfare l' s a ≤ C.welfare l s' b
    rw [hl s a (Finset.mem_product.1 ha).2, hl' s a (Finset.mem_product.1 ha).2] at hi ⊢
    rw [hl s' b (Finset.mem_product.1 hb).2, hl' s' b (Finset.mem_product.1 hb).2] at hj ⊢
    split_ifs at * <;> constructor <;> linarith
  · simpa using hsum.le
  · simpa using hsum

theorem same_payoffs_same_act {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    (h : ∀ a, C.payoffIf l' s b a = C.payoffIf l s b a) {a : C.Action} (ha : ∀ a', a' ≠ a → C.payoffIf l s b a' < C.payoffIf l s b a) :
    C.act l s b = a ∧ C.act l' s b = a := by
  constructor <;> by_contra hne
  · exact act_ne_of_lt hb hs (ha _ hne) rfl
  · have h1 := ha _ hne
    rw [← h, ← h a] at h1
    exact act_ne_of_lt hb hs h1 rfl

theorem common_cost_superior {B : W.Being → Prop} {base κ : W.Being → ℝ} {c c' : ℝ} (hc : c' < c)
    (hl : ∀ s b, B b → C.welfare l s b = base b - κ b * c) (hl' : ∀ s b, B b → C.welfare l' s b = base b - κ b * c')
    (hκ : ∀ b, B b → 0 ≤ κ b) (hout : ∀ s b, ¬ B b → C.welfare l s b ≤ C.welfare l' s b) (s₀ : C.State)
    (hs : ∃ b, B b ∧ 0 < κ b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨b₀, hb₀, hκ₀⟩ := hs
  have h : C.Superior l' l := superior_of_paretoBetter ⟨fun s b => by
    by_cases hb : B b
    · rw [hl s b hb, hl' s b hb]; nlinarith [mul_le_mul_of_nonneg_left hc.le (hκ b hb)]
    · exact hout s b hb, s₀, b₀, by rw [hl s₀ b₀ hb₀, hl' s₀ b₀ hb₀]; nlinarith [mul_lt_mul_of_pos_left hc hκ₀]⟩
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

open Classical in

theorem victim_alike (hE : C.EqualBadChance) {k k' v v' : W.Being} (hk : W.actor k) (hk' : W.actor k') {lo hi : ℝ}
    (h : ∀ s, C.welfare l s v = if C.bad s k then lo else hi) (h' : ∀ s, C.welfare l' s v' = if C.bad s k' then lo else hi) :
    C.expWelfare l v = C.expWelfare l' v' := by
  unfold Contract.expWelfare
  simp only [h, h']
  exact Contract.same_chance hE hk hk' lo hi

section Needed

open SmallTable

noncomputable def wO (a b a' b' : ℝ) : Bool → Fin 3 → Fin 5 → ℝ := fun l _ x =>
  if x = 0 then (if l then a' else a) else if x = 1 then (if l then b' else b) else 5

theorem two_levels (a b a' b' : ℝ) :
    (mk (wO a b a' b')).Prefers true false ↔ min a b ≤ min a' b' ∧ a + b ≤ a' + b' :=
  pair_exact (C := mk (wO a b a' b')) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (by decide) rfl ⟨(0 : Fin 3), Finset.mem_univ _⟩
    (fun s => by show wO a b a' b' false s 0 = a; simp [wO]) (fun s => by show wO a b a' b' false s 1 = b; simp [wO])
    (fun s => by show wO a b a' b' true s 0 = a'; simp [wO]) (fun s => by show wO a b a' b' true s 1 = b'; simp [wO])
    fun s c hc hc' => by show wO a b a' b' false s c = wO a b a' b' true s c; simp [wO, hc, hc']

theorem order_needed : ¬ (mk (wO 2 9 1 10)).Prefers true false ∧ ¬ (mk (wO 2 9 1 11)).Prefers true false := by
  constructor <;> rw [two_levels] <;> norm_num [min_def]

theorem total_needed : ¬ (mk (wO 9 2 6 3)).Prefers true false := by rw [two_levels]; norm_num [min_def]

theorem both_enough : (mk (wO 9 2 8 3)).Prefers true false := by rw [two_levels]; norm_num [min_def]

end Needed

end Lex.BareDeals
