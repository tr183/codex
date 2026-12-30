import Lex.BareAnyTwo
import Lex.BareTwoLaws
import Lex.Property
import Lex.PropertyII
import Lex.IPII
import Lex.Cyberspace
import Lex.GlobalGoods
import Lex.Profession
import Lex.AIGovernance
import Lex.PremiseFacts

namespace Lex.BareGoods

open Finset Filter Contract ExchangeMoves FiniteLots

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being}

theorem value_split [DecidableEq W.Being] {T : ℕ} (hT : S ⊆ W.upto T) (φ : ℝ → ℝ) (m : C.Law) :
    C.value T φ m = ∑ s ∈ C.states, (∑ b ∈ S, C.prob s * C.chance b * φ (C.welfare m s b) +
      ∑ b ∈ W.upto T \ S, C.prob s * C.chance b * φ (C.welfare m s b)) := by
  unfold Contract.value
  exact Finset.sum_congr rfl fun s _ => by rw [add_comm, Finset.sum_sdiff hT]

structure StateByState (C : Contract W) (S : Finset W.Being) (l l' : C.Law) : Prop where
  out : ∀ s b, b ∉ S → C.welfare l s b ≤ C.welfare l' s b
  borne : ∀ s, ∀ b ∈ S, ∀ b' ∈ S, C.welfare l s b < C.welfare l' s b → C.welfare l' s b' < C.welfare l s b' →
    C.welfare l s b ≤ C.welfare l' s b' ∧ C.welfare l' s b ≤ C.welfare l s b'
  total : ∀ s, ∑ b ∈ S, C.chance b * C.welfare l s b ≤ ∑ b ∈ S, C.chance b * C.welfare l' s b

theorem StateByState.weak (h : StateByState C S l l') (s : C.State) :
    Weak S (fun b => C.prob s * C.chance b) (C.welfare l' s) (C.welfare l s) :=
  exchange_weak (fun b _ => (C.weight_pos s b).le) (h.borne s) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.total s) (C.prob_pos s).le)

theorem prefers_of_states (h : StateByState C S l l') : C.Prefers l' l := by
  classical
  refine Contract.Prefers.of_ge (S.sup W.gen) fun T hT φ hφ => ?_
  have hsub : S ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  rw [value_split hsub, value_split hsub]
  refine Finset.sum_le_sum fun s _ => add_le_add (h.weak s φ hφ) (Finset.sum_le_sum fun b hb => ?_)
  exact mul_le_mul_of_nonneg_left (hφ.1 (h.out s b (Finset.mem_sdiff.1 hb).2)) (C.weight_pos s b).le

theorem superior_of_states (h : StateByState C S l l')
    (hs : ∃ s, ∑ b ∈ S, C.chance b * C.welfare l s b < ∑ b ∈ S, C.chance b * C.welfare l' s b ∨
      ∃ b ∈ S, C.welfare l s b < C.welfare l' s b ∧
        ∀ b' ∈ S, C.welfare l' s b' < C.welfare l s b' → C.welfare l s b < C.welfare l' s b') : C.Superior l' l := by
  classical
  obtain ⟨s₀, hs₀⟩ := hs
  have hstr : Sup S (fun b => C.prob s₀ * C.chance b) (C.welfare l' s₀) (C.welfare l s₀) := by
    refine exchange_sup (fun b _ => (C.weight_pos s₀ b).le) (h.borne s₀) ?_ ?_
    · simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.total s₀) (C.prob_pos s₀).le
    · rcases hs₀ with hlt | ⟨b, hb, h1, h2⟩
      · left
        simp only [mul_assoc, ← Finset.mul_sum]
        exact mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)
      · exact Or.inr ⟨b, hb, C.weight_pos s₀ b, h1, h2⟩
  obtain ⟨-, φ, hφ, hlt⟩ := hstr
  refine ⟨prefers_of_states h, φ, hφ, ?_⟩
  filter_upwards [eventually_ge_atTop (S.sup W.gen)] with T hT
  have hsub : S ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  rw [value_split hsub, value_split hsub]
  have hrest : ∀ s, ∑ b ∈ W.upto T \ S, C.prob s * C.chance b * φ (C.welfare l s b) ≤
      ∑ b ∈ W.upto T \ S, C.prob s * C.chance b * φ (C.welfare l' s b) := fun s => Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (hφ.1 (h.out s b (Finset.mem_sdiff.1 hb).2)) (C.weight_pos s b).le
  exact Finset.sum_lt_sum (fun s _ => add_le_add (h.weak s φ hφ) (hrest s))
    ⟨s₀, C.mem_states s₀, add_lt_add_of_lt_of_le hlt (hrest s₀)⟩

theorem not_justified_of_states (hf : l' ∈ C.feasible) (h : StateByState C S l l')
    (hs : ∃ s, ∑ b ∈ S, C.chance b * C.welfare l s b < ∑ b ∈ S, C.chance b * C.welfare l' s b ∨
      ∃ b ∈ S, C.welfare l s b < C.welfare l' s b ∧
        ∀ b' ∈ S, C.welfare l' s b' < C.welfare l s b' → C.welfare l s b < C.welfare l' s b') : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (superior_of_states h hs)

theorem states_of_level {m : C.State → ℝ} (hout : ∀ s b, b ∉ S → C.welfare l s b ≤ C.welfare l' s b)
    (hm : ∀ s, ∀ b ∈ S, C.welfare l' s b = m s)
    (ht : ∀ s, ∑ b ∈ S, C.chance b * C.welfare l s b ≤ (∑ b ∈ S, C.chance b) * m s) : StateByState C S l l' where
  out := hout
  borne s b hb b' hb' h1 h2 := by
    rw [hm s b hb] at h1 ⊢; rw [hm s b' hb'] at h2 ⊢; exact ⟨h1.le, h2.le⟩
  total s := by
    have e : ∑ b ∈ S, C.chance b * C.welfare l' s b = (∑ b ∈ S, C.chance b) * m s := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [hm s b hb]
    rw [e]; exact ht s

theorem level_superior {m : C.State → ℝ} (hout : ∀ s b, b ∉ S → C.welfare l s b ≤ C.welfare l' s b)
    (hm : ∀ s, ∀ b ∈ S, C.welfare l' s b = m s)
    (ht : ∀ s, ∑ b ∈ S, C.chance b * C.welfare l s b ≤ (∑ b ∈ S, C.chance b) * m s)
    (hlow : ∃ s, ∃ b ∈ S, C.welfare l s b < m s) : C.Superior l' l := by
  obtain ⟨s, b, hb, hlt⟩ := hlow
  refine superior_of_states (states_of_level hout hm ht) ⟨s, Or.inr ⟨b, hb, by rw [hm s b hb]; exact hlt, ?_⟩⟩
  intro b' hb' _
  rw [hm s b' hb']; exact hlt

theorem trust_states {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ} {lvl : C.Action → ℝ}
    (hP : Property.PresentOwnership C lp lt owner later u p R lvl) [DecidableEq W.Being] :
    (∀ s b, b ∉ ({owner, later} : Finset W.Being) → C.welfare lp s b ≤ C.welfare lt s b) ∧
      (∀ s, ∀ b ∈ ({owner, later} : Finset W.Being), C.welfare lt s b = u (R / 2)) ∧
      (∀ s, ∑ b ∈ ({owner, later} : Finset W.Being), C.chance b * C.welfare lp s b ≤
        (∑ b ∈ ({owner, later} : Finset W.Being), C.chance b) * u (R / 2)) ∧
      ∃ s, ∃ b ∈ ({owner, later} : Finset W.Being), C.welfare lp s b < u (R / 2) := by
  refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s => ?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact (hP.others s b hb.1 hb.2).le
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hP.trust_owner s
    · rw [Finset.mem_singleton.1 hb]; exact hP.trust_later s
  · rw [Finset.sum_pair hP.distinct, Finset.sum_pair hP.distinct, hP.owner_welfare, hP.later_welfare,
      hP.equal_chance]
    have hc := hP.range (C.act lp s owner)
    have key := hP.concave.2 (x := lvl (C.act lp s owner)) (y := R - lvl (C.act lp s owner))
      ⟨hc.1, hc.2⟩ ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at key
    rw [show 1 / 2 * lvl (C.act lp s owner) + 1 / 2 * (R - lvl (C.act lp s owner)) = R / 2 by ring] at key
    nlinarith [C.chance_pos later]
  · obtain ⟨s, -, hs⟩ := hP.runs_down
    exact ⟨s, later, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by rw [hs]; exact hP.increasing⟩

theorem takings_states {G : Finset W.Being} {lk lu : C.Law} {official : W.Being} {target : C.State → W.Being}
    {V : C.State → ℝ} {v w0 : ℝ} {w : W.Being → ℝ} (hT : Property.Takings C G lk lu official target V v w)
    (hw : ∀ b ∈ G, w b = w0) : ∃ m : C.State → ℝ,
    (∀ s b, b ∉ G → C.welfare lu s b ≤ C.welfare lk s b) ∧ (∀ s, ∀ b ∈ G, C.welfare lk s b = m s) ∧
      (∀ s, ∑ b ∈ G, C.chance b * C.welfare lu s b ≤ (∑ b ∈ G, C.chance b) * m s) ∧
      ∃ s, ∃ b ∈ G, C.welfare lu s b < m s := by
  classical
  have hn : (2 : ℝ) ≤ G.card := by exact_mod_cast hT.two
  have hn0 : (G.card : ℝ) ≠ 0 := by linarith
  obtain ⟨s₁, hs₁⟩ := (C.bad_possible official hT.official_actor).1
  refine ⟨fun s => w0 + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0,
    fun s b hb => (hT.outside s b hb).le, fun s b hb => by rw [hT.compensated s b hb, hw b hb], fun s => ?_, ?_⟩
  · have ht := hT.target_mem s
    have hch : ∀ b ∈ G, C.chance b = C.chance (target s) := fun b hb => hT.equal_chance b hb _ ht
    rw [Finset.sum_congr rfl fun b hb => by rw [hch b hb], ← Finset.mul_sum,
      Finset.sum_congr rfl hch, Finset.sum_const, nsmul_eq_mul, mul_comm (G.card : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos _).le
    have hrest : ∀ b ∈ G.erase (target s), C.welfare lu s b =
        w0 + v + if C.bad s official ∨ 0 < V s then V s / G.card else 0 := by
      intro b hb
      rw [hT.uncompensated s b (Finset.mem_of_mem_erase hb), hw b (Finset.mem_of_mem_erase hb),
        ite_eq_right (fun h => Finset.ne_of_mem_erase hb h.2)]
      ring
    have hcard : ((G.erase (target s)).card : ℝ) = G.card - 1 := by
      rw [Finset.card_erase_of_mem ht, Nat.cast_sub (Finset.card_pos.2 ⟨_, ht⟩), Nat.cast_one]
    rw [← Finset.add_sum_erase G _ ht, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard,
      hT.uncompensated s _ ht, hw _ ht]
    have hVn : (G.card : ℝ) * (V s / G.card) = V s := by field_simp
    have hVvn : (G.card : ℝ) * ((V s - v) / G.card) = V s - v := by field_simp
    have hv := hT.parcel
    by_cases hb : C.bad s official
    · simp only [hb, true_or, true_and, ite_true]
      nlinarith
    · by_cases hVv : v < V s
      · have hV0 : 0 < V s := lt_trans hv hVv
        simp only [hb, false_or, hVv, hV0, true_and, ite_true]
        nlinarith
      · by_cases hV0 : 0 < V s
        · simp only [hb, false_or, hVv, hV0, true_and, ite_true, ite_false]
          push Not at hVv
          nlinarith
        · simp only [hb, false_or, hVv, hV0, false_and, ite_false]
          nlinarith
  · refine ⟨s₁, target s₁, hT.target_mem s₁, ?_⟩
    have := Property.bad_official_harms_target hT hs₁
    rw [hT.compensated s₁ _ (hT.target_mem s₁), hw _ (hT.target_mem s₁)] at this
    exact this

theorem exclusion_states [DecidableEq W.Being] {I M : Finset W.Being} {lo lz : C.Law} {g d mid : ℝ}
    (h : PropertyII.Exclusion C I M lo lz g d mid)
    (hgd : g * ∑ b ∈ I, C.chance b ≤ d * ∑ b ∈ M, C.chance b) : StateByState C (I ∪ M) lz lo where
  out s b hb := (h.out s b hb).le
  borne s b hb b' hb' h1 h2 := by
    have hbM : b ∈ M := (Finset.mem_union.1 hb).resolve_left fun hI => by rw [h.inc s b hI] at h1; linarith [h.hg]
    have hbI : b' ∈ I := (Finset.mem_union.1 hb').resolve_right fun hM => by rw [h.mov s b' hM] at h2; linarith [h.hd]
    have e1 := h.mov s b hbM; have e2 := h.inc s b' hbI
    have e3 := h.mov_below s b hbM; have e4 := h.inc_above s b' hbI
    exact ⟨by linarith [h.hd], by linarith [h.hg]⟩
  total s := by
    rw [Finset.sum_union h.disj, Finset.sum_union h.disj,
      Finset.sum_congr rfl fun b hb => by rw [h.inc s b hb, mul_add],
      Finset.sum_congr (s₁ := M) rfl fun b hb => by rw [h.mov s b hb, mul_sub],
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    linarith

theorem even_borne {m : ℝ} (hout : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hm : ∀ s, ∀ b ∈ S, C.welfare l' s b = m) : BareAnyTwo.Borne (C := C) (C.welfare l') (C.welfare l) := by
  intro s b s' b' h1 h2
  have hb : b ∈ S := by by_contra h; rw [hout s b h] at h1; exact lt_irrefl _ h1
  have hb' : b' ∈ S := by by_contra h; rw [hout s' b' h] at h2; exact lt_irrefl _ h2
  rw [hm s b hb] at h1 ⊢; rw [hm s' b' hb'] at h2 ⊢; exact ⟨h1.le, h2.le⟩

theorem even_prefers_iff {m : ℝ} (hout : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hm : ∀ s, ∀ b ∈ S, C.welfare l' s b = m) :
    C.Prefers l' l ↔ ∑ b ∈ S, C.chance b * C.expWelfare l b ≤ Contract.mass C * (∑ b ∈ S, C.chance b) * m := by
  rw [BareAnyTwo.prefers_iff_net hout (even_borne hout hm), BareAnyTwo.net_eq, sub_nonneg]
  have e1 : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * C.welfare l i.1 i.2 =
      ∑ b ∈ S, C.chance b * C.expWelfare l b := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold Contract.expWelfare
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * C.welfare l' i.1 i.2 =
      Contract.mass C * (∑ b ∈ S, C.chance b) * m := by
    rw [Finset.sum_product]
    unfold Contract.mass
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb => by rw [hm s b hb]
  rw [e1, e2]

theorem even_superior_iff {m : ℝ} (hout : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hm : ∀ s, ∀ b ∈ S, C.welfare l' s b = m) : C.Superior l' l ↔
      ∑ b ∈ S, C.chance b * C.expWelfare l b ≤ Contract.mass C * (∑ b ∈ S, C.chance b) * m ∧
        ∃ s, ∃ b ∈ S, C.welfare l s b ≠ m := by
  classical
  rw [← even_prefers_iff hout hm]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_contra hno
    push Not at hno
    exact Contract.not_superior_of_le (l := l) (l' := l') (fun s b => by
      by_cases hb : b ∈ S
      · rw [hm s b hb, hno s b hb]
      · rw [hout s b hb]) h
  · rintro ⟨hp, s, b, hb, hne⟩
    have hn := (BareAnyTwo.prefers_iff_net hout (even_borne hout hm)).1 hp
    by_cases hlow : ∃ s, ∃ b ∈ S, C.welfare l s b < m
    · obtain ⟨s₁, b₁, hb₁, h1⟩ := hlow
      refine BareAnyTwo.superior_of_balance hout (even_borne hout hm) hn hb₁ (by rw [hm s₁ b₁ hb₁]; exact h1) ?_
      intro s' b' h2
      by_cases hb' : b' ∈ S
      · rw [hm s' b' hb']; exact h1
      · rw [hout s' b' hb'] at h2; exact absurd h2 (lt_irrefl _)
    · push Not at hlow
      exfalso
      refine absurd hn (not_le.2 ?_)
      unfold BareAnyTwo.net
      refine Finset.sum_neg' (fun i hi => ?_) ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, ?_⟩
      · obtain ⟨-, h2⟩ := Finset.mem_product.1 hi
        exact mul_nonpos_of_nonneg_of_nonpos (C.weight_pos _ _).le (by rw [hm _ _ h2]; linarith [hlow i.1 i.2 h2])
      · exact mul_neg_of_pos_of_neg (C.weight_pos _ _)
          (by rw [hm s b hb]; linarith [lt_of_le_of_ne (hlow s b hb) (Ne.symm hne)])

theorem likeStart_even {β K K' : ℝ} {t : W.Being → ℝ} (hL : PremiseFacts.LikeStart C S l β K t) (hK : K' ≤ K) :
    ∑ b ∈ S, C.chance b * C.expWelfare l b ≤ Contract.mass C * (∑ b ∈ S, C.chance b) * (β - K') := by
  have hM : 0 ≤ Contract.mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have hc : 0 ≤ ∑ b ∈ S, C.chance b := Finset.sum_nonneg fun b _ => (C.chance_pos b).le
  have e : ∑ b ∈ S, C.chance b * C.expWelfare l b = Contract.mass C * (∑ b ∈ S, C.chance b) * (β - K) := by
    have h1 : ∀ b ∈ S, C.chance b * C.expWelfare l b =
        Contract.mass C * (β - K) * C.chance b + Contract.mass C * (C.chance b * t b) := fun b hb => by
      unfold Contract.expWelfare; rw [hL.mean b hb]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hL.cancel]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM hc)

theorem ownerLiability_iff {cl : W.Being} {lB lO : C.Law} :
    Profession.OwnerLiability C cl lB lO ↔ C.ParetoBetter lO lB := by
  classical
  constructor
  · intro h
    refine ⟨fun s b => ?_, h.gain⟩
    by_cases hb : b = cl
    · rw [hb]; exact h.client s
    · exact h.rest s b hb
  · rintro ⟨h1, h2⟩
    exact ⟨fun s => h1 s cl, fun s b _ => h1 s b, h2⟩

theorem tenureGain_iff {lA lS : C.Law} {ll tn : W.Being} : PropertyII.TenureGain C lA lS ll tn ↔
    ll ≠ tn ∧ (∀ s b, C.welfare lA s b ≤ C.welfare lS s b) ∧ ∃ s, C.welfare lA s tn < C.welfare lS s tn := by
  classical
  constructor
  · intro h
    refine ⟨h.ne, fun s b => ?_, h.tenant_lt⟩
    by_cases hb : b = tn
    · rw [hb]; exact h.tenant_le s
    · by_cases hb' : b = ll
      · rw [hb']; exact h.landlord_le s
      · exact h.others_le s b hb hb'
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun s => h1 s tn, h2, fun s => h1 s ll, fun s c _ _ => h1 s c⟩

theorem harmlessUse_iff {user : W.Being} : IP.HarmlessUse C l l' user ↔ l' ∈ C.feasible ∧ C.ParetoBetter l' l ∧
    ∀ s b, b ≠ user → C.welfare l' s b = C.welfare l s b := by
  constructor
  · intro h; exact ⟨h.feasible, h.paretoBetter, h.others⟩
  · rintro ⟨h0, ⟨h1, s, b, h2⟩, h3⟩
    refine ⟨h0, h3, fun s => h1 s user, s, ?_⟩
    by_cases hb : b = user
    · rw [← hb]; exact h2
    · rw [h3 s b hb] at h2; exact absurd h2 (lt_irrefl _)

theorem misappropriation_iff [Nonempty C.State] {lN lP : C.Law} {holder : W.Being} :
    (∃ e, 0 < e ∧ IPII.Misappropriation C lN lP holder e) ↔
      (∀ s b, C.welfare lN s b ≤ C.welfare lP s b) ∧ ∀ s, C.welfare lN s holder < C.welfare lP s holder := by
  classical
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨fun s b => ?_, fun s => by linarith [h.saving s]⟩
    by_cases hb : b = holder
    · rw [hb]; linarith [h.saving s]
    · exact h.others s b hb
  · rintro ⟨h1, h2⟩
    have hne : C.states.Nonempty := ⟨Classical.arbitrary _, C.mem_states _⟩
    obtain ⟨s₀, -, hmin⟩ := Finset.exists_min_image C.states (fun s => C.welfare lP s holder - C.welfare lN s holder) hne
    exact ⟨C.welfare lP s₀ holder - C.welfare lN s₀ holder, sub_pos.2 (h2 s₀),
      ⟨fun s => by linarith [hmin s (C.mem_states s)], fun s b _ => h1 s b⟩⟩

theorem not_justified_of_better (hf : l' ∈ C.feasible) (h : C.ParetoBetter l' l) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (superior_of_paretoBetter h)

theorem commons_better {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ} {e : W.Being → ℝ}
    {κ : C.State → W.Being → ℝ} (h : Property.Commons C G lo lq A c Xs d e κ) : C.ParetoBetter lq lo := h.paretoBetter

theorem futureHarm_better {c v : W.Being} {lA lE : C.Law} (h : Profession.FutureHarm C c v lA lE) :
    C.ParetoBetter lE lA := h.paretoBetter

theorem confusion_better [Nonempty C.State] {lN lC : C.Law} {use : W.Being → ℝ} {σ : ℝ}
    (h : IPII.Confusion C lN lC use σ) (hσ : 0 < σ) (hu : ∃ b, 0 < use b) : C.ParetoBetter lC lN := by
  obtain ⟨b₀, hb₀⟩ := hu
  exact ⟨fun s b => by nlinarith [h.loss s b, mul_nonneg (h.use_nonneg b) hσ.le],
    Classical.arbitrary _, b₀, by linarith [h.loss (Classical.arbitrary _) b₀, mul_pos hb₀ hσ]⟩

theorem nonRival_better [Nonempty C.State] {lC lO : C.Law} {K : Finset W.Being} {v : ℝ}
    (h : GlobalGoods.NonRival C lC lO K v) (hK : ∃ b, b ∉ K) : C.ParetoBetter lO lC := by
  classical
  obtain ⟨b₀, hb₀⟩ := hK
  refine ⟨fun s b => ?_, Classical.arbitrary _, b₀, by linarith [h.others (Classical.arbitrary _) b₀ hb₀, h.pos]⟩
  by_cases hb : b ∈ K
  · exact (h.claimants s b hb).ge
  · linarith [h.others s b hb, h.pos]

theorem countermeasure_better [Nonempty C.State] {law : ℝ → C.Law} {U : Finset W.Being} {kmin ε w₀ k : ℝ}
    (h : Cyberspace.Countermeasure C law U kmin ε w₀) (hε : 0 < ε) (hU : U.Nonempty) (hk : kmin < k) :
    C.ParetoBetter (law kmin) (law k) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hU
  refine ⟨fun s b => ?_, Classical.arbitrary _, b₀, by
    rw [h.innocent k _ b₀ hk.le hb₀, h.innocent kmin _ b₀ le_rfl hb₀]; nlinarith⟩
  by_cases hb : b ∈ U
  · rw [h.innocent k s b hk.le hb, h.innocent kmin s b le_rfl hb]; nlinarith
  · exact (h.other k s b hk.le hb).le

theorem externality_totals {G : Finset W.Being} {lf lp : C.Law} {b : W.Being} {lvl : C.Action → ℝ}
    {π H : ℝ → ℝ} {κ qs : ℝ} (hE : MarketFailures.Externality C G lf lp b lvl π H κ qs) :
    (∀ s c, c ∉ G → C.welfare lf s c ≤ C.welfare lp s c) ∧
      (∀ s, Contract.total C G lf s ≤ Contract.total C G lp s) ∧
      ∃ s, Contract.total C G lf s < Contract.total C G lp s := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hE.actor
  refine ⟨hE.outside, fun s => ?_, s0, ?_⟩
  · rw [hE.market, hE.pigou]; linarith [hE.efficient (lvl (C.act lf s b))]
  · rw [hE.market, hE.pigou]
    have hm := MarketFailures.act_level_max hE.actor hs0 hE.level (hE.payoff s0)
    have := MarketFailures.market_inefficient hm hE.efficient (hE.smooth_payoff _) (hE.smooth_harm _) (hE.harm _)
    linarith

theorem justified_total_max {G : Finset W.Being} (hS : Shareable C G) (hj : C.Justified l) (hf : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {base : C.State → ℝ} {x y : ℝ}
    (h1 : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ base s + x) (h2 : ∀ s, base s + y ≤ ∑ b ∈ G, C.welfare l' s b) : y ≤ x := by
  by_contra hlt
  push Not at hlt
  exact IP.not_justified_of_total_lt hS hj.1 hf hout (fun s => by linarith [h1 s, h2 s]) hj

theorem least_of_justified {G : Finset W.Being} (hS : Shareable C G) (hj : C.Justified l) (hf : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {base : C.State → ℝ} {wk : IP.Work} (hu : wk.UniqueOpt)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (h1 : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ base s + wk.surplus x)
    (h2 : ∀ s, base s + wk.surplus wk.least ≤ ∑ b ∈ G, C.welfare l' s b) : x = wk.least :=
  by_contra fun hne => absurd (justified_total_max hS hj hf hout h1 h2)
    (not_le.2 (IP.Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx.1 hne))

theorem least_of_family {G : Finset W.Being} {pol : ℝ → C.Law} {policy : C.Law → ℝ} {base : C.State → ℝ} {wk : IP.Work}
    (hF : IP.PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) (hS : Shareable C G) (hj : C.Justified l)
    (hu : wk.UniqueOpt) : policy l = wk.least := by
  have hl : wk.least ∈ Set.Icc (0 : ℝ) 1 := ⟨IP.Work.least_nonneg, IP.Work.least_le_one hu.prof_pos hu.le_one⟩
  exact least_of_justified hS hj (hF.pol_feasible _ hl)
    (fun s b hb => (hF.outside l hj.1 _ (hF.pol_feasible _ hl) s b hb).le) hu (hF.policy_mem l hj.1)
    (hF.total_le l hj.1) fun s => (hF.total_pol _ hl s).ge

section Runs

variable {ι : Type*} {U : Finset ι} {x c h : ι → ℝ} {p : ℝ}

theorem threshold_iff : (∃ τ : ℝ, AIGovernance.best U c h p = U.filter fun u => τ ≤ x u) ↔
    ∀ u ∈ U, ∀ v ∈ U, c u < p * h u → x u ≤ x v → c v < p * h v := by
  constructor
  · rintro ⟨τ, hτ⟩ u hu v hv h1 h2
    have h3 : u ∈ AIGovernance.best U c h p := Finset.mem_filter.2 ⟨hu, h1⟩
    rw [hτ] at h3
    have h4 : v ∈ U.filter fun u => τ ≤ x u := Finset.mem_filter.2 ⟨hv, (Finset.mem_filter.1 h3).2.trans h2⟩
    rw [← hτ] at h4
    exact (Finset.mem_filter.1 h4).2
  · intro hK
    rcases (AIGovernance.best U c h p).eq_empty_or_nonempty with he | hne
    · refine ⟨∑ u ∈ U, |x u| + 1, ?_⟩
      rw [he, eq_comm, Finset.filter_eq_empty_iff]
      intro u hu hle
      have : |x u| ≤ ∑ v ∈ U, |x v| :=
        Finset.single_le_sum (f := fun v => |x v|) (fun v _ => abs_nonneg _) hu
      linarith [le_abs_self (x u)]
    · refine ⟨(AIGovernance.best U c h p).inf' hne x, ?_⟩
      ext u
      constructor
      · intro hu
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, Finset.inf'_le x hu⟩
      · intro hu
        obtain ⟨hU, hle⟩ := Finset.mem_filter.1 hu
        obtain ⟨u₀, hu₀, he⟩ := Finset.exists_mem_eq_inf' hne x
        rw [he] at hle
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu₀
        exact Finset.mem_filter.2 ⟨hU, hK u₀ h1 u hU h2 hle⟩

theorem threshold_best [DecidableEq ι]
    (hK : ∀ u ∈ U, ∀ v ∈ U, c u < p * h u → x u ≤ x v → c v < p * h v) : ∃ τ : ℝ, ∀ R : Finset ι,
    Bottlenecks.ctrlLoss U (U.filter fun u => τ ≤ x u) c h p ≤ Bottlenecks.ctrlLoss U R c h p := by
  obtain ⟨τ, hτ⟩ := threshold_iff.2 hK
  exact ⟨τ, fun R => hτ ▸ AIGovernance.best_optimal U R c h p⟩

theorem sign_of_netRises (hK : AIGovernance.NetRises x c h p) :
    ∀ u ∈ U, ∀ v ∈ U, c u < p * h u → x u ≤ x v → c v < p * h v := fun u _ v _ h1 h2 => by
  have := hK u v h2; linarith

example : (∃ τ : ℝ, AIGovernance.best (Finset.univ : Finset (Fin 3)) (fun _ => 0) ![1, 5, 3] 1 =
      Finset.univ.filter fun u => τ ≤ (![1, 2, 3] : Fin 3 → ℝ) u) ∧
    ¬ AIGovernance.NetRises (![1, 2, 3] : Fin 3 → ℝ) (fun _ => 0) ![1, 5, 3] 1 := by
  constructor
  · refine threshold_iff.2 fun u _ v _ _ _ => ?_
    fin_cases v <;> norm_num
  · intro hK
    have := hK 1 2 (by norm_num)
    norm_num at this

end Runs

theorem evaluation_waste (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c : ℝ} {d e : W.Being}
    {att : C.State → Prop} (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H))
    (hE₁ : ∀ s b, E₁.exposed s b ↔ att s ∧ C.bad s d) (hE₂ : ∀ s b, E₂.exposed s b ↔ att s ∧ C.bad s d ∧ C.bad s e)
    (hT : ∀ s, att s → C.bad s d → C.bad s e) (hc : 0 < c) (hp1 : E₁.p < 1) : C.Superior l₁ l₂ := by
  have hp : E₂.p = E₁.p := Concentration.exposure_p_eq E₁ E₂ fun s b => by
    rw [hE₂, hE₁]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hT s h.1 h.2⟩⟩
  exact Bottlenecks.same_holder_superior E₁ E₂ h₁ h₂ hp hc hp1

theorem not_created {cr : W.Being} {create abstain : C.Action} {s : C.State} (ha : W.actor cr) (hs : C.selfish s cr)
    (hlt : C.payoffIf l s cr create < C.payoffIf l s cr abstain) : C.act l s cr ≠ create := by
  intro he
  have hi := C.self_interest l s cr ha hs abstain
  rw [he] at hi
  linarith

theorem court_of_reach {G : Cyberspace.Geography W} {lvl : G.Polity → C.Level}
    (hR : ∀ j b, G.Enforceable j b → b ∈ C.scope (lvl j)) {pol : G.Site → G.Polity} (hP : G.Partition pol)
    {b : W.Being} (hb : (G.hw b).Nonempty) : ∃ j, b ∈ C.scope (lvl j) :=
  let ⟨x, hx⟩ := hb
  ⟨pol x, hR _ b (Cyberspace.Geography.enforceable_pol hP hx)⟩

theorem vote_iff {j : C.Level} {k : W.Being} {here : Prop} (h : k ∈ C.scope j ↔ here) (task : C.Task) (E : Finset W.Being) :
    k ∈ Contract.electorate C task j E ↔ k ∈ E ∧ k ∈ C.affected task ∧ here ∧ W.party k := by
  classical
  simp only [Contract.electorate, Finset.mem_filter]
  rw [h]

namespace Models

open Freedom.Small

noncomputable def shareW : Bool → S4 → B3 → ℝ
  | false, _, b => if b = 0 then 9 else if b = 1 then 1 else 0
  | true, _, b => if b = 2 then 0 else 5

noncomputable abbrev shareM : Contract world3 := mk Bool Set.univ shareW (freeR 0)

theorem share_superior : shareM.Superior true false :=
  level_superior (C := shareM) (S := {0, 1}) (m := fun _ => 5)
    (fun s b hb => by
      fin_cases b
      · exact absurd (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
      · exact absurd (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
      · show shareW false s 2 ≤ shareW true s 2
        norm_num [shareW])
    (fun s b hb => by
      show shareW true s b = 5
      fin_cases b
      · norm_num [shareW]
      · norm_num [shareW]
      · exact absurd hb (by decide))
    (fun s => by
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      show chance3 0 * shareW false s 0 + chance3 1 * shareW false s 1 ≤ (chance3 0 + chance3 1) * 5
      norm_num [chance3, shareW])
    ⟨((0 : Fin 2), (0 : Fin 2)), (1 : Fin 3), by decide, by
      show shareW false (0, 0) 1 < 5
      norm_num [shareW]⟩

example : ¬ shareM.Justified false := fun h => h.2 true (Set.mem_univ _) share_superior

theorem share_even : shareM.Superior true false ↔
    ∑ b ∈ ({0, 1} : Finset (Fin 3)), shareM.chance b * shareM.expWelfare false b ≤
      Contract.mass shareM * (∑ b ∈ ({0, 1} : Finset (Fin 3)), shareM.chance b) * 5 ∧
      ∃ s, ∃ b ∈ ({0, 1} : Finset (Fin 3)), shareM.welfare false s b ≠ 5 :=
  even_superior_iff (C := shareM) (S := {0, 1}) (m := 5)
    (fun s b hb => by
      fin_cases b
      · exact absurd (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
      · exact absurd (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
      · show shareW true s 2 = shareW false s 2
        norm_num [shareW])
    (fun s b hb => by
      show shareW true s b = 5
      fin_cases b
      · norm_num [shareW]
      · norm_num [shareW]
      · exact absurd hb (by decide))

example : ∑ b ∈ ({0, 1} : Finset (Fin 3)), shareM.chance b * shareM.expWelfare false b ≤
    Contract.mass shareM * (∑ b ∈ ({0, 1} : Finset (Fin 3)), shareM.chance b) * 5 := (share_even.1 share_superior).1

noncomputable def growW : Bool → S4 → B3 → ℝ
  | false, _, b => if b = 0 then 11 else if b = 1 then 1 else 0
  | true, _, b => if b = 2 then 0 else 5

theorem total_needed : ¬ (mk Bool Set.univ growW (freeR 0)).Superior true false :=
  not_superior_mk ⟨id, chooser_id, by
    unfold V3
    simp only [growW, id]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

end Models

end Lex.BareGoods
