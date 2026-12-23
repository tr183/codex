import Lex.Assemble
import Lex.Axioms

open Finset

namespace Lex.EqualRights

open Contract

variable {W : World} (C : Contract W)

section Tools

variable {C}

theorem not_superior_of_value_le {l l' : C.Law}
    (h : ∀ φ, Chooser φ → ∀ T, C.value T φ l' ≤ C.value T φ l) : ¬ C.Superior l' l := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (h φ hφ T) (not_le.2 hT)

theorem chooser_mid {φ : ℝ → ℝ} (hφ : Chooser φ) (x y : ℝ) : (φ x + φ y) / 2 ≤ φ ((x + y) / 2) := by
  have h := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  calc (φ x + φ y) / 2 = 1 / 2 * φ x + 1 / 2 * φ y := by ring
    _ ≤ φ (1 / 2 * x + 1 / 2 * y) := h
    _ = φ ((x + y) / 2) := by congr 1; ring

theorem min_mid_strict {x y : ℝ} (hxy : x ≠ y) :
    (min x ((x + y) / 2) + min y ((x + y) / 2)) / 2 < min ((x + y) / 2) ((x + y) / 2) := by
  rw [min_self]
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith)]; linarith
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]; linarith

end Tools

structure NonRival (r : W.Right) : Prop where
  grant : ∀ l ∈ C.feasible, ∀ b, W.capable b r → ¬ C.holds l b r →
    ∃ l' ∈ C.feasible, (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) ∧
      (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s b < C.welfare l' s b

variable {C}

theorem holds_of_nonRival {l : C.Law} (h : C.Justified l) {r : W.Right} (hr : NonRival C r) {b : W.Being}
    (hb : W.capable b r) : C.holds l b r := by
  by_contra hn
  obtain ⟨l', hl', hothers, hself, s, hs⟩ := hr.grant l h.1 b hb hn
  refine h.efficient ⟨l', hl', fun s' c => ?_, s, b, hs⟩
  by_cases hc : c = b
  · subst hc; exact hself s'
  · exact hothers s' c hc

theorem equalRights_of_nonRival {l : C.Law} (h : C.Justified l) (hp : ∀ r, NonRival C r) : C.EqualRights l :=
  fun r _ _ hb hb' => iff_of_true (holds_of_nonRival h (hp r) hb) (holds_of_nonRival h (hp r) hb')

open Classical

variable (C) in

def Mirrors (b b' : W.Being) (l m : C.Law) : Prop :=
  ∃ τ : C.State ≃ C.State, (∀ s, C.prob (τ s) = C.prob s) ∧
    ∀ s c, C.welfare m (τ s) (Equiv.swap b b' c) = C.welfare l s c

variable (C) in

def Shares (l m lsh : C.Law) : Prop :=
  ∀ s c, C.welfare lsh s c = (C.welfare l s c + C.welfare m s c) / 2

variable (C) in

structure Interchangeable (b b' : W.Being) : Prop where
  chance_eq : C.chance b = C.chance b'
  mirror : ∀ l ∈ C.feasible, ∃ m ∈ C.feasible, Mirrors C b b' l m ∧ ∃ lsh ∈ C.feasible, Shares C l m lsh

variable (C) in

def Decisive (r : W.Right) (b b' : W.Being) : Prop :=
  ∀ l ∈ C.feasible, (C.holds l b r ↔ ¬ C.holds l b' r) → C.expWelfare l b ≠ C.expWelfare l b'

theorem swap_mem_upto {b b' : W.Being} {T : ℕ} (hb : W.gen b ≤ T) (hb' : W.gen b' ≤ T) (c : W.Being) :
    c ∈ W.upto T ↔ Equiv.swap b b' c ∈ W.upto T := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; simp only [World.mem_upto]; exact iff_of_true hb hb'
  · rw [h2]; simp only [World.mem_upto]; exact iff_of_true hb' hb
  · exact Iff.rfl

theorem chance_swap {b b' : W.Being} (hc : C.chance b = C.chance b') (c : W.Being) :
    C.chance (Equiv.swap b b' c) = C.chance c := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hc]
  · rw [h2, hc]
  · rfl

theorem value_mirror {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law} (hm : Mirrors C b b' l m)
    (φ : ℝ → ℝ) {T : ℕ} (hb : W.gen b ≤ T) (hb' : W.gen b' ≤ T) : C.value T φ m = C.value T φ l := by
  obtain ⟨τ, hτ, hw⟩ := hm
  unfold Contract.value
  symm
  refine Finset.sum_equiv τ (fun s => iff_of_true (C.mem_states _) (C.mem_states _)) (fun s _ => ?_)
  refine Finset.sum_equiv (Equiv.swap b b') (fun c => swap_mem_upto hb hb' c) (fun c _ => ?_)
  rw [hτ, chance_swap hc, hw]

theorem term_le {l m lsh : C.Law} (hs : Shares C l m lsh) {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State)
    (c : W.Being) :
    (C.prob s * C.chance c * φ (C.welfare l s c) + C.prob s * C.chance c * φ (C.welfare m s c)) / 2 ≤
      C.prob s * C.chance c * φ (C.welfare lsh s c) := by
  rw [hs s c]
  calc (C.prob s * C.chance c * φ (C.welfare l s c) + C.prob s * C.chance c * φ (C.welfare m s c)) / 2
      = C.prob s * C.chance c * ((φ (C.welfare l s c) + φ (C.welfare m s c)) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (chooser_mid hφ _ _) (weight_pos s c).le

theorem value_shares_ge {l m lsh : C.Law} (hs : Shares C l m lsh) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    (C.value T φ l + C.value T φ m) / 2 ≤ C.value T φ lsh := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun c _ => term_le hs hφ s c

theorem value_shares_gt {l m lsh : C.Law} (hs : Shares C l m lsh) {φ : ℝ → ℝ} (hφ : Chooser φ) {s₀ : C.State}
    {c₀ : W.Being}
    (hstr : (φ (C.welfare l s₀ c₀) + φ (C.welfare m s₀ c₀)) / 2 <
      φ ((C.welfare l s₀ c₀ + C.welfare m s₀ c₀) / 2))
    {T : ℕ} (hT : W.gen c₀ ≤ T) : (C.value T φ l + C.value T φ m) / 2 < C.value T φ lsh := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun c _ => term_le hs hφ s c
  · rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_lt_sum (fun c _ => term_le hs hφ s₀ c) ⟨c₀, W.mem_upto.2 hT, ?_⟩
    rw [hs s₀ c₀]
    calc (C.prob s₀ * C.chance c₀ * φ (C.welfare l s₀ c₀) +
          C.prob s₀ * C.chance c₀ * φ (C.welfare m s₀ c₀)) / 2
        = C.prob s₀ * C.chance c₀ * ((φ (C.welfare l s₀ c₀) + φ (C.welfare m s₀ c₀)) / 2) := by ring
      _ < _ := mul_lt_mul_of_pos_left hstr (weight_pos s₀ c₀)

theorem prefers_shares {b b' : W.Being} (hc : C.chance b = C.chance b') {l m lsh : C.Law}
    (hm : Mirrors C b b' l m) (hs : Shares C l m lsh) : C.Prefers lsh l := by
  refine Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun T hT φ hφ => ?_⟩
  have h := value_shares_ge hs hφ T
  rw [value_mirror hc hm φ (le_of_max_le_left hT) (le_of_max_le_right hT)] at h
  linarith

theorem superior_shares {b b' : W.Being} (hc : C.chance b = C.chance b') {l m lsh : C.Law}
    (hm : Mirrors C b b' l m) (hs : Shares C l m lsh) (hne : ∃ s c, C.welfare l s c ≠ C.welfare m s c) :
    C.Superior lsh l := by
  refine ⟨prefers_shares hc hm hs, ?_⟩
  obtain ⟨s₀, c₀, hne⟩ := hne
  refine ⟨fun z => min z ((C.welfare l s₀ c₀ + C.welfare m s₀ c₀) / 2), chooser_min _, ?_⟩
  refine Filter.eventually_atTop.2 ⟨max (max (W.gen b) (W.gen b')) (W.gen c₀), fun T hT => ?_⟩
  have hT1 : max (W.gen b) (W.gen b') ≤ T := le_of_max_le_left hT
  have h := value_shares_gt hs (chooser_min _) (min_mid_strict hne) (le_of_max_le_right hT)
  rw [value_mirror hc hm _ (le_of_max_le_left hT1) (le_of_max_le_right hT1)] at h
  linarith

theorem value_shares_id {l m lsh : C.Law} (hs : Shares C l m lsh) (T : ℕ) :
    C.value T id lsh = (C.value T id l + C.value T id m) / 2 := by
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [id, hs s c]
  ring

theorem fare_alike {l : C.Law} (h : C.Justified l) {b b' : W.Being} (hp : Interchangeable C b b') :
    ∃ τ : C.State ≃ C.State, (∀ s, C.prob (τ s) = C.prob s) ∧
      ∀ s c, C.welfare l (τ s) (Equiv.swap b b' c) = C.welfare l s c := by
  obtain ⟨m, -, hmir, lsh, hlsh, hs⟩ := hp.mirror l h.1
  have heq : ∀ s c, C.welfare l s c = C.welfare m s c := by
    by_contra hne
    push Not at hne
    exact h.2 lsh hlsh (superior_shares hp.chance_eq hmir hs hne)
  obtain ⟨τ, hτ, hw⟩ := hmir
  exact ⟨τ, hτ, fun s c => by rw [heq, hw]⟩

theorem same_odds {l : C.Law} (h : C.Justified l) {b b' : W.Being} (hp : Interchangeable C b b')
    (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b') := by
  obtain ⟨τ, hτ, hw⟩ := fare_alike h hp
  refine Finset.sum_equiv τ (fun s => iff_of_true (C.mem_states _) (C.mem_states _)) (fun s _ => ?_)
  have h1 := hw s b
  rw [Equiv.swap_apply_left] at h1
  rw [hτ, h1]

theorem expWelfare_eq {l : C.Law} (h : C.Justified l) {b b' : W.Being} (hp : Interchangeable C b b') :
    C.expWelfare l b = C.expWelfare l b' :=
  same_odds h hp id

theorem holds_iff_of_rival {l : C.Law} (h : C.Justified l) {r : W.Right} {b b' : W.Being}
    (hp : Interchangeable C b b') (hd : Decisive C r b b') : C.holds l b r ↔ C.holds l b' r := by
  by_contra hne
  exact hd l h.1 (by tauto) (expWelfare_eq h hp)

theorem not_interchangeable_of_unequal {l : C.Law} (h : C.Justified l) {r : W.Right} {b b' : W.Being}
    (hd : Decisive C r b b') (hne : ¬ (C.holds l b r ↔ C.holds l b' r)) : ¬ Interchangeable C b b' :=
  fun hp => hne (holds_iff_of_rival h hp hd)

theorem interchangeable_refl (b : W.Being) : Interchangeable C b b :=
  ⟨rfl, fun l hl => ⟨l, hl, ⟨Equiv.refl _, fun _ => rfl, fun s c => by simp⟩, l, hl, fun s c => by ring⟩⟩

theorem Interchangeable.symm {b b' : W.Being} (hp : Interchangeable C b b') : Interchangeable C b' b :=
  ⟨hp.chance_eq.symm, fun l hl => by
    obtain ⟨m, hm, ⟨τ, hτ, hw⟩, lsh, hlsh, hs⟩ := hp.mirror l hl
    exact ⟨m, hm, ⟨τ, hτ, fun s c => by rw [Equiv.swap_comm]; exact hw s c⟩, lsh, hlsh, hs⟩⟩

theorem decisive_refl (r : W.Right) (b : W.Being) : Decisive C r b b :=
  fun _ _ h => absurd h (by tauto)

theorem Decisive.symm {r : W.Right} {b b' : W.Being} (hd : Decisive C r b b') : Decisive C r b' b :=
  fun l hl h => (hd l hl (by tauto)).symm

variable (C) in

def RivalFair (r : W.Right) : Prop :=
  ∀ b b', W.capable b r → W.capable b' r → Interchangeable C b b' ∧ Decisive C r b b'

variable (C) in

structure Premise : Prop where
  each : ∀ r, NonRival C r ∨ RivalFair C r

theorem equalRights {l : C.Law} (h : C.Justified l) (hp : Premise C) : C.EqualRights l := by
  intro r b b' hb hb'
  rcases hp.each r with hn | hf
  · exact iff_of_true (holds_of_nonRival h hn hb) (holds_of_nonRival h hn hb')
  · obtain ⟨hi, hd⟩ := hf b b' hb hb'
    exact holds_iff_of_rival h hi hd

variable (C) in

structure PremiseAmong (alike : W.Being → W.Being → Prop) : Prop where
  each : ∀ r, NonRival C r ∨ ∀ b b', W.capable b r → W.capable b' r → alike b b' →
    Interchangeable C b b' ∧ Decisive C r b b'

theorem equalRightsAmong {alike : W.Being → W.Being → Prop} {l : C.Law} (h : C.Justified l)
    (hp : PremiseAmong C alike) : EqualRightsAmong C alike l := by
  intro r b b' hb hb' ha
  rcases hp.each r with hn | hf
  · exact iff_of_true (holds_of_nonRival h hn hb) (holds_of_nonRival h hn hb')
  · obtain ⟨hi, hd⟩ := hf b b' hb hb' ha
    exact holds_iff_of_rival h hi hd

theorem equalRightsAmong_top {l : C.Law} : EqualRightsAmong C (fun _ _ => True) l ↔ C.EqualRights l :=
  ⟨fun h r b b' hb hb' => h r b b' hb hb' trivial, fun h r b b' hb hb' _ => h r b b' hb hb'⟩

theorem Premise.among (hp : Premise C) : PremiseAmong C (fun _ _ => True) :=
  ⟨fun r => (hp.each r).imp id fun hf b b' hb hb' _ => hf b b' hb hb'⟩

theorem copies_single {b : W.Being} (hb : W.Single b ∨ W.kind b = .animal) : copies b = 1 :=
  hb.elim Contract.copies_of_single Contract.copies_animal

theorem chance_eq_iff_copies_eq {b b' : W.Being} (hb : W.kind b ≠ .animal) (hb' : W.kind b' ≠ .animal) :
    C.chance b = C.chance b' ↔ copies b = copies b' := by
  have e := C.persons_equal b b' hb hb'
  have h1 := copies_mul_chance (C := C) b
  have h2 := copies_mul_chance (C := C) b'
  have q1 : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  constructor
  · intro hc
    have : (copies b : ℝ) * C.chance b = copies b' * C.chance b := by rw [h1, e, ← h2, hc]
    exact_mod_cast mul_right_cancel₀ (C.chance_pos b).ne' this
  · intro hk
    have : (copies b : ℝ) * C.chance b = copies b * C.chance b' := by rw [h1, e, ← h2, hk]
    exact mul_left_cancel₀ q1.ne' this

theorem chance_animal_le {a i : W.Being} (ha : W.kind a = .animal) (hi : W.kind i = .human) (hsi : W.Single i) :
    C.chance a ≤ C.chance i := by
  have h1 := copies_mul_chance (C := C) a
  have h2 := copies_mul_chance (C := C) i
  rw [copies_single (Or.inr ha), Nat.cast_one, one_mul] at h1
  rw [copies_single (Or.inl hsi), Nat.cast_one, one_mul] at h2
  rw [h1, h2]
  exact C.animal_lower a i ha hi

theorem lineage_weight (L : W.Lineage) (φ : ℝ → ℝ) (f : W.Being → ℝ) (x : ℝ)
    (hf : ∀ c, W.lineage c = L → f c = x) :
    ∑ c ∈ (W.finite_lineage L).toFinset, C.chance c * φ (f c) = C.standing L * φ x := by
  rw [← C.standing_split, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c hc => by rw [hf c ((Set.Finite.mem_toFinset _).1 hc)]

variable (C) in

noncomputable def badChance (b : W.Being) : ℝ := ∑ s ∈ C.states.filter (C.bad · b), C.prob s

theorem badChance_eq (hE : C.EqualBadChance) {b b' : W.Being} (hb : W.actor b) (hb' : W.actor b') : badChance C b = badChance C b' :=
  hE b b' hb hb'

theorem badChance_of_not_actor {b : W.Being} (hb : ¬ W.actor b) : badChance C b = 0 := by
  unfold badChance
  rw [Finset.sum_eq_zero]
  intro s hs
  exact absurd (C.bad_actor s b (Finset.mem_filter.1 hs).2) hb

variable (C) in

noncomputable def mass (T : ℕ) (E : C.State → W.Being → Prop) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, if E s b then C.prob s * C.chance b else 0

theorem mass_bad (hE : C.EqualBadChance) (T : ℕ) (π : W.Being → Prop) {b₀ : W.Being} (h₀ : W.actor b₀) :
    mass C T (fun s b => C.bad s b ∧ π b) * ∑ s ∈ C.states, C.prob s =
      badChance C b₀ * mass C T (fun _ b => W.actor b ∧ π b) := by
  have hm1 : mass C T (fun s b => C.bad s b ∧ π b) =
      ∑ b ∈ W.upto T, badChance C b₀ * (if W.actor b ∧ π b then C.chance b else 0) := by
    unfold mass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hπ : π b
    · by_cases ha : W.actor b
      · simp only [hπ, and_true, ha, ite_true]
        rw [badChance_eq hE h₀ ha]
        unfold badChance
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
      · have hn : ∀ s, ¬ C.bad s b := fun s hb => ha (C.bad_actor s b hb)
        simp [hn, ha]
    · simp [hπ]
  have hm2 : mass C T (fun _ b => W.actor b ∧ π b) =
      (∑ s ∈ C.states, C.prob s) * ∑ b ∈ W.upto T, (if W.actor b ∧ π b then C.chance b else 0) := by
    unfold mass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [hm1, hm2, ← Finset.mul_sum]
  ring

theorem bad_given_eq (hE : C.EqualBadChance) (T : ℕ) (π π' : W.Being → Prop) {b₀ : W.Being} (h₀ : W.actor b₀)
    (hπ : 0 < mass C T (fun _ b => W.actor b ∧ π b)) (hπ' : 0 < mass C T (fun _ b => W.actor b ∧ π' b)) :
    mass C T (fun s b => C.bad s b ∧ π b) / mass C T (fun _ b => W.actor b ∧ π b) =
      mass C T (fun s b => C.bad s b ∧ π' b) / mass C T (fun _ b => W.actor b ∧ π' b) := by
  have e1 := mass_bad (C := C) hE T π h₀
  have e2 := mass_bad (C := C) hE T π' h₀
  have hZ : (∑ s ∈ C.states, C.prob s) ≠ 0 := by
    intro hZ
    have : mass C T (fun _ b => W.actor b ∧ π b) = 0 := by
      unfold mass
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      beta_reduce
      split_ifs
      · rw [← Finset.sum_mul, hZ, zero_mul]
      · simp
    linarith
  rw [div_eq_div_iff hπ.ne' hπ'.ne']
  refine mul_right_cancel₀ hZ ?_
  linear_combination mass C T (fun _ b => W.actor b ∧ π' b) * e1 - mass C T (fun _ b => W.actor b ∧ π b) * e2

variable (C) in

def ExchangesBad (b b' : W.Being) (τ : C.State ≃ C.State) : Prop :=
  ∀ s c, C.bad (τ s) (Equiv.swap b b' c) ↔ C.bad s c

theorem badChance_eq_of_exchange {b b' : W.Being} {τ : C.State ≃ C.State} (hτ : ∀ s, C.prob (τ s) = C.prob s)
    (hx : ExchangesBad C b b' τ) : badChance C b = badChance C b' := by
  unfold badChance
  refine Finset.sum_equiv τ (fun s => ?_) (fun s _ => (hτ s).symm)
  simp only [Finset.mem_filter, C.mem_states, true_and]
  have h := hx s b
  rw [Equiv.swap_apply_left] at h
  exact h.symm

theorem eventually_value_mirror {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law}
    (hm : Mirrors C b b' l m) (φ : ℝ → ℝ) : ∀ᶠ T in Filter.atTop, C.value T φ m = C.value T φ l :=
  Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun _ hT =>
    value_mirror hc hm φ (le_of_max_le_left hT) (le_of_max_le_right hT)⟩

theorem superior_mirror_iff {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law}
    (hm : Mirrors C b b' l m) (l' : C.Law) : C.Superior l' l ↔ C.Superior l' m := by
  have key : ∀ φ, ∀ᶠ T in Filter.atTop, C.value T φ m = C.value T φ l := eventually_value_mirror hc hm
  have keyU : ∀ᶠ T in Filter.atTop, ∀ φ, C.value T φ m = C.value T φ l :=
    Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen b'), fun _ hT φ =>
      value_mirror hc hm φ (le_of_max_le_left hT) (le_of_max_le_right hT)⟩
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨(hp.and keyU).mono fun T ⟨h1, h2⟩ ψ hψ => (h2 ψ) ▸ h1 ψ hψ, φ, hφ,
      (hs.and (key φ)).mono fun T ⟨h1, h2⟩ => h2 ▸ h1⟩
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨(hp.and keyU).mono fun T ⟨h1, h2⟩ ψ hψ => (h2 ψ) ▸ h1 ψ hψ, φ, hφ,
      (hs.and (key φ)).mono fun T ⟨h1, h2⟩ => h2 ▸ h1⟩

theorem Justified.of_mirror {l m : C.Law} (h : C.Justified l) {b b' : W.Being} (hc : C.chance b = C.chance b')
    (hm : Mirrors C b b' l m) (hmF : m ∈ C.feasible) : C.Justified m :=
  ⟨hmF, fun l' hl' hs => h.2 l' hl' ((superior_mirror_iff hc hm l').2 hs)⟩

theorem not_superior_mirror {b b' : W.Being} (hc : C.chance b = C.chance b') {l m : C.Law}
    (hm : Mirrors C b b' l m) : ¬ C.Superior m l ∧ ¬ C.Superior l m := by
  have key := eventually_value_mirror hc hm
  refine ⟨fun ⟨_, φ, _, hs⟩ => ?_, fun ⟨_, φ, _, hs⟩ => ?_⟩
  · obtain ⟨T, h1, h2⟩ := (hs.and (key φ)).exists
    rw [h2] at h1; exact lt_irrefl _ h1
  · obtain ⟨T, h1, h2⟩ := (hs.and (key φ)).exists
    rw [h2] at h1; exact lt_irrefl _ h1

end Lex.EqualRights

namespace Lex.EqualRights.Worlds

open Finset Contract

abbrev B := Fin 4

def kindW : B → Kind := ![.human, .merged, .ai, .ai]
def substrateW : B → Substrate := ![.body, .cyber, .robot, .cyber]

def lineageW : B → Fin 3 := ![0, 1, 2, 2]

abbrev world (cap : B → Fin 2 → Prop) : World where
  Being := B
  Entity := Unit
  kind := kindW
  substrate := substrateW
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Fin 2
  capable := cap
  Liberty := Unit
  Lineage := Fin 3
  lineage := lineageW
  lives := fun b => by fin_cases b <;> simp [kindW, substrateW, Kind.Lives]
  entity_backed := fun _ => ⟨0, Set.mem_singleton 0⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp [kindW] at hb
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [lineageW, kindW]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun b b' h hk => by fin_cases b <;> fin_cases b' <;> simp_all [lineageW, kindW]

noncomputable def chanceW : B → ℝ := ![1, 1, 1 / 2, 1 / 2]

theorem standing_split_aux (L : Fin 3) :
    ∑ b ∈ (Set.toFinite {b : B | lineageW b = L}).toFinset, chanceW b = 1 := by
  fin_cases L <;> norm_num [Finset.sum_filter, Fin.sum_univ_four, lineageW, chanceW]

def badW (s : Fin 2) (b : B) : Prop := (s = 0 ∧ (b = 0 ∨ b = 2)) ∨ (s = 1 ∧ (b = 1 ∨ b = 3))

noncomputable abbrev contract (cap : B → Fin 2 → Prop) (L : Type) (F : Set L) (w : L → Fin 2 → B → ℝ)
    (hw0 : ∀ l s b, 0 ≤ w l s b) (hw1 : ∀ l s b, w l s b ≤ 1) (H : L → B → Fin 2 → Prop)
    (pw : B → ℝ) (hp0 : ∀ b, 0 ≤ pw b) (hp1 : ∑ b, pw b ≤ 1) : Contract (world cap) :=
  Assemble.assemble L F
    { State := Fin 2, states := Finset.univ, bad := badW
      some_bad := fun s => by
        fin_cases s
        · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨1, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      some_good := fun s => by
        fin_cases s
        · exact ⟨1, trivial, by simp [badW]⟩
        · exact ⟨0, trivial, by simp [badW]⟩
      bad_possible := fun b _ => by
        fin_cases b
        · exact ⟨⟨0, by unfold badW; decide⟩, ⟨1, by unfold badW; decide⟩⟩
        · exact ⟨⟨1, by unfold badW; decide⟩, ⟨0, by unfold badW; decide⟩⟩
        · exact ⟨⟨0, by unfold badW; decide⟩, ⟨1, by unfold badW; decide⟩⟩
        · exact ⟨⟨1, by unfold badW; decide⟩, ⟨0, by unfold badW; decide⟩⟩
      chance := chanceW, chance_pos := fun b => by fin_cases b <;> simp [chanceW]
      standing_split := standing_split_aux
      copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [lineageW, chanceW]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindW] at hb }
    { welfare := fun l s b => w l s b - 0, suffering := fun _ _ _ => 0, share := fun l s b => w l s b
      good := fun _ x _ => x, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 4, regen := fun _ x => x + 4
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => h
      regen_mono := fun _ _ _ h => by simp only; linarith, share_nonneg := hw0
      budget := fun l s _ _ g _ => by
        calc ∑ b ∈ g, w l s b ≤ ∑ _b ∈ g, (1 : ℝ) := Finset.sum_le_sum fun b _ => hw1 l s b
          _ = g.card := by simp
          _ ≤ 4 := by exact_mod_cast (Finset.card_le_univ g).trans (by simp) }
    (N := { holds := H, checks := fun _ _ _ => False, needs := fun _ _ => ∅, affected := fun _ => ∅
            power := fun _ _ _ h => Sum.elim pw (fun _ => 0) h
            power_nonneg := fun _ _ _ h => by cases h <;> simp [hp0]
            power_total := fun _ _ _ H => by
              refine (Finset.sum_le_univ_sum_of_nonneg fun h => by cases h <;> simp [hp0]).trans ?_
              rw [Fintype.sum_sum_type]
              simpa using hp1 })

section Compute

variable {cap : B → Fin 2 → Prop} {L : Type} {F : Set L} {w : L → Fin 2 → B → ℝ}
  {hw0 : ∀ l s b, 0 ≤ w l s b} {hw1 : ∀ l s b, w l s b ≤ 1} {H : L → B → Fin 2 → Prop} {pw : B → ℝ}
  {hp0 : ∀ b, 0 ≤ pw b} {hp1 : ∑ b, pw b ≤ 1}

theorem upto_eq (T : ℕ) : (world cap).upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact (World.mem_upto (W := world cap)).2 (Nat.zero_le T)

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (contract cap L F w hw0 hw1 H pw hp0 hp1).value T φ l =
      ∑ s : Fin 2, (φ (w l s 0) + φ (w l s 1) + φ (w l s 2) / 2 + φ (w l s 3) / 2) := by
  rw [Contract.value, upto_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Fin.sum_univ_four, chanceW]
  ring

theorem expWelfare_eq' (l : L) (b : B) :
    (contract cap L F w hw0 hw1 H pw hp0 hp1).expWelfare l b = w l 0 b + w l 1 b := by
  simp [Contract.expWelfare, Fin.sum_univ_two]

end Compute

namespace NonRivalW

def cap : B → Fin 2 → Prop := fun _ _ => True

noncomputable def w (l : Finset B) (_ : Fin 2) (b : B) : ℝ := if b ∈ l then 1 else 0

theorem w0 (l : Finset B) (s : Fin 2) (b : B) : 0 ≤ w l s b := by unfold w; split_ifs <;> norm_num

theorem w1 (l : Finset B) (s : Fin 2) (b : B) : w l s b ≤ 1 := by unfold w; split_ifs <;> norm_num

noncomputable abbrev C : Contract (world cap) :=
  contract cap (Finset B) Set.univ w w0 w1 (fun l b _ => b ∈ l) (fun _ => 0) (fun _ => le_rfl) (by simp)

theorem nonRival (r : Fin 2) : NonRival C r := by
  refine ⟨fun l _ b _ hb => ⟨insert b l, Set.mem_univ _, fun s c hc => ?_, fun s => ?_, 0, ?_⟩⟩
  · simp [w, hc]
  · simp only [w, Finset.mem_insert, true_or, ite_true, sub_zero]
    split_ifs <;> norm_num
  · have hb' : b ∉ l := hb
    simp [w, hb']

theorem premise : Premise C := ⟨fun r => Or.inl (nonRival r)⟩

theorem justified_univ : C.Justified Finset.univ :=
  ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => by
    simp only [w, Finset.mem_univ, ite_true, sub_zero]
    split_ifs <;> norm_num⟩

theorem justified_iff (l : Finset B) : C.Justified l ↔ l = Finset.univ := by
  refine ⟨fun h => Finset.eq_univ_of_forall fun b => holds_of_nonRival h (nonRival 0) trivial, ?_⟩
  rintro rfl
  exact justified_univ

theorem consistent : ∃ (W : World) (C : Contract W) (l : C.Law), Premise C ∧ C.Justified l ∧ C.EqualRights l :=
  ⟨_, C, Finset.univ, premise, justified_univ, equalRights justified_univ premise⟩

end NonRivalW

namespace Rotation

inductive Law
  | u
  | u'
  | sh

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .u, _, b => if b = 0 then 1 else 0
  | .u', _, b => if b = 1 then 1 else 0
  | .sh, _, b => if b = 0 ∨ b = 1 then 1 / 2 else 0

def H : Law → B → Fin 2 → Prop
  | .u, b, _ => b = 0
  | .u', b, _ => b = 1
  | .sh, b, _ => b = 0 ∨ b = 1

theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by cases l <;> simp only [w] <;> split_ifs <;> norm_num

theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by cases l <;> simp only [w] <;> split_ifs <;> norm_num

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

theorem mirror_u : Mirrors C 0 1 .u .u' :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem mirror_u' : Mirrors C 0 1 .u' .u :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem mirror_sh : Mirrors C 0 1 .sh .sh :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem shares_u : Shares C .u .u' .sh := fun s c => by fin_cases c <;> simp [w]

theorem shares_u' : Shares C .u' .u .sh := fun s c => by fin_cases c <;> simp [w]

theorem shares_sh : Shares C .sh .sh .sh := fun s c => by ring

theorem interchangeable : Interchangeable C 0 1 :=
  ⟨by simp [chanceW], fun l _ => by
    cases l
    · exact ⟨.u', Set.mem_univ _, mirror_u, .sh, Set.mem_univ _, shares_u⟩
    · exact ⟨.u, Set.mem_univ _, mirror_u', .sh, Set.mem_univ _, shares_u'⟩
    · exact ⟨.sh, Set.mem_univ _, mirror_sh, .sh, Set.mem_univ _, shares_sh⟩⟩

theorem decisive : Decisive C 0 0 1 := fun l _ h => by
  rw [expWelfare_eq', expWelfare_eq']
  cases l <;> simp [H] at h <;> norm_num [w]

theorem premise : Premise C := by
  refine ⟨fun r => Or.inr fun b b' hb hb' => ?_⟩
  obtain ⟨rfl, hb⟩ := hb
  obtain ⟨-, hb'⟩ := hb'
  rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact ⟨interchangeable_refl (C := C) 0, decisive_refl (C := C) 0 0⟩
  · exact ⟨interchangeable, decisive⟩
  · exact ⟨interchangeable.symm, decisive.symm⟩
  · exact ⟨interchangeable_refl (C := C) 1, decisive_refl (C := C) 0 1⟩

theorem justified_sh : C.Justified .sh := by
  refine ⟨Set.mem_univ _, fun l' _ => not_superior_of_value_le fun φ hφ T => ?_⟩
  have hmid := chooser_mid hφ 0 1
  rw [value_eq, value_eq]
  cases l' <;> simp [w] at hmid ⊢ <;> linarith

theorem not_justified_u : ¬ C.Justified .u := fun h => by
  have := equalRights h premise 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

theorem consistent : ∃ (W : World) (C : Contract W) (l : C.Law), Premise C ∧ C.Justified l ∧ C.EqualRights l :=
  ⟨_, C, .sh, premise, justified_sh, equalRights justified_sh premise⟩

end Rotation

namespace Worthless

inductive Law
  | u
  | e

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

def H : Law → B → Fin 2 → Prop
  | .u, b, _ => b = 0
  | .e, b, _ => b = 0 ∨ b = 1

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ _ => zero_le_one) H (fun _ => 0)
    (fun _ => le_rfl) (by simp)

theorem justified_u : C.Justified .u :=
  ⟨Set.mem_univ _, fun _ _ => not_superior_of_le fun _ _ => le_rfl⟩

theorem not_equalRights_u : ¬ C.EqualRights .u := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

theorem grant_costless : C.holds .e 1 0 ∧ ∀ s c, C.welfare .u s c ≤ C.welfare .e s c :=
  ⟨Or.inr rfl, fun _ _ => le_rfl⟩

theorem not_nonRival : ¬ NonRival C 0 := fun hr => by
  obtain ⟨l', _, _, _, s, hs⟩ := hr.grant .u (Set.mem_univ _) 1 ⟨rfl, Or.inr rfl⟩ (by simp [H])
  simp at hs

theorem interchangeable : Interchangeable C 0 1 :=
  ⟨by simp [chanceW], fun l hl =>
    ⟨l, hl, ⟨Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩, l, hl, fun _ _ => by simp⟩⟩

theorem not_decisive : ¬ Decisive C 0 0 1 := fun hd =>
  hd .u (Set.mem_univ _) (by simp [H]) (by simp [Contract.expWelfare])

theorem independent : C.Justified .u ∧ ¬ C.EqualRights .u ∧ ¬ NonRival C 0 ∧ Interchangeable C 0 1 ∧
    ¬ Decisive C 0 0 1 :=
  ⟨justified_u, not_equalRights_u, not_nonRival, interchangeable, not_decisive⟩

end Worthless

namespace Compensated

inductive Law
  | x
  | y
  | n

def cap : B → Fin 2 → Prop := fun b _ => b = 0 ∨ b = 1

noncomputable def w : Law → Fin 2 → B → ℝ
  | .n, _, _ => 0
  | .x, _, b => if b = 0 ∨ b = 1 then 1 else 0
  | .y, _, b => if b = 0 ∨ b = 1 then 1 else 0

def H : Law → B → Fin 2 → Prop
  | .x, b, r => (b = 0 ∧ r = 0) ∨ (b = 1 ∧ r = 1)
  | .y, b, r => (b = 0 ∧ r = 1) ∨ (b = 1 ∧ r = 0)
  | .n, _, _ => False

theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]

theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

theorem justified_x : C.Justified .x :=
  ⟨Set.mem_univ _, fun l' _ => not_superior_of_le fun s b => by
    cases l' <;> simp only [w, sub_zero] <;> split_ifs <;> norm_num⟩

theorem not_equalRights_x : ¬ C.EqualRights .x := fun h => by
  have := h 0 0 1 (Or.inl rfl) (Or.inr rfl)
  simp [H] at this

theorem rights_matter : C.ParetoBetter .x .n :=
  ⟨fun s b => by simp only [w, sub_zero]; split_ifs <;> norm_num, 0, 0, by simp [w]⟩

theorem interchangeable : Interchangeable C 0 1 :=
  ⟨by simp [chanceW], fun l hl => ⟨l, hl, ⟨Equiv.refl _, fun _ => rfl, fun s c => by
      cases l <;> fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩, l, hl, fun s c => by ring⟩⟩

theorem not_decisive : ¬ Decisive C 0 0 1 := fun hd =>
  hd .x (Set.mem_univ _) (by simp [H]) (by rw [expWelfare_eq', expWelfare_eq']; simp [w])

theorem independent : C.Justified .x ∧ ¬ C.EqualRights .x ∧ C.ParetoBetter .x .n ∧ Interchangeable C 0 1 ∧
    ¬ Decisive C 0 0 1 :=
  ⟨justified_x, not_equalRights_x, rights_matter, interchangeable, not_decisive⟩

end Compensated

namespace Indivisible

inductive Law
  | u
  | u'
  | n
  | lot

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .u, _, b => if b = 0 then 1 else 0
  | .u', _, b => if b = 1 then 1 else 0
  | .n, _, _ => 0
  | .lot, s, b => if (s = 0 ∧ b = 0) ∨ (s = 1 ∧ b = 1) then 1 else 0

def H : Law → B → Fin 2 → Prop
  | .u, b, _ => b = 0
  | .u', b, _ => b = 1
  | .n, _, _ => False
  | .lot, b, _ => b = 0 ∨ b = 1

theorem w01 (l : Law) (s : Fin 2) (b : B) : w l s b = 0 ∨ w l s b = 1 := by
  cases l
  · simp only [w]; split_ifs <;> simp
  · simp only [w]; split_ifs <;> simp
  · simp [w]
  · simp only [w]; split_ifs <;> simp

theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by rcases w01 l s b with h | h <;> norm_num [h]

theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by rcases w01 l s b with h | h <;> norm_num [h]

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

theorem mirror_u : Mirrors C 0 1 .u .u' :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem value_u' (T : ℕ) (φ : ℝ → ℝ) : C.value T φ .u' = C.value T φ .u :=
  value_mirror (by simp [chanceW]) mirror_u φ (Nat.zero_le T) (Nat.zero_le T)

theorem value_lot (T : ℕ) (φ : ℝ → ℝ) : C.value T φ .lot = C.value T φ .u := by
  rw [value_eq, value_eq]
  simp [w, Fin.sum_univ_two]
  ring

theorem justified_u : C.Justified .u := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact (not_superior_mirror (by simp [chanceW]) mirror_u).1
  · exact not_superior_of_le fun s b => by simp only [w, sub_zero]; split_ifs <;> norm_num
  · exact not_superior_of_value_le fun φ _ T => (value_lot T φ).le

theorem justified_lot : C.Justified .lot := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_value_le fun φ _ T => (value_lot T φ).ge
  · exact not_superior_of_value_le fun φ _ T => by rw [value_u', value_lot]
  · exact not_superior_of_le fun s b => by simp only [w, sub_zero]; split_ifs <;> norm_num
  · exact not_superior_of_le fun _ _ => le_rfl

theorem not_equalRights_u : ¬ C.EqualRights .u := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

theorem equalRights_lot : C.EqualRights .lot := fun _ _ _ hb hb' => iff_of_true hb.2 hb'.2

theorem justifiedWithin_lot : C.JustifiedWithin {l | C.EqualRights l} .lot :=
  ⟨Set.mem_univ _, equalRights_lot, fun l' hl' _ => justified_lot.2 l' hl'⟩

theorem decisive : Decisive C 0 0 1 := fun l _ h => by
  rw [expWelfare_eq', expWelfare_eq']
  cases l <;> simp [H] at h <;> norm_num [w]

theorem no_sharing (m lsh : Law) (hm : Mirrors C 0 1 .u m) : ¬ Shares C .u m lsh := by
  obtain ⟨τ, -, hw⟩ := hm
  intro hs
  have h1 := hw (τ.symm 0) 0
  simp at h1
  have h2 : w lsh 0 1 - 0 = (w .u 0 1 - 0 + (w m 0 1 - 0)) / 2 := hs 0 1
  have hu0 : w .u (τ.symm 0) 0 = 1 := by simp [w]
  have hu1 : w .u 0 1 = 0 := by simp [w]
  rw [h1, hu0, hu1] at h2
  rcases w01 lsh 0 1 with h | h <;> rw [h] at h2 <;> norm_num at h2

theorem not_interchangeable : ¬ Interchangeable C 0 1 := fun hp => by
  obtain ⟨m, -, hm, lsh, -, hs⟩ := hp.mirror .u (Set.mem_univ _)
  exact no_sharing m lsh hm hs

theorem not_nonRival : ¬ NonRival C 0 := fun hr => by
  obtain ⟨l', _, hoth, -, s, hs⟩ := hr.grant .u (Set.mem_univ _) 1 ⟨rfl, Or.inr rfl⟩ (by simp [H])
  have h0 := hoth 1 0 (by decide)
  cases l'
  · norm_num [w] at hs
  · norm_num [w] at h0
  · norm_num [w] at h0
  · norm_num [w] at h0

theorem independent :
    C.Justified .u ∧ ¬ C.EqualRights .u ∧ C.Justified .lot ∧ C.EqualRights .lot ∧
    (∀ T φ, C.value T φ .lot = C.value T φ .u) ∧ C.JustifiedWithin {l | C.EqualRights l} .lot ∧
    C.chance 0 = C.chance 1 ∧ Mirrors C 0 1 .u .u' ∧ Decisive C 0 0 1 ∧ ¬ Interchangeable C 0 1 ∧
    ¬ NonRival C 0 :=
  ⟨justified_u, not_equalRights_u, justified_lot, equalRights_lot, value_lot, justifiedWithin_lot,
    by simp [chanceW], mirror_u, decisive, not_interchangeable, not_nonRival⟩

end Indivisible

namespace Copy

inductive Law
  | h
  | a
  | sh

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 2)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .h, _, b => if b = 0 then 1 else 0
  | .a, _, b => if b = 2 then 1 else 0
  | .sh, _, b => if b = 0 ∨ b = 2 then 1 / 2 else 0

def H : Law → B → Fin 2 → Prop
  | .h, b, _ => b = 0
  | .a, b, _ => b = 2
  | .sh, b, _ => b = 0 ∨ b = 2

theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by cases l <;> simp only [w] <;> split_ifs <;> norm_num

theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by cases l <;> simp only [w] <;> split_ifs <;> norm_num

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H (fun _ => 0) (fun _ => le_rfl) (by simp)

theorem mirror_h : Mirrors C 0 2 .h .a :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem mirror_a : Mirrors C 0 2 .a .h :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem mirror_sh : Mirrors C 0 2 .sh .sh :=
  ⟨Equiv.refl _, fun _ => rfl, fun s c => by fin_cases c <;> simp [w, Equiv.swap_apply_def]⟩

theorem shares_h : Shares C .h .a .sh := fun s c => by fin_cases c <;> simp [w]

theorem shares_a : Shares C .a .h .sh := fun s c => by fin_cases c <;> simp [w]

theorem shares_sh : Shares C .sh .sh .sh := fun s c => by ring

theorem mirror_and_share : ∀ l ∈ C.feasible, ∃ m ∈ C.feasible, Mirrors C 0 2 l m ∧
    ∃ lsh ∈ C.feasible, Shares C l m lsh := fun l _ => by
  cases l
  · exact ⟨.a, Set.mem_univ _, mirror_h, .sh, Set.mem_univ _, shares_h⟩
  · exact ⟨.h, Set.mem_univ _, mirror_a, .sh, Set.mem_univ _, shares_a⟩
  · exact ⟨.sh, Set.mem_univ _, mirror_sh, .sh, Set.mem_univ _, shares_sh⟩

theorem decisive : Decisive C 0 0 2 := fun l _ h => by
  rw [expWelfare_eq', expWelfare_eq']
  cases l <;> simp [H] at h <;> norm_num [w]

theorem chance_ne : C.chance 0 ≠ C.chance 2 := by norm_num [chanceW]

theorem copies_ne : copies (W := world cap) 0 ≠ copies (W := world cap) 2 :=
  (chance_eq_iff_copies_eq (C := C) (by simp [kindW]) (by simp [kindW])).not.1 chance_ne

theorem superior_h_a : C.Superior .h .a := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm : φ 0 ≤ φ 1 := hφ.1 zero_le_one
    rw [value_eq, value_eq]
    simp [w]
    linarith
  · rw [value_eq, value_eq]
    norm_num [w]

theorem justified_h : C.Justified .h := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact superior_asymm superior_h_a
  · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w])

theorem not_equalRights_h : ¬ C.EqualRights .h := fun hr => by
  have := hr 0 0 2 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

theorem not_justified_a : ¬ C.Justified .a := fun hj => hj.2 .h (Set.mem_univ _) superior_h_a

theorem justified_sh : C.Justified .sh := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact not_superior_of_lt (chooser_min (1 / 2)) (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w, min_def])
  · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w])
  · exact not_superior_of_le fun _ _ => le_rfl

theorem equalRights_sh : C.EqualRights .sh := fun _ _ _ hb hb' => iff_of_true hb.2 hb'.2

theorem independent :
    C.Justified .h ∧ ¬ C.EqualRights .h ∧ ¬ C.Justified .a ∧
    (∀ l ∈ C.feasible, ∃ m ∈ C.feasible, Mirrors C 0 2 l m ∧ ∃ lsh ∈ C.feasible, Shares C l m lsh) ∧
    Decisive C 0 0 2 ∧ C.chance 0 ≠ C.chance 2 ∧ C.Justified .sh ∧ C.EqualRights .sh :=
  ⟨justified_h, not_equalRights_h, not_justified_a, mirror_and_share, decisive, chance_ne, justified_sh,
    equalRights_sh⟩

end Copy

namespace Power

inductive Law
  | e
  | r0
  | r1
  | n

def cap : B → Fin 2 → Prop := fun b r => r = 0 ∧ (b = 0 ∨ b = 1)

noncomputable def w : Law → Fin 2 → B → ℝ
  | .e, s, b => if b = 0 then 1 else if s = 0 then (if b = 1 then 1 / 2 else 0) else (if b = 1 then 1 else 1 / 2)
  | .r0, _, b => if b = 1 then 1 else 1 / 2
  | .r1, s, b => if b = 0 then 1 else if s = 0 then 0 else 1 / 2
  | .n, _, _ => 1 / 2

def H : Law → B → Fin 2 → Prop
  | .e, b, _ => b = 0 ∨ b = 1
  | .r0, b, _ => b = 1
  | .r1, b, _ => b = 0
  | .n, _, _ => False

noncomputable def pw : B → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8]

theorem w0 (l : Law) (s : Fin 2) (b : B) : 0 ≤ w l s b := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]

theorem w1 (l : Law) (s : Fin 2) (b : B) : w l s b ≤ 1 := by
  cases l
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp only [w]; split_ifs <;> norm_num
  · simp [w]; norm_num

theorem pw0 (b : B) : 0 ≤ pw b := by fin_cases b <;> norm_num [pw]

theorem pw1 : ∑ b, pw b ≤ 1 := by norm_num [Fin.sum_univ_four, pw]

noncomputable abbrev C : Contract (world cap) :=
  contract cap Law Set.univ w w0 w1 H pw pw0 pw1

theorem superior_r0_e : C.Superior .r0 .e := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, fun z => min z (1 / 2), chooser_min _,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm := chooser_mid hφ 0 1
    rw [value_eq, value_eq]
    simp [w, Fin.sum_univ_two] at hm ⊢
    linarith
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_two, min_def]

theorem superior_r0_r1 : C.Superior .r0 .r1 := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm : φ 0 ≤ φ (1 / 2) := hφ.1 (by norm_num)
    rw [value_eq, value_eq]
    simp [w, Fin.sum_univ_two] at hm ⊢
    linarith
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_two]

theorem superior_r0_n : C.Superior .r0 .n := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
    Filter.Eventually.of_forall fun T => ?_⟩
  · have hm : φ (1 / 2) ≤ φ 1 := hφ.1 (by norm_num)
    rw [value_eq, value_eq]
    simp [w] at hm ⊢
    linarith
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_two]

theorem justified_r0 : C.Justified .r0 := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_asymm superior_r0_e
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact superior_asymm superior_r0_r1
  · exact superior_asymm superior_r0_n

theorem justified_iff (l : Law) : C.Justified l ↔ l = .r0 := by
  refine ⟨fun h => ?_, fun h => h ▸ justified_r0⟩
  cases l
  · exact absurd superior_r0_e (h.2 .r0 (Set.mem_univ _))
  · rfl
  · exact absurd superior_r0_r1 (h.2 .r0 (Set.mem_univ _))
  · exact absurd superior_r0_n (h.2 .r0 (Set.mem_univ _))

theorem not_equalRights_r0 : ¬ C.EqualRights .r0 := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

theorem not_equalRights_r1 : ¬ C.EqualRights .r1 := fun h => by
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  simp [H] at this

theorem no_justified_equalRights (l : Law) : C.Justified l → ¬ C.EqualRights l := fun h =>
  (justified_iff l).1 h ▸ not_equalRights_r0

theorem p1_above_veil : C.JustifiedWithin {l | C.EqualRights l} .e ∧ ¬ C.Justified .e := by
  refine ⟨⟨Set.mem_univ _, fun _ _ _ hb hb' => iff_of_true hb.2 hb'.2, fun l' _ hl' => ?_⟩,
    fun h => by have := (justified_iff _).1 h; cases this⟩
  cases l'
  · exact not_superior_of_le fun _ _ => le_rfl
  · exact absurd hl' not_equalRights_r0
  · exact absurd hl' not_equalRights_r1
  · exact not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
      rw [value_eq, value_eq]; norm_num [w, Fin.sum_univ_two])

theorem rule_on_power (s : Fin 2) (d : Domain) (b : B) (hb : cap b 0) :
    C.holds .r0 b 0 ↔ C.power .r0 s d (.inl b) ≤ 1 / 4 := by
  rcases hb with ⟨-, rfl | rfl⟩ <;> norm_num [H, pw]

theorem no_mirror (m : Law) : ¬ Mirrors C 0 1 .r0 m := by
  rintro ⟨τ, -, hw⟩
  have h0 : ∀ t, w m t 0 = 1 := fun t => by
    have h := hw (τ.symm t) 1
    simp at h
    rw [h]; simp [w]
  have h1 : ∀ t, w m t 1 = 1 / 2 := fun t => by
    have h := hw (τ.symm t) 0
    simp at h
    rw [h]; simp [w]
  cases m
  · have h := h1 1; norm_num [w] at h
  · have h := h0 0; norm_num [w] at h
  · have h := h1 0; norm_num [w] at h
  · have h := h0 0; norm_num [w] at h

theorem not_interchangeable : ¬ Interchangeable C 0 1 := fun hp => by
  obtain ⟨m, -, hm, -⟩ := hp.mirror .r0 (Set.mem_univ _)
  exact no_mirror m hm

theorem equalRightsAmong_r0 :
    EqualRightsAmong C (fun b b' => ∀ s d, C.power .r0 s d (.inl b) = C.power .r0 s d (.inl b')) .r0 := by
  rintro r b b' ⟨-, hb | hb⟩ ⟨-, hb' | hb'⟩ ha <;> subst hb <;> subst hb'
  · exact Iff.rfl
  · have := ha 0 .economic; norm_num [pw] at this
  · have := ha 0 .economic; norm_num [pw] at this
  · exact Iff.rfl

theorem power_not_kind :
    C.Justified .r0 ∧ (∀ l, C.Justified l ↔ l = .r0) ∧ ¬ C.EqualRights .r0 ∧ kindW 0 = .human ∧
    ¬ C.holds .r0 0 0 ∧ C.holds .r0 1 0 ∧
    EqualRightsAmong C (fun b b' => ∀ s d, C.power .r0 s d (.inl b) = C.power .r0 s d (.inl b')) .r0 ∧
    ¬ Interchangeable C 0 1 :=
  ⟨justified_r0, justified_iff, not_equalRights_r0, rfl, by simp [H], rfl, equalRightsAmong_r0,
    not_interchangeable⟩

end Power

end Lex.EqualRights.Worlds
