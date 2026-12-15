import Lex.Axioms

open Finset

namespace Lex.Majority

section May

variable {V : Type*} [Fintype V]

abbrev Profile (V : Type*) := V → SignType

abbrev Rule (V : Type*) := Profile V → SignType

def Anonymous (D : Rule V) : Prop := ∀ (σ : Equiv.Perm V) (x : Profile V), D (x ∘ σ) = D x

def Neutral (D : Rule V) : Prop := ∀ x : Profile V, D (-x) = -D x

def PositivelyResponsive (D : Rule V) : Prop :=
  ∀ x y : Profile V, x ≤ y → x ≠ y → 0 ≤ D x → D y = 1

def margin (x : Profile V) : ℤ := ∑ v, (SignType.cast (x v) : ℤ)

def majority : Rule V := fun x => SignType.sign (margin x)

def count (x : Profile V) (c : SignType) : ℕ := (univ.filter fun v => x v = c).card

theorem cast_eq_ind (a : SignType) :
    (SignType.cast a : ℤ) = (if a = 1 then 1 else 0) - (if a = -1 then 1 else 0) := by
  cases a <;> decide

theorem margin_eq (x : Profile V) : margin x = (count x 1 : ℤ) - count x (-1) := by
  simp only [margin, count]
  rw [Finset.sum_congr rfl fun v _ => cast_eq_ind (x v), Finset.sum_sub_distrib]
  simp

theorem count_total (x : Profile V) : count x 0 + count x 1 + count x (-1) = Fintype.card V := by
  have h : ∀ v, ((if x v = 0 then 1 else 0) + (if x v = 1 then 1 else 0) + (if x v = -1 then 1 else 0) : ℕ) = 1 :=
    fun v => by generalize x v = a; cases a <;> decide
  have := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => h v)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at this
  simpa [count] using this

theorem count_neg (x : Profile V) (c : SignType) : count (-x) c = count x (-c) := by
  simp only [count, Pi.neg_apply, neg_eq_iff_eq_neg]

theorem count_comp (σ : Equiv.Perm V) (x : Profile V) (c : SignType) : count (x ∘ σ) c = count x c := by
  have : (univ.filter fun v => (x ∘ σ) v = c) = (univ.filter fun v => x v = c).map σ.symm.toEmbedding := by
    ext w; simp [Finset.mem_map_equiv]
  rw [count, this, Finset.card_map]; rfl

theorem margin_comp (σ : Equiv.Perm V) (x : Profile V) : margin (x ∘ σ) = margin x := by
  rw [margin_eq, margin_eq, count_comp, count_comp]

theorem margin_neg (x : Profile V) : margin (-x) = -margin x := by
  simp only [margin, Pi.neg_apply, SignType.coe_neg, Finset.sum_neg_distrib]

theorem Anonymous.eq_of_count_eq {D : Rule V} (hD : Anonymous D) {x y : Profile V}
    (h1 : count x 1 = count y 1) (h2 : count x (-1) = count y (-1)) : D x = D y := by
  have h0 : count x 0 = count y 0 := by
    have := count_total x; have := count_total y; omega
  have hc : ∀ c, Fintype.card {v // x v = c} = Fintype.card {v // y v = c} := by
    intro c
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases SignType.trichotomy c with rfl | rfl | rfl
    exacts [h2, h0, h1]
  let e : V ≃ V := Equiv.ofFiberEquiv (f := x) (g := y) fun c => Fintype.equivOfCardEq (hc c)
  have hxy : y ∘ e = x := funext fun v => Equiv.ofFiberEquiv_map _ v
  rw [← hxy, hD e y]

theorem tie_of_count_eq {D : Rule V} (hA : Anonymous D) (hN : Neutral D) {x : Profile V}
    (h : count x 1 = count x (-1)) : D x = 0 := by
  have h1 : D (-x) = D x :=
    hA.eq_of_count_eq (by rw [count_neg]; simpa using h.symm) (by rw [count_neg]; simpa using h)
  rw [hN x] at h1
  exact SignType.neg_eq_self_iff.1 h1

theorem count_update [DecidableEq V] {x : Profile V} {v : V} (hv : x v = 1) :
    count (Function.update x v 0) 1 + 1 = count x 1 ∧ count (Function.update x v 0) (-1) = count x (-1) := by
  have hn1 : (-1 : SignType) ≠ 1 := by decide
  have hz1 : (0 : SignType) ≠ 1 := by decide
  have hzn : (0 : SignType) ≠ -1 := by decide
  have e1 : (univ.filter fun w => Function.update x v 0 w = 1) = (univ.filter fun w => x w = 1).erase v := by
    ext w
    by_cases hw : w = v
    · subst hw; simp [hz1]
    · simp [hw]
  have e2 : (univ.filter fun w => Function.update x v 0 w = -1) = (univ.filter fun w => x w = -1) := by
    ext w
    by_cases hw : w = v
    · subst hw; simp [hv, hzn, hn1.symm]
    · simp [Function.update_of_ne hw]
  have hmem : v ∈ (univ.filter fun w => x w = 1) := by simp [hv]
  refine ⟨?_, ?_⟩
  · rw [count, e1, Finset.card_erase_of_mem hmem, count]
    have := Finset.card_pos.2 ⟨v, hmem⟩
    omega
  · rw [count, e2, count]

theorem eq_sign_of_count {D : Rule V} (hA : Anonymous D) (hN : Neutral D) (hP : PositivelyResponsive D) :
    ∀ (d : ℕ) (x : Profile V), count x 1 = count x (-1) + d → D x = SignType.sign (d : ℤ) := by
  classical
  intro d
  induction d with
  | zero => intro x h; simpa using tie_of_count_eq hA hN (by simpa using h)
  | succ d ih =>
    intro x h
    obtain ⟨v, hv⟩ : ∃ v, x v = 1 := by
      by_contra hne
      have : count x 1 = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv => hne ⟨v, hv⟩)
      omega
    obtain ⟨h1, h2⟩ := count_update hv
    have hy : D (Function.update x v 0) = SignType.sign (d : ℤ) := ih _ (by omega)
    have hle : Function.update x v 0 ≤ x := by
      intro w
      by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [Function.update_of_ne hw]
    have hne : Function.update x v 0 ≠ x := by
      intro he
      have := congrFun he v
      simp [hv] at this
    have hpos := hP _ x hle hne (by rw [hy]; exact sign_nonneg_iff.2 (by positivity))
    rw [hpos]
    exact (sign_pos (by positivity)).symm

theorem cast_le_cast {a b : SignType} (h : a ≤ b) : (SignType.cast a : ℤ) ≤ SignType.cast b := by
  revert a b; decide

theorem cast_add_one_le {a b : SignType} (h : a < b) : (SignType.cast a : ℤ) + 1 ≤ SignType.cast b := by
  revert a b; decide

theorem margin_lt {x y : Profile V} (hle : x ≤ y) (hne : x ≠ y) : margin x < margin y := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
  exact Finset.sum_lt_sum (fun w _ => cast_le_cast (hle w))
    ⟨v, mem_univ v, by have := cast_add_one_le (lt_of_le_of_ne (hle v) hv); omega⟩

theorem majority_anonymous : Anonymous (majority : Rule V) := by
  intro σ x
  simp only [majority, margin_comp]

theorem majority_neutral : Neutral (majority : Rule V) := by
  intro x
  simp only [majority, margin_neg, Left.sign_neg]

theorem majority_responsive : PositivelyResponsive (majority : Rule V) := by
  intro x y hle hne h0
  exact sign_pos (lt_of_le_of_lt (sign_nonneg_iff.1 h0) (margin_lt hle hne))

theorem may {D : Rule V} : (Anonymous D ∧ Neutral D ∧ PositivelyResponsive D) ↔ D = majority := by
  constructor
  · rintro ⟨hA, hN, hP⟩
    funext x
    rw [majority, margin_eq]
    rcases le_total (count x (-1)) (count x 1) with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [eq_sign_of_count hA hN hP d x hd, hd]
      congr 1
      push_cast; ring
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have h' : count (-x) 1 = count (-x) (-1) + d := by
        rw [count_neg, count_neg]; simpa using hd
      have := eq_sign_of_count hA hN hP d (-x) h'
      rw [hN x] at this
      rw [← neg_neg (D x), this, ← Left.sign_neg, hd]
      congr 1
      push_cast; ring
  · rintro rfl
    exact ⟨majority_anonymous, majority_neutral, majority_responsive⟩

def quota (q : ℕ) : Rule V := fun x => if q ≤ count x 1 then 1 else -1

theorem quota_anonymous (q : ℕ) : Anonymous (quota q : Rule V) := by
  intro σ x
  simp only [quota, count_comp]

theorem quota_responsive (q : ℕ) : PositivelyResponsive (quota q : Rule V) := by
  intro x y hle _ h0
  have hx : q ≤ count x 1 := by
    by_contra h
    simp only [quota, h] at h0
    exact absurd h0 (by decide)
  have : count x 1 ≤ count y 1 := by
    apply Finset.card_le_card
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    have := hle v
    rw [hv] at this
    exact SignType.one_le_iff.1 this
  simp [quota, hx.trans this]

theorem quota_not_neutral (q : ℕ) : ¬ Neutral (quota q : Rule V) := by
  intro h
  have := h 0
  rw [neg_zero] at this
  have h0 := SignType.self_eq_neg_iff.1 this
  unfold quota at h0
  split_ifs at h0

def lead (k : ℕ) : Rule V := fun x =>
  if (k : ℤ) ≤ margin x then 1 else if (k : ℤ) ≤ -margin x then -1 else 0

theorem lead_anonymous (k : ℕ) : Anonymous (lead k : Rule V) := by
  intro σ x
  simp only [lead, margin_comp]

theorem lead_neutral {k : ℕ} (hk : 1 ≤ k) : Neutral (lead k : Rule V) := by
  intro x
  simp only [lead, margin_neg, neg_neg]
  split_ifs <;> first | rfl | omega

theorem lead_not_responsive {k : ℕ} (hk : 2 ≤ k) (v : V) : ¬ PositivelyResponsive (lead k : Rule V) := by
  classical
  intro h
  have hm : margin (Pi.single v 1 : Profile V) = 1 := by
    rw [margin, Fintype.sum_eq_single v (fun w hw => by simp [hw])]
    simp
  have h0 : margin (0 : Profile V) = 0 := by simp [margin]
  have hle : (0 : Profile V) ≤ Pi.single v 1 := by
    intro w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  have hne : (0 : Profile V) ≠ Pi.single v 1 := by
    intro he
    have := congrFun he v
    simp at this
  have := h 0 (Pi.single v 1) hle hne (by simp only [lead, h0]; split_ifs <;> first | omega | decide)
  simp only [lead, hm] at this
  split_ifs at this
  omega

end May

section Weighted

variable {V : Type*} [Fintype V] (w : V → ℝ)

noncomputable def wmargin (x : Profile V) : ℝ := ∑ v, w v * (SignType.cast (x v) : ℝ)

noncomputable def wmajority : Rule V := fun x => SignType.sign (wmargin w x)

noncomputable def standingFor (x : Profile V) : ℝ := ∑ v ∈ univ.filter (fun v => x v = 1), w v

noncomputable def standingAgainst (x : Profile V) : ℝ := ∑ v ∈ univ.filter (fun v => x v = -1), w v

def StandingAnonymous (D : Rule V) : Prop :=
  ∀ σ : Equiv.Perm V, (∀ v, w (σ v) = w v) → ∀ x, D (x ∘ σ) = D x

def ByStanding (D : Rule V) : Prop :=
  ∀ x y, standingFor w x = standingFor w y → standingAgainst w x = standingAgainst w y → D x = D y

def StandingResponsive (D : Rule V) : Prop :=
  ∀ x y, wmargin w x < wmargin w y → 0 ≤ D x → D y = 1

theorem wmargin_eq (x : Profile V) : wmargin w x = standingFor w x - standingAgainst w x := by
  have hn1 : (-1 : SignType) ≠ 1 := by decide
  have hz1 : (0 : SignType) ≠ 1 := by decide
  have hzn : (0 : SignType) ≠ -1 := by decide
  simp only [wmargin, standingFor, standingAgainst, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  generalize x v = a
  cases a <;> simp [hn1, hz1, hzn, hn1.symm]

theorem wmargin_neg (x : Profile V) : wmargin w (-x) = -wmargin w x := by
  simp only [wmargin, Pi.neg_apply, SignType.coe_neg, mul_neg, Finset.sum_neg_distrib]

theorem standing_neg (x : Profile V) :
    standingFor w (-x) = standingAgainst w x ∧ standingAgainst w (-x) = standingFor w x := by
  simp only [standingFor, standingAgainst, Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg, and_self]

theorem wmargin_step {δ : ℝ} (hδ : ∀ v, δ ≤ w v) (hw : ∀ v, 0 ≤ w v) {x y : Profile V} (hle : x ≤ y)
    (hne : x ≠ y) : wmargin w x + δ ≤ wmargin w y := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
  have hc : ∀ a : SignType, (SignType.cast a : ℝ) = ((SignType.cast a : ℤ) : ℝ) := fun a =>
    (SignType.intCast_cast a).symm
  have hterm : ∀ u, 0 ≤ w u * ((SignType.cast (y u) : ℝ) - SignType.cast (x u)) := fun u => by
    apply mul_nonneg (hw u)
    rw [hc, hc, sub_nonneg]
    exact_mod_cast cast_le_cast (hle u)
  have hv1 : 1 ≤ (SignType.cast (y v) : ℝ) - SignType.cast (x v) := by
    rw [hc, hc, le_sub_iff_add_le']
    exact_mod_cast (by have := cast_add_one_le (lt_of_le_of_ne (hle v) hv); omega :
      (SignType.cast (x v) : ℤ) + 1 ≤ SignType.cast (y v))
  have hδv : δ ≤ w v * ((SignType.cast (y v) : ℝ) - SignType.cast (x v)) := by
    have := mul_le_mul_of_nonneg_left hv1 (hw v)
    linarith [hδ v]
  have hsum := Finset.single_le_sum (fun u _ => hterm u) (mem_univ v)
  have : wmargin w y - wmargin w x = ∑ u, w u * ((SignType.cast (y u) : ℝ) - SignType.cast (x u)) := by
    simp only [wmargin, ← Finset.sum_sub_distrib, mul_sub]
  linarith

theorem wmajority_byStanding : ByStanding w (wmajority w) := by
  intro x y h1 h2
  simp only [wmajority, wmargin_eq, h1, h2]

theorem ByStanding.standingAnonymous {D : Rule V} (hD : ByStanding w D) : StandingAnonymous w D := by
  intro σ hσ x
  have key : ∀ c : SignType, ∑ v ∈ univ.filter (fun v => (x ∘ σ) v = c), w v =
      ∑ v ∈ univ.filter (fun v => x v = c), w v := by
    intro c
    rw [Finset.sum_filter, Finset.sum_filter]
    have : ∀ v, (if (x ∘ σ) v = c then w v else 0) = (fun u => if x u = c then w u else 0) (σ v) := by
      intro v; simp [hσ v]
    simp only [this]
    exact Equiv.sum_comp σ (fun u => if x u = c then w u else 0)
  exact hD _ _ (key 1) (key (-1))

theorem wmajority_neutral : Neutral (wmajority w) := by
  intro x
  simp only [wmajority, wmargin_neg, Left.sign_neg]

theorem wmajority_standingResponsive : StandingResponsive w (wmajority w) := by
  intro x y hxy h0
  exact sign_pos (lt_of_le_of_lt (sign_nonneg_iff.1 h0) hxy)

theorem wmajority_responsive (hw : ∀ v, 0 < w v) : PositivelyResponsive (wmajority w) := by
  obtain h | ⟨v⟩ := isEmpty_or_nonempty V
  · intro x y _ hne; exact absurd (funext fun v => (h.false v).elim) hne
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty w
    have hδ : ∀ u, w u₀ ≤ w u := fun u => by rw [← hu₀]; exact Finset.inf'_le _ (mem_univ u)
    intro x y hle hne h0
    have := wmargin_step w hδ (fun u => (hw u).le) hle hne
    exact sign_pos (by linarith [sign_nonneg_iff.1 h0, hw u₀])

theorem wmajority_may_axioms (hw : ∀ v, 0 < w v) :
    StandingAnonymous w (wmajority w) ∧ Neutral (wmajority w) ∧ PositivelyResponsive (wmajority w) :=
  ⟨(wmajority_byStanding w).standingAnonymous, wmajority_neutral w, wmajority_responsive w hw⟩

theorem wmajority_eq_zero_iff (x : Profile V) : wmajority w x = 0 ↔ standingFor w x = standingAgainst w x := by
  simp only [wmajority, sign_eq_zero_iff, wmargin_eq, sub_eq_zero]

theorem weighted_may {D : Rule V} :
    (ByStanding w D ∧ Neutral D ∧ StandingResponsive w D) ↔ D = wmajority w := by
  constructor
  · rintro ⟨hB, hN, hS⟩
    have hD0 : D 0 = 0 := by
      have := hN 0
      rw [neg_zero] at this
      exact SignType.self_eq_neg_iff.1 this
    have hm0 : wmargin w 0 = 0 := by simp [wmargin]
    funext x
    rcases lt_trichotomy (wmargin w x) 0 with h | h | h
    · have hx' : D (-x) = 1 := hS 0 (-x) (by rw [hm0, wmargin_neg]; linarith) (by rw [hD0])
      rw [hN x] at hx'
      rw [wmajority, sign_neg h, ← neg_neg (D x), hx']
    · have hst := standing_neg w x
      have heq : standingFor w x = standingAgainst w x := by rw [wmargin_eq] at h; linarith
      have h1 : D (-x) = D x := hB _ _ (by rw [hst.1, heq]) (by rw [hst.2, heq])
      rw [hN x] at h1
      rw [wmajority, h, sign_zero]
      exact SignType.neg_eq_self_iff.1 h1
    · rw [wmajority, sign_pos h]
      exact hS 0 x (by rw [hm0]; exact h) (by rw [hD0])
  · rintro rfl
    exact ⟨wmajority_byStanding w, wmajority_neutral w, wmajority_standingResponsive w⟩

theorem pass_above_tie {D : Rule V} (hB : ByStanding w D) (hN : Neutral D) (hP : PositivelyResponsive D)
    {x y : Profile V} (hyx : y ≤ x) (hne : y ≠ x) (htie : standingFor w y = standingAgainst w y) : D x = 1 := by
  have hst := standing_neg w y
  have h1 : D (-y) = D y := hB _ _ (by rw [hst.1, htie]) (by rw [hst.2, htie])
  rw [hN y] at h1
  have hy : D y = 0 := SignType.neg_eq_self_iff.1 h1
  exact hP y x hyx hne (by rw [hy])

theorem wmajority_const {c : ℝ} (hc : 0 < c) : wmajority (fun _ : V => c) = majority := by
  funext x
  have : wmargin (fun _ : V => c) x = c * (margin x : ℝ) := by
    simp only [wmargin, margin, ← Finset.mul_sum, Int.cast_sum, SignType.intCast_cast]
  rw [wmajority, majority, this, sign_mul, sign_pos hc, one_mul]
  exact sign_intCast (margin x)

def forAgainst [DecidableEq V] (u v : V) : Profile V := fun t => if t = u then 1 else if t = v then -1 else 0

theorem wmargin_forAgainst [DecidableEq V] {u v : V} (huv : u ≠ v) : wmargin w (forAgainst u v) = w u - w v := by
  rw [wmargin, Fintype.sum_eq_add u v huv (fun t ht => by simp [forAgainst, ht.1, ht.2])]
  simp [forAgainst, huv.symm]
  ring

theorem wmajority_not_anonymous [DecidableEq V] {u v : V} (huv : u ≠ v) (hw : w u ≠ w v) :
    ¬ Anonymous (wmajority w) := by
  intro h
  have hs := h (Equiv.swap u v) (forAgainst u v)
  have hcomp : wmargin w (forAgainst u v ∘ Equiv.swap u v) = w v - w u := by
    rw [wmargin, Fintype.sum_eq_add u v huv (fun t ht => by
      simp [forAgainst, Equiv.swap_apply_of_ne_of_ne ht.1 ht.2, ht.1, ht.2])]
    simp [forAgainst, Equiv.swap_apply_left, Equiv.swap_apply_right, huv.symm]
    ring
  simp only [wmajority, hcomp, wmargin_forAgainst w huv] at hs
  rcases lt_or_gt_of_ne hw with hlt | hlt
  · rw [sign_pos (by linarith), sign_neg (by linarith)] at hs; exact absurd hs (by decide)
  · rw [sign_neg (by linarith), sign_pos (by linarith)] at hs; exact absurd hs (by decide)

theorem may_independent_anonymity [DecidableEq V] {u v : V} (huv : u ≠ v) :
    Neutral (wmajority fun t : V => if t = u then (2 : ℝ) else 1) ∧
    PositivelyResponsive (wmajority fun t : V => if t = u then (2 : ℝ) else 1) ∧
    ¬ Anonymous (wmajority fun t : V => if t = u then (2 : ℝ) else 1) :=
  ⟨wmajority_neutral _, wmajority_responsive _ (fun t => by split_ifs <;> norm_num),
    wmajority_not_anonymous _ huv (by simp [huv.symm])⟩

theorem headcount_counterexample [DecidableEq V] {u v : V} (huv : u ≠ v) (hw : w u < w v) :
    StandingAnonymous w (majority : Rule V) ∧ Neutral (majority : Rule V) ∧
      PositivelyResponsive (majority : Rule V) ∧
      majority (forAgainst u v) = 0 ∧ wmajority w (forAgainst u v) = -1 := by
  refine ⟨fun σ _ x => majority_anonymous σ x, majority_neutral, majority_responsive, ?_, ?_⟩
  · have : margin (forAgainst u v) = 0 := by
      rw [margin, Fintype.sum_eq_add u v huv (fun t ht => by simp [forAgainst, ht.1, ht.2])]
      simp [forAgainst, huv.symm]
    simp [majority, this]
  · rw [wmajority, wmargin_forAgainst w huv, sign_neg (by linarith)]

noncomputable def narrow (c : ℝ) : Rule V := fun x =>
  if |wmargin w x| = c then -SignType.sign (wmargin w x) else SignType.sign (wmargin w x)

theorem narrow_byStanding (c : ℝ) : ByStanding w (narrow w c) := by
  intro x y h1 h2
  simp only [narrow, wmargin_eq, h1, h2]

theorem narrow_neutral (c : ℝ) : Neutral (narrow w c) := by
  intro x
  simp only [narrow, wmargin_neg, abs_neg, Left.sign_neg]
  split_ifs <;> rfl

theorem narrow_responsive {δ c : ℝ} (hδ : ∀ v, δ ≤ w v) (hw : ∀ v, 0 ≤ w v) (hc : 0 < c) (h2c : 2 * c < δ) :
    PositivelyResponsive (narrow w c) := by
  intro x y hle hne h0
  have hstep := wmargin_step w hδ hw hle hne
  have hm' : c < wmargin w y := by
    unfold narrow at h0
    split_ifs at h0 with hm
    · have hnp : wmargin w x ≤ 0 := by
        by_contra hpos
        rw [sign_pos (not_le.1 hpos)] at h0
        exact absurd h0 (by decide)
      rw [abs_of_nonpos hnp] at hm
      linarith
    · have := sign_nonneg_iff.1 h0
      linarith
  have habs : |wmargin w y| ≠ c := by
    rw [abs_of_pos (by linarith)]; exact ne_of_gt hm'
  simp only [narrow, habs, ite_false]
  exact sign_pos (by linarith)

theorem narrow_reverses {c : ℝ} (hc : 0 < c) {x : Profile V} (hx : wmargin w x = c) :
    narrow w c x = -1 ∧ wmajority w x = 1 := by
  refine ⟨?_, by rw [wmajority, hx, sign_pos hc]⟩
  simp only [narrow, hx, abs_of_pos hc, ite_true, sign_pos hc]

theorem weighted_may_fails {δ c : ℝ} (hδ : ∀ v, δ ≤ w v) (hw : ∀ v, 0 ≤ w v) (hc : 0 < c) (h2c : 2 * c < δ)
    {x : Profile V} (hx : wmargin w x = c) :
    ∃ D : Rule V, ByStanding w D ∧ Neutral D ∧ PositivelyResponsive D ∧ D x = -1 ∧ wmajority w x = 1 :=
  ⟨narrow w c, narrow_byStanding w c, narrow_neutral w c, narrow_responsive w hδ hw hc h2c,
    narrow_reverses w hc hx⟩

theorem may_independent [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (∃ D : Rule V, ¬ Anonymous D ∧ Neutral D ∧ PositivelyResponsive D) ∧
    (∃ D : Rule V, Anonymous D ∧ ¬ Neutral D ∧ PositivelyResponsive D) ∧
    (∃ D : Rule V, Anonymous D ∧ Neutral D ∧ ¬ PositivelyResponsive D) := by
  obtain ⟨h1, h2, h3⟩ := may_independent_anonymity huv
  exact ⟨⟨_, h3, h1, h2⟩, ⟨quota 1, quota_anonymous 1, quota_not_neutral 1, quota_responsive 1⟩,
    ⟨lead 2, lead_anonymous 2, lead_neutral (by norm_num), lead_not_responsive le_rfl u⟩⟩

end Weighted

section Lineages

variable {V Λ : Type*} [Fintype V] [Fintype Λ] [DecidableEq Λ] (ℓ : V → Λ)

noncomputable def lineageWeight (v : V) : ℝ := 1 / ((univ.filter fun u => ℓ u = ℓ v).card : ℝ)

omit [Fintype Λ] in

theorem lineageWeight_pos (v : V) : 0 < lineageWeight ℓ v := by
  have : 0 < (univ.filter fun u => ℓ u = ℓ v).card := Finset.card_pos.2 ⟨v, by simp⟩
  unfold lineageWeight
  positivity

omit [Fintype Λ] in

theorem lineage_total (v : V) : ∑ u ∈ univ.filter (fun u => ℓ u = ℓ v), lineageWeight ℓ u = 1 := by
  have hpos : (0 : ℝ) < (univ.filter fun u => ℓ u = ℓ v).card := by
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp⟩
  have : ∀ u ∈ univ.filter (fun u => ℓ u = ℓ v),
      lineageWeight ℓ u = 1 / ((univ.filter fun u' => ℓ u' = ℓ v).card : ℝ) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    unfold lineageWeight
    rw [hu]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem abs_cast_le_one (a : SignType) : |(SignType.cast a : ℝ)| ≤ 1 := by
  cases a <;> simp

omit [Fintype Λ] in

theorem lineage_net_le (x : Profile V) (v : V) :
    |∑ u ∈ univ.filter (fun u => ℓ u = ℓ v), lineageWeight ℓ u * (SignType.cast (x u) : ℝ)| ≤ 1 := by
  calc _ ≤ ∑ u ∈ univ.filter (fun u => ℓ u = ℓ v), |lineageWeight ℓ u * (SignType.cast (x u) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ univ.filter (fun u => ℓ u = ℓ v), lineageWeight ℓ u := Finset.sum_le_sum fun u _ => by
        rw [abs_mul, abs_of_pos (lineageWeight_pos ℓ u)]
        exact mul_le_of_le_one_right (lineageWeight_pos ℓ u).le (abs_cast_le_one (x u))
    _ = 1 := lineage_total ℓ v

theorem wmargin_bloc (hℓ : Function.Surjective ℓ) (y : Profile Λ) :
    wmargin (lineageWeight ℓ) (y ∘ ℓ) = (margin y : ℝ) := by
  rw [wmargin, ← Finset.sum_fiberwise univ ℓ, margin, Int.cast_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  obtain ⟨v, rfl⟩ := hℓ L
  have hpos : (0 : ℝ) < (univ.filter fun u => ℓ u = ℓ v).card := by
    exact_mod_cast Finset.card_pos.2 ⟨v, by simp⟩
  have : ∀ u ∈ univ.filter (fun u => ℓ u = ℓ v), lineageWeight ℓ u * (SignType.cast ((y ∘ ℓ) u) : ℝ) =
      1 / ((univ.filter fun u' => ℓ u' = ℓ v).card : ℝ) * (SignType.cast (y (ℓ v)) : ℝ) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    unfold lineageWeight
    rw [Function.comp_apply, hu]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, SignType.intCast_cast]
  field_simp

theorem wmajority_bloc (hℓ : Function.Surjective ℓ) (y : Profile Λ) :
    wmajority (lineageWeight ℓ) (y ∘ ℓ) = majority y := by
  rw [wmajority, wmargin_bloc ℓ hℓ, majority]
  exact sign_intCast (margin y)

end Lineages

def lin7 : Fin 7 → Fin 2 := fun v => if v.val < 3 then 0 else 1

noncomputable def w7 : Fin 7 → ℝ := fun v => if v.val < 3 then 1 / 3 else 1 / 4

theorem w7_eq : lineageWeight lin7 = w7 := by
  have hc : ∀ v : Fin 7, (univ.filter fun u => lin7 u = lin7 v).card = if v.val < 3 then 3 else 4 := by decide
  funext v
  rw [lineageWeight, hc, w7]
  split_ifs <;> norm_num

def x7 : Profile (Fin 7) := fun v => if v = 0 then 1 else if v = 3 then -1 else 0

theorem wmargin_x7 : wmargin w7 x7 = 1 / 12 := by
  simp [wmargin, Fin.sum_univ_seven, w7, x7]
  norm_num

theorem lineages_counterexample :
    ∃ D : Rule (Fin 7), ByStanding w7 D ∧ Neutral D ∧ PositivelyResponsive D ∧ D x7 = -1 ∧
      wmajority w7 x7 = 1 :=
  weighted_may_fails w7 (δ := 1 / 4) (c := 1 / 12)
    (fun v => by unfold w7; split_ifs <;> norm_num) (fun v => by unfold w7; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) wmargin_x7

section RaeTaylor

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Decision (V : Type*) := Finset V → Bool

def Wins (f : Decision V) (S : Finset V) (v : V) : Prop := (v ∈ S ↔ f S = true)

instance (f : Decision V) (S : Finset V) : DecidablePred (Wins f S) := fun v =>
  inferInstanceAs (Decidable (v ∈ S ↔ f S = true))

noncomputable def winStanding (w : V → ℝ) (f : Decision V) (S : Finset V) : ℝ :=
  ∑ v ∈ univ.filter (Wins f S), w v

noncomputable def loseStanding (w : V → ℝ) (f : Decision V) (S : Finset V) : ℝ :=
  ∑ v ∈ univ.filter (fun v => ¬ Wins f S v), w v

def IsMajority (w : V → ℝ) (f : Decision V) : Prop :=
  ∀ S : Finset V, (∑ v ∈ Sᶜ, w v < ∑ v ∈ S, w v → f S = true) ∧ (∑ v ∈ S, w v < ∑ v ∈ Sᶜ, w v → f S = false)

theorem winStanding_eq (w : V → ℝ) (f : Decision V) (S : Finset V) :
    winStanding w f S = if f S = true then ∑ v ∈ S, w v else ∑ v ∈ Sᶜ, w v := by
  unfold winStanding
  split_ifs with h
  · congr 1; ext v; simp [Wins, h]
  · congr 1; ext v; simp [Wins, h]

theorem lose_add_win (w : V → ℝ) (f : Decision V) (S : Finset V) :
    loseStanding w f S + winStanding w f S = ∑ v, w v := by
  rw [loseStanding, winStanding, add_comm]
  exact Finset.sum_filter_add_sum_filter_not univ (Wins f S) w

theorem winStanding_le {w : V → ℝ} {g : Decision V} (hg : IsMajority w g) (f : Decision V) (S : Finset V) :
    winStanding w f S ≤ winStanding w g S := by
  rw [winStanding_eq, winStanding_eq]
  rcases lt_trichotomy (∑ v ∈ Sᶜ, w v) (∑ v ∈ S, w v) with h | h | h
  · rw [(hg S).1 h]; split_ifs <;> first | linarith | simp_all
  · split_ifs <;> linarith
  · rw [(hg S).2 h]; split_ifs <;> first | linarith | simp_all

theorem isMajority_iff {w : V → ℝ} {f : Decision V} :
    IsMajority w f ↔ ∀ g S, winStanding w g S ≤ winStanding w f S := by
  refine ⟨fun hf g S => winStanding_le hf g S, fun h S => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · by_contra hne
    have := h (fun _ => true) S
    rw [winStanding_eq, winStanding_eq] at this
    simp only [hne, ite_true, ite_false] at this
    linarith
  · by_contra hne
    have hne' : f S = true := by simpa using hne
    have := h (fun _ => false) S
    rw [winStanding_eq, winStanding_eq] at this
    simp only [hne', ite_true] at this
    simp at this
    linarith

theorem loseStanding_le {w : V → ℝ} {g : Decision V} (hg : IsMajority w g) (f : Decision V) (S : Finset V) :
    loseStanding w g S ≤ loseStanding w f S := by
  have h1 := lose_add_win w f S
  have h2 := lose_add_win w g S
  linarith [winStanding_le hg f S]

theorem expected_lose_le {w : V → ℝ} {g : Decision V} (hg : IsMajority w g) (μ : Finset V → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (f : Decision V) :
    ∑ S, μ S * loseStanding w g S ≤ ∑ S, μ S * loseStanding w f S :=
  Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (loseStanding_le hg f S) (hμ S)

noncomputable def veilValue (w : V → ℝ) (μ : Finset V → ℝ) (φ : ℝ → ℝ) (f : Decision V) : ℝ :=
  ∑ S, μ S * ∑ v, w v * φ (if Wins f S v then 1 else 0)

theorem inner_eq (w : V → ℝ) (φ : ℝ → ℝ) (f : Decision V) (S : Finset V) :
    ∑ v, w v * φ (if Wins f S v then 1 else 0) = φ 0 * ∑ v, w v + (φ 1 - φ 0) * winStanding w f S := by
  rw [winStanding, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem veilValue_le {w : V → ℝ} {g : Decision V} (hg : IsMajority w g) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Decision V) :
    veilValue w μ φ f ≤ veilValue w μ φ g := by
  unfold veilValue
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hμ S)
  rw [inner_eq, inner_eq]
  have h01 : 0 ≤ φ 1 - φ 0 := sub_nonneg.2 (hφ zero_le_one)
  have := mul_le_mul_of_nonneg_left (winStanding_le hg f S) h01
  linarith

theorem veilValue_le_of_chooser {w : V → ℝ} {g : Decision V} (hg : IsMajority w g) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Chooser φ) (f : Decision V) :
    veilValue w μ φ f ≤ veilValue w μ φ g :=
  veilValue_le hg hμ hφ.1 f

theorem isMajority_of_best {w : V → ℝ} {f : Decision V}
    (h : ∀ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) → ∀ g, veilValue w μ id g ≤ veilValue w μ id f) :
    IsMajority w f := by
  refine isMajority_iff.2 fun g S => ?_
  have := h (fun T => if T = S then 1 else 0) (fun T => by split_ifs <;> norm_num) g
  simp only [veilValue, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true] at this
  rw [inner_eq, inner_eq] at this
  simpa using this

def quotaRule (q : ℕ) : Decision V := fun S => decide (q ≤ S.card)

noncomputable def chanceQ (π : Finset V → ℝ) (i : V) (q : ℕ) : ℝ :=
  ∑ S : Finset V, π (S.erase i) / 2 * (if Wins (quotaRule q) S i then 1 else 0)

theorem chanceQ_eq (π : Finset V → ℝ) (i : V) (q : ℕ) :
    chanceQ π i q = (∑ T ∈ (univ.erase i).powerset, π T) / 2 +
      (∑ T ∈ (univ.erase i).powerset.filter (fun T => T.card + 1 = q), π T) / 2 := by
  have hU : (univ : Finset (Finset V)) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i), powerset_univ]
  rw [chanceQ, hU, Finset.sum_powerset_insert (notMem_erase i univ), Finset.sum_filter, Finset.sum_div,
    Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hiT : i ∉ T := fun h => notMem_erase i univ (mem_powerset.1 hT h)
  rw [erase_insert hiT, erase_eq_of_notMem hiT]
  have h1 : Wins (quotaRule q) T i ↔ T.card < q := by simp [Wins, quotaRule, hiT]
  have h2 : Wins (quotaRule q) (insert i T) i ↔ q ≤ T.card + 1 := by
    simp [Wins, quotaRule, card_insert_of_notMem hiT]
  have e1 : (if Wins (quotaRule q) T i then (1 : ℝ) else 0) = if T.card < q then 1 else 0 := if_congr h1 rfl rfl
  have e2 : (if Wins (quotaRule q) (insert i T) i then (1 : ℝ) else 0) = if q ≤ T.card + 1 then 1 else 0 :=
    if_congr h2 rfl rfl
  rw [e1, e2]
  split_ifs <;> first | ring1 | (exfalso; omega)

def gain (N q : ℕ) : ℕ := if q = 0 then 0 else N.choose (q - 1)

theorem card_filter_succ (i : V) (q : ℕ) :
    ((univ.erase i).powerset.filter (fun T => T.card + 1 = q)).card = gain (Fintype.card V - 1) q := by
  unfold gain
  split_ifs with hq
  · subst hq
    simp
  · have : (univ.erase i).powerset.filter (fun T => T.card + 1 = q) = powersetCard (q - 1) (univ.erase i) := by
      rw [powersetCard_eq_filter]
      exact Finset.filter_congr fun T _ => by omega
    rw [this, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ]

noncomputable def winChance (i : V) (q : ℕ) : ℝ := chanceQ (fun _ => 1 / 2 ^ (Fintype.card V - 1)) i q

theorem winChance_eq (i : V) (q : ℕ) :
    winChance i q = 1 / 2 + (gain (Fintype.card V - 1) q : ℝ) / 2 ^ Fintype.card V := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨i⟩)).symm⟩
  rw [winChance, chanceQ_eq, Finset.sum_const, Finset.sum_const, card_powerset, card_filter_succ,
    card_erase_of_mem (mem_univ i), card_univ, hm, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem choose_lt_succ {N k : ℕ} (h : 2 * (k + 1) ≤ N) : N.choose k < N.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : 0 < N.choose k := Nat.choose_pos (by omega)
  have h3 : N.choose k * (k + 1) < N.choose k * (N - k) := Nat.mul_lt_mul_of_pos_left (by omega) h2
  rw [← h1] at h3
  exact Nat.lt_of_mul_lt_mul_right h3

theorem choose_lt_of_lt {N k j : ℕ} (hkj : k < j) (hj : 2 * j ≤ N) : N.choose k < N.choose j := by
  revert hj
  induction j, hkj using Nat.le_induction with
  | base => intro hj; exact choose_lt_succ hj
  | succ j hkj ih => intro hj; exact (ih (by omega)).trans (choose_lt_succ hj)

theorem choose_lt_middle_even {m k : ℕ} (hk : k ≠ m) : (2 * m).choose k < (2 * m).choose m := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact choose_lt_of_lt h le_rfl
  · by_cases hk2 : k ≤ 2 * m
    · rw [← Nat.choose_symm hk2]; exact choose_lt_of_lt (by omega) le_rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.choose_pos (by omega)

theorem choose_lt_middle_odd {m k : ℕ} (hk : k ≠ m) (hk' : k ≠ m + 1) :
    (2 * m + 1).choose k < (2 * m + 1).choose m := by
  rcases lt_or_gt_of_ne hk with h | h
  · exact choose_lt_of_lt h (by omega)
  · by_cases hk2 : k ≤ 2 * m + 1
    · rw [← Nat.choose_symm hk2]; exact choose_lt_of_lt (by omega) (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.choose_pos (by omega)

theorem gain_odd (m q : ℕ) :
    gain (2 * m) q ≤ gain (2 * m) (m + 1) ∧ (gain (2 * m) q = gain (2 * m) (m + 1) ↔ q = m + 1) := by
  have hm : gain (2 * m) (m + 1) = (2 * m).choose m := by simp [gain]
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  rw [hm]
  by_cases hq : q = 0
  · subst hq
    simp only [gain, ite_true]
    omega
  · have hg : gain (2 * m) q = (2 * m).choose (q - 1) := by simp [gain, hq]
    rw [hg]
    by_cases hq' : q - 1 = m
    · rw [hq']; omega
    · have := choose_lt_middle_even hq'
      omega

theorem gain_even (m q : ℕ) :
    gain (2 * m + 1) q ≤ gain (2 * m + 1) (m + 1) ∧ gain (2 * m + 1) (m + 2) = gain (2 * m + 1) (m + 1) ∧
      (gain (2 * m + 1) q = gain (2 * m + 1) (m + 1) ↔ q = m + 1 ∨ q = m + 2) := by
  have hm : gain (2 * m + 1) (m + 1) = (2 * m + 1).choose m := by simp [gain]
  have hm2 : gain (2 * m + 1) (m + 2) = (2 * m + 1).choose m := by
    simp only [gain, show m + 2 ≠ 0 by omega, ite_false, show m + 2 - 1 = m + 1 by omega]
    exact Nat.choose_symm_half m
  have hpos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
  rw [hm, hm2]
  refine ⟨?_, rfl, ?_⟩ <;> by_cases hq : q = 0
  · subst hq; simp only [gain, ite_true]; omega
  · have hg : gain (2 * m + 1) q = (2 * m + 1).choose (q - 1) := by simp [gain, hq]
    rw [hg]
    by_cases h1 : q - 1 = m
    · rw [h1]
    · by_cases h2 : q - 1 = m + 1
      · rw [h2, Nat.choose_symm_half]
      · exact (choose_lt_middle_odd h1 h2).le
  · subst hq; simp only [gain, ite_true]; omega
  · have hg : gain (2 * m + 1) q = (2 * m + 1).choose (q - 1) := by simp [gain, hq]
    rw [hg]
    by_cases h1 : q - 1 = m
    · rw [h1]; omega
    · by_cases h2 : q - 1 = m + 1
      · rw [h2, Nat.choose_symm_half]; omega
      · have := choose_lt_middle_odd h1 h2
        omega

theorem raeTaylor_odd {m : ℕ} (hn : Fintype.card V = 2 * m + 1) (i : V) (q : ℕ) :
    winChance i q ≤ winChance i (m + 1) ∧ (winChance i q = winChance i (m + 1) ↔ q = m + 1) := by
  have hN : Fintype.card V - 1 = 2 * m := by omega
  obtain ⟨hle, hiff⟩ := gain_odd m q
  rw [winChance_eq, winChance_eq, hN]
  refine ⟨by gcongr, ?_⟩
  rw [add_right_inj, div_left_inj₀ (by positivity), Nat.cast_inj]
  exact hiff

theorem raeTaylor_even {m : ℕ} (hn : Fintype.card V = 2 * m + 2) (i : V) (q : ℕ) :
    winChance i q ≤ winChance i (m + 1) ∧ winChance i (m + 2) = winChance i (m + 1) ∧
      (winChance i q = winChance i (m + 1) ↔ q = m + 1 ∨ q = m + 2) := by
  have hN : Fintype.card V - 1 = 2 * m + 1 := by omega
  obtain ⟨hle, heq, hiff⟩ := gain_even m q
  rw [winChance_eq, winChance_eq, winChance_eq, hN]
  refine ⟨by gcongr, by rw [heq], ?_⟩
  rw [add_right_inj, div_left_inj₀ (by positivity), Nat.cast_inj]
  exact hiff

theorem chanceQ_le_iff (π : Finset V → ℝ) (i : V) (q q' : ℕ) :
    chanceQ π i q ≤ chanceQ π i q' ↔
      ∑ T ∈ (univ.erase i).powerset.filter (fun T => T.card + 1 = q), π T ≤
        ∑ T ∈ (univ.erase i).powerset.filter (fun T => T.card + 1 = q'), π T := by
  rw [chanceQ_eq, chanceQ_eq]
  constructor <;> intro h <;> linarith

noncomputable def blocPrior (i : V) (T : Finset V) : ℝ :=
  (if T = ∅ then 1 / 2 else 0) + (if T = univ.erase i then 1 / 2 else 0)

theorem blocPrior_symm (i : V) {T : Finset V} (hT : T ⊆ univ.erase i) :
    blocPrior i ((univ.erase i) \ T) = blocPrior i T := by
  unfold blocPrior
  by_cases h0 : T = ∅
  · subst h0
    rw [sdiff_empty]
    by_cases hR : univ.erase i = (∅ : Finset V)
    · rw [hR]
    · simp only [hR, Ne.symm hR, ite_true, ite_false]
      ring
  · by_cases h1 : T = univ.erase i
    · subst h1
      rw [sdiff_self, bot_eq_empty]
      simp only [h0, Ne.symm h0, ite_true, ite_false]
      ring
    · have e1 : univ.erase i \ T ≠ ∅ := by
        intro h
        exact h1 (Finset.Subset.antisymm hT (Finset.sdiff_eq_empty_iff_subset.1 h))
      have e2 : univ.erase i \ T ≠ univ.erase i := by
        intro h
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 h0
        have : t ∈ univ.erase i \ T := by rw [h]; exact hT ht
        exact (Finset.mem_sdiff.1 this).2 ht
      simp [e1, e2, h0, h1]

theorem bloc_counterexample {m : ℕ} (hn : Fintype.card V = 2 * m + 1) (hm : 1 ≤ m) (i : V) :
    chanceQ (blocPrior i) i (m + 1) = 1 / 2 ∧ chanceQ (blocPrior i) i 1 = 3 / 4 := by
  have hR : (univ.erase i).card = 2 * m := by rw [card_erase_of_mem (mem_univ i), card_univ, hn]; rfl
  have hRne : univ.erase i ≠ (∅ : Finset V) := by
    intro h; rw [h, card_empty] at hR; omega
  have htot : ∑ T ∈ (univ.erase i).powerset, blocPrior i T = 1 := by
    simp only [blocPrior, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_powerset, empty_subset,
      Finset.Subset.refl, ite_true]
    norm_num
  have hmaj : ∑ T ∈ (univ.erase i).powerset.filter (fun T => T.card + 1 = m + 1), blocPrior i T = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    simp only [mem_filter, mem_powerset] at hT
    have h1 : T ≠ ∅ := by intro h; rw [h, card_empty] at hT; omega
    have h2 : T ≠ univ.erase i := by intro h; rw [h, hR] at hT; omega
    simp [blocPrior, h1, h2]
  have hone : (univ.erase i).powerset.filter (fun T => T.card + 1 = 1) = {∅} := by
    ext T
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact Finset.card_eq_zero.1 (by omega)
    · rintro rfl
      exact ⟨empty_subset _, by simp⟩
  rw [chanceQ_eq, chanceQ_eq, htot, hmaj, hone, Finset.sum_singleton]
  simp only [blocPrior, ite_true, Ne.symm hRne, ite_false]
  norm_num

theorem three_voters : winChance (0 : Fin 3) 2 = 3 / 4 ∧ winChance (0 : Fin 3) 3 = 5 / 8 := by
  rw [winChance_eq, winChance_eq]
  simp [gain]
  norm_num

theorem loseStanding_one (f : Decision V) (S : Finset V) :
    loseStanding (fun _ => (1 : ℝ)) f S = (univ.filter fun v => ¬ Wins f S v).card := by
  simp [loseStanding]

open Classical in

theorem core_veil_majority {W : World} (C : Contract W) (E : Finset W.Being) {g : Decision E}
    (hg : IsMajority (fun b : E => C.chance b.1) g) {μ : Finset E → ℝ} (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (f : Decision E) :
    veilValue (fun b : E => C.chance b.1) μ φ f ≤ veilValue (fun b : E => C.chance b.1) μ φ g :=
  veilValue_le_of_chooser hg hμ hφ f

end RaeTaylor

noncomputable def stakeWelfare (pass : Bool) (v : Fin 3) : ℝ :=
  if v.val < 2 then (if pass then 1 else 0) else (if pass then 0 else 3)

theorem unequal_stakes :
    majority (fun v : Fin 3 => if v.val < 2 then (1 : SignType) else -1) = 1 ∧
    ∑ v, (1 / 3 : ℝ) * id (stakeWelfare true v) < ∑ v, (1 / 3 : ℝ) * id (stakeWelfare false v) ∧
    ∑ v, (1 / 3 : ℝ) * min (stakeWelfare false v) 1 < ∑ v, (1 / 3 : ℝ) * min (stakeWelfare true v) 1 ∧
    Chooser id ∧ Chooser fun x => min x 1 := by
  refine ⟨?_, ?_, ?_, chooser_id, chooser_min 1⟩
  · simp [majority, margin, Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three, stakeWelfare]
  · norm_num [Fin.sum_univ_three, stakeWelfare]

section Jury

variable (p : ℝ)

noncomputable def tail : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => p * tail N j + (1 - p) * tail N (j + 1)

noncomputable def point (N k : ℕ) : ℝ := (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

theorem point_succ (N j : ℕ) : point p (N + 1) (j + 1) = p * point p N j + (1 - p) * point p N (j + 1) := by
  simp only [point, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  rcases lt_or_ge j N with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, N = j + 1 + d := ⟨N - (j + 1), by omega⟩
    rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < j + 1)]
    push_cast
    ring

theorem tail_sub_succ (N j : ℕ) : tail p N j - tail p N (j + 1) = point p N j := by
  induction N generalizing j with
  | zero => cases j <;> simp [tail, point]
  | succ N ih =>
    cases j with
    | zero =>
      have h0 := ih 0
      simp only [tail] at h0 ⊢
      simp only [point, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at h0 ⊢
      rw [show tail p N 1 = 1 - (1 - p) ^ N by linarith]
      ring
    | succ j =>
      have e1 : tail p (N + 1) (j + 1) = p * tail p N j + (1 - p) * tail p N (j + 1) := by simp only [tail]
      have e2 : tail p (N + 1) (j + 1 + 1) = p * tail p N (j + 1) + (1 - p) * tail p N (j + 1 + 1) := by
        simp only [tail]
      rw [e1, e2, point_succ, ← ih j, ← ih (j + 1)]
      ring

theorem tail_eq_zero : ∀ (N j : ℕ), N < j → tail p N j = 0
  | 0, j + 1, _ => by simp [tail]
  | N + 1, j + 1, h => by
    simp only [tail]
    rw [tail_eq_zero N j (by omega), tail_eq_zero N (j + 1) (by omega)]
    ring

theorem tail_eq_sum (N j : ℕ) (hj : j ≤ N + 1) : tail p N j = ∑ k ∈ Ico j (N + 1), point p N k := by
  obtain ⟨d, hd⟩ : ∃ d, j + d = N + 1 := ⟨N + 1 - j, by omega⟩
  induction d generalizing j with
  | zero =>
    rw [add_zero] at hd
    subst hd
    rw [tail_eq_zero p N (N + 1) (by omega), Ico_self, sum_empty]
  | succ d ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ← ih (j + 1) (by omega) (by omega)]
    linarith [tail_sub_succ p N j]

noncomputable def jury (m : ℕ) : ℝ := tail p (2 * m + 1) (m + 1)

theorem jury_zero : jury p 0 = p := by
  simp [jury, tail]

theorem jury_one : jury p 1 = p ^ 2 * (3 - 2 * p) := by
  simp [jury, tail]
  ring

theorem jury_succ_sub (m : ℕ) :
    jury p (m + 1) - jury p m =
      ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (p - (1 - p)) := by
  have h3 : ∀ N j, tail p (N + 1) (j + 1) = p * tail p N j + (1 - p) * tail p N (j + 1) := fun N j => by
    simp only [tail]
  have hA := tail_sub_succ p (2 * m + 1) m
  have hC := tail_sub_succ p (2 * m + 1) (m + 1)
  have hpA : point p (2 * m + 1) m = ((2 * m + 1).choose m : ℝ) * p ^ m * (1 - p) ^ (m + 1) := by
    simp only [point]; rw [show 2 * m + 1 - m = m + 1 by omega]
  have hpC : point p (2 * m + 1) (m + 1) = ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ m := by
    simp only [point]; rw [show 2 * m + 1 - (m + 1) = m by omega, Nat.choose_symm_half]
  rw [hpA] at hA
  rw [hpC] at hC
  have e : jury p (m + 1) = tail p (2 * m + 1 + 1 + 1) (m + 1 + 1) := by
    simp only [jury]; congr 1
  rw [e, h3 (2 * m + 1 + 1) (m + 1), h3 (2 * m + 1) m, h3 (2 * m + 1) (m + 1), jury]
  linear_combination p ^ 2 * hA - (1 - p) ^ 2 * hC

theorem jury_mono {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) : Monotone (jury p) :=
  monotone_nat_of_le_succ fun m => by
    have h := jury_succ_sub p m
    have : 0 ≤ ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (p - (1 - p)) := by
      have h1 : 0 ≤ 1 - p := by linarith
      have h2 : 0 ≤ p - (1 - p) := by linarith
      have h3 : 0 ≤ p := by linarith
      positivity
    linarith

theorem jury_strictMono {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) : StrictMono (jury p) :=
  strictMono_nat_of_lt_succ fun m => by
    have h := jury_succ_sub p m
    have : 0 < ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (p - (1 - p)) := by
      have h1 : 0 < 1 - p := by linarith
      have h2 : 0 < p - (1 - p) := by linarith
      have h3 : 0 < p := by linarith
      have h4 : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      positivity
    linarith

theorem jury_strictAnti {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : StrictAnti (jury p) :=
  strictAnti_nat_of_succ_lt fun m => by
    have h := jury_succ_sub p m
    have : ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (p - (1 - p)) < 0 := by
      have h1 : 0 < 1 - p := by linarith
      have h4 : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have h5 : 0 < ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) := by positivity
      exact mul_neg_of_pos_of_neg h5 (by linarith)
    linarith

theorem jury_ge {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (m : ℕ) : p ≤ jury p m := by
  have := jury_mono hp hp1 (Nat.zero_le m)
  rwa [jury_zero] at this

end Jury

section Competence

variable {W : World} {C : Contract W}

theorem competence_gt_half (hG : BadMinority C) {b : W.Being} (hb : W.actor b) :
    1 / 2 < 1 - C.pBad b / ∑ s ∈ C.states, C.prob s :=
  hG.good_share_gt_half hb

open Classical in

theorem competence_lt_one {b : W.Being} (hb : W.actor b) : 1 - C.pBad b / ∑ s ∈ C.states, C.prob s < 1 := by
  have h1 : 0 < C.pBad b := Contract.pBad_pos hb
  have h2 : C.pBad b ≤ ∑ s ∈ C.states, C.prob s := by
    unfold Contract.pBad
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  have h3 : 0 < C.pBad b / ∑ s ∈ C.states, C.prob s := div_pos h1 (h1.trans_le h2)
  linarith

theorem jury_strictMono_of_badMinority (hG : BadMinority C) {b : W.Being} (hb : W.actor b) :
    StrictMono (jury (1 - C.pBad b / ∑ s ∈ C.states, C.prob s)) :=
  jury_strictMono (competence_gt_half hG hb) (competence_lt_one hb)

theorem jury_ge_of_badMinority (hG : BadMinority C) {b : W.Being} (hb : W.actor b) (m : ℕ) :
    1 - C.pBad b / ∑ s ∈ C.states, C.prob s ≤ jury (1 - C.pBad b / ∑ s ∈ C.states, C.prob s) m :=
  jury_ge (competence_gt_half hG hb).le (competence_lt_one hb).le m

end Competence

section RaeTaylorStrict

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem winStanding_lt {w : V → ℝ} {g f : Decision V} (hg : IsMajority w g) {S : Finset V}
    (hne : ∑ v ∈ Sᶜ, w v ≠ ∑ v ∈ S, w v) (hfg : f S ≠ g S) :
    winStanding w f S < winStanding w g S := by
  rw [winStanding_eq, winStanding_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · have hgS : g S = true := (hg S).1 h
    have hfS : f S = false := by simpa [hgS] using hfg
    rw [hgS, hfS]
    simpa using h
  · have hgS : g S = false := (hg S).2 h
    have hfS : f S = true := by simpa [hgS] using hfg
    rw [hgS, hfS]
    simpa using h

theorem veilValue_lt {w : V → ℝ} {g f : Decision V} (hg : IsMajority w g) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (h01 : φ 0 < φ 1) {S : Finset V} (hS : 0 < μ S)
    (hne : ∑ v ∈ Sᶜ, w v ≠ ∑ v ∈ S, w v) (hfg : f S ≠ g S) :
    veilValue w μ φ f < veilValue w μ φ g := by
  unfold veilValue
  refine Finset.sum_lt_sum (fun T _ => mul_le_mul_of_nonneg_left ?_ (hμ T)) ⟨S, mem_univ S, ?_⟩
  · rw [inner_eq, inner_eq]
    have := mul_le_mul_of_nonneg_left (winStanding_le hg f T) (sub_nonneg.2 h01.le)
    linarith
  · refine mul_lt_mul_of_pos_left ?_ hS
    rw [inner_eq, inner_eq]
    have := mul_lt_mul_of_pos_left (winStanding_lt hg hne hfg) (sub_pos.2 h01)
    linarith

noncomputable def majorityOn (u : V → ℝ) (E : Finset V) : Decision V := fun S =>
  decide (∑ v ∈ Sᶜ ∩ E, u v < ∑ v ∈ S ∩ E, u v)

def only (u : V → ℝ) (E : Finset V) : V → ℝ := fun v => if v ∈ E then u v else 0

omit [Fintype V] in

theorem sum_only (u : V → ℝ) (E S : Finset V) : ∑ v ∈ S, only u E v = ∑ v ∈ S ∩ E, u v := by
  simp only [only]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem majorityOn_isMajority (u : V → ℝ) (E : Finset V) : IsMajority (only u E) (majorityOn u E) := by
  intro S
  rw [sum_only, sum_only]
  refine ⟨fun h => by simp [majorityOn, h], fun h => ?_⟩
  simp only [majorityOn, decide_eq_false_iff_not, not_lt]
  exact h.le

end RaeTaylorStrict

end Lex.Majority

namespace Lex.Majority

def maj3 (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3

theorem maj3_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : maj3 p < p := by
  have h : 0 < p * (1 - p) * (1 - 2 * p) := mul_pos (mul_pos h0 (by linarith)) (by linarith)
  unfold maj3
  nlinarith [h]

section Lot

def panelErr (ρ : ℝ) : ℝ := ρ ^ 3 + 3 * ρ ^ 2 * (1 - ρ)

theorem panelErr_eq (ρ : ℝ) : panelErr ρ = 3 * ρ ^ 2 - 2 * ρ ^ 3 := by
  unfold panelErr
  ring

theorem lot_panel_lt {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) : panelErr ρ < ρ := by
  rw [panelErr_eq]
  have := mul_pos (mul_pos h0 (by linarith : (0 : ℝ) < 1 - ρ)) (by linarith : (0 : ℝ) < 1 - 2 * ρ)
  nlinarith

theorem lot_panel_err (ρ : ℝ) : 1 - Majority.jury (1 - ρ) 1 = 3 * ρ ^ 2 - 2 * ρ ^ 3 := by
  rw [jury_one]
  ring

theorem panelErr_eq_jury (ρ : ℝ) : panelErr ρ = 1 - jury (1 - ρ) 1 := by
  rw [lot_panel_err, panelErr_eq]

variable {W : World} {C : Contract W}

theorem lot_panel_of_badMinority (hG : BadMinority C) {j : W.Being} (hj : W.actor j) :
    panelErr (C.pBad j / ∑ s ∈ C.states, C.prob s) < C.pBad j / ∑ s ∈ C.states, C.prob s := by
  have hpos : 0 < C.pBad j := Contract.pBad_pos hj
  obtain ⟨s₀, -⟩ := Contract.exists_bad (C := C) hj
  have hm : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  exact lot_panel_lt (div_pos hpos hm) (hG.share_lt_half hj)

end Lot

end Lex.Majority
