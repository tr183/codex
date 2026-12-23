import Lex.Assemble
import Lex.Axioms

open Finset

namespace Lex.Suffering

open Contract (expSuffering ProtectsExAnte superior_irrefl superior_trans exists_justifiedWithin_of_finite
  not_superior_of_lt)

variable {W : World}

noncomputable def goods (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) : ℝ :=
  C.good b (C.share l s b) (C.env l s (W.place b) (W.gen b))

theorem welfare_eq_goods (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) :
    C.welfare l s b = goods C l s b - C.suffering l s b :=
  C.welfare_eq l s b

def Rescues (C : Contract W) (l' l : C.Law) (s : C.State) (b : W.Being) : Prop :=
  l' ∈ C.feasible ∧ C.suffering l' s b < C.suffering l s b ∧ ¬ C.consents l s b ∧
    C.expWelfare l b < C.expWelfare l' b ∧
      ∀ b', C.suffering l s b' < C.suffering l' s b' → C.suffering l' s b' < C.suffering l s b

variable {C : Contract W}

theorem protects_iff (l : C.Law) : C.Protects l ↔ ∀ l' s b, ¬ Rescues C l' l s b := by
  constructor
  · rintro h l' s b ⟨hl', hlt, hc, he, hall⟩
    rcases h s b l' hl' hlt with hc' | he' | ⟨b', hsp, hb'⟩
    · exact hc hc'
    · exact absurd he' (not_le.2 he)
    · exact absurd hb' (not_le.2 (hall b' hsp))
  · intro h s b l' hl' hlt
    by_contra hne
    push Not at hne
    exact h l' s b ⟨hl', hlt, hne.1, hne.2.1, hne.2.2⟩

theorem protects_of_zero {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) :
    C.Protects l ∧ ProtectsExAnte C l := by
  refine ⟨fun s b l' _ hlt => ?_, fun s b l' _ hlt => ?_⟩ <;>
  · rw [h s b] at hlt
    exact absurd hlt (not_lt.2 (C.suffering_nonneg l' s b))

def GoodsFixed (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b, goods C l s b = goods C l' s b

def Stateless (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ s s' b, C.suffering l s b = C.suffering l s' b

def OneVictim (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l s b' → b = b'

def VictimsEqual (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l' s b' →
    C.chance b = C.chance b'

def SufferingFirst (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b s' c,
    C.suffering l' s' c < C.suffering l s b → C.welfare l s b < C.welfare l' s' c

def FloorAttained (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∃ s b, ∀ s' c, C.welfare l s b ≤ C.welfare l s' c

structure Triage (C : Contract W) : Prop where
  goods_fixed : GoodsFixed C
  stateless : Stateless C
  one_victim : OneVictim C
  victims_equal : VictimsEqual C
  suffering_first : SufferingFirst C

theorem sufferingFirst_of_goods_const (g : ℝ) (h : ∀ l ∈ C.feasible, ∀ s b, goods C l s b = g) :
    SufferingFirst C := by
  intro l hl l' hl' s b s' c hlt
  rw [welfare_eq_goods, welfare_eq_goods, h l hl, h l' hl']
  linarith

theorem expSuffering_of_stateless (hst : Stateless C) {l : C.Law} (hl : l ∈ C.feasible) (s : C.State)
    (b : W.Being) : expSuffering C l b = (∑ s' ∈ C.states, C.prob s') * C.suffering l s b := by
  rw [expSuffering, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by rw [hst l hl s' s b]

theorem protects_iff_exAnte (hst : Stateless C) {l : C.Law} (hl : l ∈ C.feasible) :
    C.Protects l ↔ ProtectsExAnte C l := by
  have key : ∀ s, ∀ l' ∈ C.feasible, ∀ b b',
      (C.suffering l s b ≤ C.suffering l' s b' ↔ expSuffering C l b ≤ expSuffering C l' b') := by
    intro s l' hl' b b'
    have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
    rw [expSuffering_of_stateless hst hl s, expSuffering_of_stateless hst hl' s]
    exact (mul_le_mul_iff_of_pos_left hP).symm
  have keylt : ∀ s, ∀ l' ∈ C.feasible, ∀ b',
      (C.suffering l s b' < C.suffering l' s b' ↔ expSuffering C l b' < expSuffering C l' b') := by
    intro s l' hl' b'
    have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
    rw [expSuffering_of_stateless hst hl s, expSuffering_of_stateless hst hl' s]
    exact ⟨fun h => mul_lt_mul_of_pos_left h hP, fun h => lt_of_mul_lt_mul_left h hP.le⟩
  constructor
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hsp, hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (keylt s l' hl' b').1 hsp, (key s l' hl' b b').1 hb'⟩)
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hsp, hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (keylt s l' hl' b').2 hsp, (key s l' hl' b b').2 hb'⟩)

def SparesFreely (C : Contract W) (l' l : C.Law) (s : C.State) (b : W.Being) : Prop :=
  C.suffering l' s b < C.suffering l s b ∧ goods C l s b ≤ goods C l' s b ∧
    ∀ s' c, C.welfare l s' c ≤ C.welfare l' s' c

def WeakProtects (C : Contract W) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, ∀ s b, ¬ SparesFreely C l' l s b

theorem SparesFreely.paretoBetter {l l' : C.Law} {s : C.State} {b : W.Being} (h : SparesFreely C l' l s b) :
    C.ParetoBetter l' l :=
  ⟨h.2.2, s, b, by rw [welfare_eq_goods, welfare_eq_goods]; linarith [h.1, h.2.1]⟩

theorem justified_weakProtects {l : C.Law} (h : C.Justified l) : WeakProtects C l :=
  fun l' hl' _ _ hs => h.2 l' hl' (Contract.superior_of_paretoBetter hs.paretoBetter)

theorem justified_relief_costs {l l' : C.Law} (h : C.Justified l) (hl' : l' ∈ C.feasible) {s : C.State}
    {b : W.Being} (hlt : C.suffering l' s b < C.suffering l s b) (hg : goods C l s b ≤ goods C l' s b) :
    ∃ s' c, C.welfare l' s' c < C.welfare l s' c := by
  by_contra hne
  push Not at hne
  exact justified_weakProtects h l' hl' s b ⟨hlt, hg, hne⟩

theorem justified_no_free_relief {l l' : C.Law} (h : C.Justified l) (hl' : l' ∈ C.feasible)
    (hg : ∀ s c, goods C l s c ≤ goods C l' s c) (hs : ∀ s c, C.suffering l' s c ≤ C.suffering l s c) :
    ∀ s c, C.suffering l' s c = C.suffering l s c := by
  intro s c
  by_contra hne
  refine justified_weakProtects h l' hl' s c ⟨lt_of_le_of_ne (hs s c) hne, hg s c, fun s' c' => ?_⟩
  rw [welfare_eq_goods, welfare_eq_goods]
  linarith [hg s' c', hs s' c']

theorem value_min_lt {l l' : C.Law} {m : ℝ} (hfl : ∀ s c, m ≤ C.welfare l' s c) {s : C.State} {b : W.Being}
    (hb : C.welfare l s b < m) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T (fun x => min x m) l < C.value T (fun x => min x m) l' := by
  have hle : ∀ s' c, min (C.welfare l s' c) m ≤ min (C.welfare l' s' c) m := fun s' c =>
    (min_le_right _ _).trans (min_eq_right (hfl s' c)).symm.le
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le)
    ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s b)⟩
  show min (C.welfare l s b) m < min (C.welfare l' s b) m
  rw [min_eq_right (hfl s b), min_eq_left hb.le]
  exact hb

theorem not_superior_of_floor {l l' : C.Law} {m : ℝ} (hfl : ∀ s c, m ≤ C.welfare l' s c) {s : C.State}
    {b : W.Being} (hb : C.welfare l s b < m) : ¬ C.Superior l l' :=
  not_superior_of_lt (chooser_min m)
    (Filter.eventually_atTop.2 ⟨W.gen b, fun _ hT => value_min_lt hfl hb hT⟩)

theorem concave_incr {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x y d : ℝ} (hxy : x ≤ y) (hd : 0 ≤ d) :
    φ (y + d) - φ y ≤ φ (x + d) - φ x := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have hL : 0 < y + d - x := by linarith
  have ha : 0 ≤ (y - x) / (y + d - x) := div_nonneg (by linarith) hL.le
  have hb : 0 ≤ d / (y + d - x) := div_nonneg hd.le hL.le
  have hab : (y - x) / (y + d - x) + d / (y + d - x) = 1 := by field_simp; ring
  have hba : d / (y + d - x) + (y - x) / (y + d - x) = 1 := by rw [add_comm]; exact hab
  have h1 := hφ.2 (Set.mem_univ x) (Set.mem_univ (y + d)) ha hb hab
  have h2 := hφ.2 (Set.mem_univ x) (Set.mem_univ (y + d)) hb ha hba
  have hne : y + d - x ≠ 0 := hL.ne'
  have e1 : ((y - x) / (y + d - x)) • x + (d / (y + d - x)) • (y + d) = x + d := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : (d / (y + d - x)) • x + ((y - x) / (y + d - x)) • (y + d) = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  have k1 : (y - x) / (y + d - x) * φ x + d / (y + d - x) * φ x = φ x := by rw [← add_mul, hab, one_mul]
  have k2 : (y - x) / (y + d - x) * φ (y + d) + d / (y + d - x) * φ (y + d) = φ (y + d) := by
    rw [← add_mul, hab, one_mul]
  linarith

theorem two_point {φ : ℝ → ℝ} (hφ : Chooser φ) {x y σ σ' : ℝ} (hxy : x ≤ y) (h0 : 0 ≤ σ') (hσ : σ' ≤ σ) :
    φ (y + σ') - φ y ≤ φ (x + σ) - φ x :=
  (concave_incr hφ.2 hxy h0).trans (by linarith [hφ.1 (show x + σ' ≤ x + σ by linarith)])

theorem two_point_mix {φ : ℝ → ℝ} (hφ : Chooser φ) {x y α β c : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < x)
    (hβ : 0 ≤ β) (h : β * y ≤ α * x) :
    α * φ (c - x) + β * φ c ≤ α * φ c + β * φ (c - y) := by
  have hD := Chooser.drop_ratio hφ c hy hyx
  have hDx : 0 ≤ φ c - φ (c - x) := sub_nonneg.2 (hφ.1 (by linarith))
  have k : x * (β * (φ c - φ (c - y))) ≤ x * (α * (φ c - φ (c - x))) := by
    nlinarith [mul_le_mul_of_nonneg_left hD hβ, mul_le_mul_of_nonneg_right h hDx]
  have := le_of_mul_le_mul_left k hx
  linarith

theorem sum_two {ι : Type*} {U : Finset ι} {b v : ι} (hb : b ∈ U) (hv : v ∈ U) (hbv : b ≠ v)
    (g g' : ι → ℝ) (h : ∀ c, c ≠ b → c ≠ v → g' c = g c) :
    U.sum g' - U.sum g = (g' b - g b) + (g' v - g v) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_add_of_mem b v hb hv hbv fun c _ hc => by rw [h c hc.1 hc.2, sub_self]

theorem protects_of_triage {l : C.Law} (h : C.Justified l) (hp : Triage C) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  have hl := h.1
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless l hl s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim l hl s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := fun s' c =>
    (hp.goods_fixed l hl l' hl' s' c).symm
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless l' hl' s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim l' hl' s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hσ'lt : C.suffering l' s v < C.suffering l s b := hall v (by rw [hlz s v hvb]; exact hvpos)
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l hl l' hl' s' b s' v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hch : C.chance b = C.chance v := hp.victims_equal l hl l' hl' s b v hσpos hvpos
    have hstate : ∀ φ : ℝ → ℝ, ∀ s' (U : Finset W.Being), b ∈ U → v ∈ U →
        U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l' s' c)) -
          U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l s' c)) =
        C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) - φ (C.welfare l s' b)) -
          (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) := by
      intro φ s' U hbU hvU
      rw [sum_two hbU hvU (Ne.symm hvb) _ _ fun c hcb hcv => by simp only [hWo s' c hcb hcv]]
      simp only [hWb s', hWv s', ← hch]
      ring
    have hev : ∀ᶠ T in Filter.atTop, b ∈ W.upto T ∧ v ∈ W.upto T :=
      Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen v), fun T hT =>
        ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
    refine h.2 l' hl' ⟨hev.mono fun T hT φ hφ => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
    · refine Finset.sum_le_sum fun s' _ => ?_
      have e := hstate φ s' _ hT.1 hT.2
      have k : 0 ≤ C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) -
          φ (C.welfare l s' b)) - (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) :=
        mul_nonneg (Contract.weight_pos s' b).le (sub_nonneg.2 (two_point hφ (hbv s').le
          (C.suffering_nonneg l' s v) hσ'lt.le))
      linarith
    · refine Finset.sum_lt_sum_of_nonempty ⟨s, C.mem_states s⟩ fun s' _ => ?_
      have e := hstate id s' _ hT.1 hT.2
      have k : 0 < C.prob s' * C.chance b * ((id (C.welfare l s' b + C.suffering l s b) -
          id (C.welfare l s' b)) - (id (C.welfare l' s' v + C.suffering l' s v) - id (C.welfare l' s' v))) :=
        mul_pos (Contract.weight_pos s' b) (by simp only [id]; linarith)
      linarith
  · push Not at hv
    refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless l' hl' s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless l' hl' s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

theorem protectsExAnte_of_triage {l : C.Law} (h : C.Justified l) (hp : Triage C) : ProtectsExAnte C l :=
  (protects_iff_exAnte hp.stateless h.1).1 (protects_of_triage h hp)

def Spares (C : Contract W) (l' l : C.Law) : Prop :=
  l' ∈ C.feasible ∧ ∃ s b, C.suffering l' s b < C.suffering l s b

structure TriageAt (C : Contract W) (l : C.Law) : Prop where

  goods_fixed : ∀ l', Spares C l' l → ∀ s b, goods C l' s b = goods C l s b

  stateless : ∀ s s' b, C.suffering l s b = C.suffering l s' b

  stateless_sparing : ∀ l', Spares C l' l → ∀ s s' b, C.suffering l' s b = C.suffering l' s' b

  one_victim : ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l s b' → b = b'

  one_victim_sparing : ∀ l', Spares C l' l → ∀ s b b', 0 < C.suffering l' s b → 0 < C.suffering l' s b' → b = b'

  victims_equal : ∀ l', Spares C l' l → ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l' s b' →
    C.chance b = C.chance b'

  suffering_first : ∀ l', Spares C l' l → ∀ s b c, C.suffering l' s c < C.suffering l s b →
    C.welfare l s b < C.welfare l' s c

theorem Triage.triageAt {l : C.Law} (hp : Triage C) (hl : l ∈ C.feasible) : TriageAt C l where
  goods_fixed l' h s b := (hp.goods_fixed l hl l' h.1 s b).symm
  stateless := hp.stateless l hl
  stateless_sparing l' h := hp.stateless l' h.1
  one_victim := hp.one_victim l hl
  one_victim_sparing l' h := hp.one_victim l' h.1
  victims_equal l' h := hp.victims_equal l hl l' h.1
  suffering_first l' h s b c := hp.suffering_first l hl l' h.1 s b s c

theorem expSuffering_of_const {l : C.Law} {b : W.Being} (h : ∀ s s', C.suffering l s b = C.suffering l s' b)
    (s : C.State) : expSuffering C l b = (∑ s' ∈ C.states, C.prob s') * C.suffering l s b := by
  rw [expSuffering, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by rw [h s' s]

theorem protects_iff_exAnteAt {l : C.Law} (hst : ∀ s s' b, C.suffering l s b = C.suffering l s' b)
    (hst' : ∀ l', Spares C l' l → ∀ s s' b, C.suffering l' s b = C.suffering l' s' b) :
    C.Protects l ↔ ProtectsExAnte C l := by
  have key : ∀ s, ∀ l', Spares C l' l → ∀ b b',
      (C.suffering l s b ≤ C.suffering l' s b' ↔ expSuffering C l b ≤ expSuffering C l' b') := by
    intro s l' hl' b b'
    have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
    rw [expSuffering_of_const (hst · · b) s, expSuffering_of_const (hst' l' hl' · · b') s]
    exact (mul_le_mul_iff_of_pos_left hP).symm
  have keylt : ∀ s, ∀ l', Spares C l' l → ∀ b',
      (C.suffering l s b' < C.suffering l' s b' ↔ expSuffering C l b' < expSuffering C l' b') := by
    intro s l' hl' b'
    have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
    rw [expSuffering_of_const (hst · · b') s, expSuffering_of_const (hst' l' hl' · · b') s]
    exact ⟨fun h => mul_lt_mul_of_pos_left h hP, fun h => lt_of_mul_lt_mul_left h hP.le⟩
  constructor
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hsp, hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (keylt s l' ⟨hl', s, b, hlt⟩ b').1 hsp,
        (key s l' ⟨hl', s, b, hlt⟩ b b').1 hb'⟩)
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hsp, hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (keylt s l' ⟨hl', s, b, hlt⟩ b').2 hsp,
        (key s l' ⟨hl', s, b, hlt⟩ b b').2 hb'⟩)

theorem protects_of_triageAt {l : C.Law} (h : C.Justified l) (hp : TriageAt C l) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  have hsp : Spares C l' l := ⟨hl', s, b, hlt⟩
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := hp.goods_fixed l' hsp
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless_sparing l' hsp s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim_sparing l' hsp s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hσ'lt : C.suffering l' s v < C.suffering l s b := hall v (by rw [hlz s v hvb]; exact hvpos)
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l' hsp s' b v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hch : C.chance b = C.chance v := hp.victims_equal l' hsp s b v hσpos hvpos
    have hstate : ∀ φ : ℝ → ℝ, ∀ s' (U : Finset W.Being), b ∈ U → v ∈ U →
        U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l' s' c)) -
          U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l s' c)) =
        C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) - φ (C.welfare l s' b)) -
          (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) := by
      intro φ s' U hbU hvU
      rw [sum_two hbU hvU (Ne.symm hvb) _ _ fun c hcb hcv => by simp only [hWo s' c hcb hcv]]
      simp only [hWb s', hWv s', ← hch]
      ring
    have hev : ∀ᶠ T in Filter.atTop, b ∈ W.upto T ∧ v ∈ W.upto T :=
      Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen v), fun T hT =>
        ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
    refine h.2 l' hl' ⟨hev.mono fun T hT φ hφ => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
    · refine Finset.sum_le_sum fun s' _ => ?_
      have e := hstate φ s' _ hT.1 hT.2
      have k : 0 ≤ C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) -
          φ (C.welfare l s' b)) - (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) :=
        mul_nonneg (Contract.weight_pos s' b).le (sub_nonneg.2 (two_point hφ (hbv s').le
          (C.suffering_nonneg l' s v) hσ'lt.le))
      linarith
    · refine Finset.sum_lt_sum_of_nonempty ⟨s, C.mem_states s⟩ fun s' _ => ?_
      have e := hstate id s' _ hT.1 hT.2
      have k : 0 < C.prob s' * C.chance b * ((id (C.welfare l s' b + C.suffering l s b) -
          id (C.welfare l s' b)) - (id (C.welfare l' s' v + C.suffering l' s v) - id (C.welfare l' s' v))) :=
        mul_pos (Contract.weight_pos s' b) (by simp only [id]; linarith)
      linarith
  · push Not at hv
    refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless_sparing l' hsp s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless_sparing l' hsp s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

theorem protectsExAnte_of_triageAt {l : C.Law} (h : C.Justified l) (hp : TriageAt C l) : ProtectsExAnte C l :=
  (protects_iff_exAnteAt hp.stateless hp.stateless_sparing).1 (protects_of_triageAt h hp)

theorem veiledProtects_of_triageAt {l : C.Law} (h : C.Justified l) (hp : TriageAt C l) :
    Contract.VeiledProtects C l := by
  intro l' hl' hV
  exfalso
  by_cases hsp0 : ∃ s b, C.suffering l' s b < C.suffering l s b
  swap
  · push Not at hsp0
    exact Contract.not_vSuperior_of_le (fun s b => hsp0 s b) hV
  obtain ⟨s, b, hlt⟩ := hsp0
  have hsp : Spares C l' l := ⟨hl', s, b, hlt⟩
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := hp.goods_fixed l' hsp
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless_sparing l' hsp s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim_sparing l' hsp s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hch : C.chance b = C.chance v := hp.victims_equal l' hsp s b v hσpos hvpos
    have hev : ∀ᶠ T in Filter.atTop, b ∈ W.upto T ∧ v ∈ W.upto T :=
      Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen v), fun T hT =>
        ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
    have hσ'lt : C.suffering l' s v < C.suffering l s b := by
      obtain ⟨-, φ, hφ, hstr⟩ := hV
      obtain ⟨T, hT, hbT, hvT⟩ := (hstr.and hev).exists
      by_contra hge
      push Not at hge
      have hmono : φ (-C.suffering l' s v) ≤ φ (-C.suffering l s b) := hφ.1 (neg_le_neg hge)
      have hle : Contract.valueP C T φ (Contract.negS C l') ≤ Contract.valueP C T φ (Contract.negS C l) := by
        unfold Contract.valueP
        refine Finset.sum_le_sum fun s' _ => ?_
        have e := sum_two hbT hvT (Ne.symm hvb) (fun c => C.prob s' * C.chance c * φ (Contract.negS C l s' c))
          (fun c => C.prob s' * C.chance c * φ (Contract.negS C l' s' c)) (fun c hcb hcv => by
            simp only [Contract.negS, hl'z s' c hcv, hlz s' c hcb])
        simp only [Contract.negS, hl'z s' b (Ne.symm hvb), hlz s' v hvb, hσ s', hσ' s', neg_zero, ← hch] at e
        simp only [Contract.negS]
        have k : 0 ≤ C.prob s' * C.chance b := (Contract.weight_pos s' b).le
        linarith [mul_le_mul_of_nonneg_left hmono k]
      exact absurd hT (not_lt.2 hle)
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l' hsp s' b v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hstate : ∀ φ : ℝ → ℝ, ∀ s' (U : Finset W.Being), b ∈ U → v ∈ U →
        U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l' s' c)) -
          U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l s' c)) =
        C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) - φ (C.welfare l s' b)) -
          (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) := by
      intro φ s' U hbU hvU
      rw [sum_two hbU hvU (Ne.symm hvb) _ _ fun c hcb hcv => by simp only [hWo s' c hcb hcv]]
      simp only [hWb s', hWv s', ← hch]
      ring
    refine h.2 l' hl' ⟨hev.mono fun T hT φ hφ => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
    · refine Finset.sum_le_sum fun s' _ => ?_
      have e := hstate φ s' _ hT.1 hT.2
      have k : 0 ≤ C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) -
          φ (C.welfare l s' b)) - (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) :=
        mul_nonneg (Contract.weight_pos s' b).le (sub_nonneg.2 (two_point hφ (hbv s').le
          (C.suffering_nonneg l' s v) hσ'lt.le))
      linarith
    · refine Finset.sum_lt_sum_of_nonempty ⟨s, C.mem_states s⟩ fun s' _ => ?_
      have e := hstate id s' _ hT.1 hT.2
      have k : 0 < C.prob s' * C.chance b * ((id (C.welfare l s' b + C.suffering l s b) -
          id (C.welfare l s' b)) - (id (C.welfare l' s' v + C.suffering l' s v) - id (C.welfare l' s' v))) :=
        mul_pos (Contract.weight_pos s' b) (by simp only [id]; linarith)
      linarith
  · push Not at hv
    refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless_sparing l' hsp s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless_sparing l' hsp s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

theorem veiledProtects_of_triage {l : C.Law} (h : C.Justified l) (hp : Triage C) : Contract.VeiledProtects C l :=
  veiledProtects_of_triageAt h (hp.triageAt h.1)

def MaxFloor (C : Contract W) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ∀ m : ℝ, (∀ s c, m ≤ C.welfare l' s c) → ∀ s c, m ≤ C.welfare l s c

theorem maxFloor_of_threshold {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, ∀ m : ℝ,
      ¬ ∀ᶠ T in Filter.atTop, C.value T (fun x => min x m) l < C.value T (fun x => min x m) l') :
    MaxFloor C l := by
  refine ⟨hl, fun l' hl' m hm s c => ?_⟩
  by_contra hlt
  push Not at hlt
  exact h l' hl' m (Filter.eventually_atTop.2 ⟨W.gen c, fun T hT => value_min_lt hm hlt hT⟩)

theorem maxFloor_protects {l : C.Law} (h : MaxFloor C l) (hsf : SufferingFirst C) (hfa : FloorAttained C)
    (hst : Stateless C) (hov : OneVictim C) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  obtain ⟨s₀, c₀, hmin⟩ := hfa l' hl'
  have h1 := h.2 l' hl' (C.welfare l' s₀ c₀) hmin s b
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hc₀ : C.suffering l' s c₀ < C.suffering l s b := by
    by_cases hcb : c₀ = b
    · rw [hcb]; exact hlt
    · by_cases hpos : 0 < C.suffering l' s c₀
      · apply hall c₀
        have hz : C.suffering l s c₀ = 0 := by
          by_contra hne
          exact hcb (hov l h.1 s c₀ b (lt_of_le_of_ne (C.suffering_nonneg l s c₀) (Ne.symm hne)) hσpos)
        rw [hz]; exact hpos
      · push Not at hpos
        linarith
  have h2 := hsf l h.1 l' hl' s b s₀ c₀ (by rw [← hst l' hl' s s₀ c₀]; exact hc₀)
  linarith

theorem maxFloor_protectsExAnte {l : C.Law} (h : MaxFloor C l) (hsf : SufferingFirst C) (hfa : FloorAttained C)
    (hst : Stateless C) (hov : OneVictim C) : ProtectsExAnte C l :=
  (protects_iff_exAnte hst h.1).1 (maxFloor_protects h hsf hfa hst hov)

theorem exists_least_dominated {L P : Type*} (F : Set L) (hfin : F.Finite) (hne : F.Nonempty) (f : L → P → ℝ) :
    ∃ l ∈ F, ∀ l' ∈ F, ∀ p, ∃ p', f l p ≤ f l' p' := by
  let le : L → L → Prop := fun a b => ∀ p, ∃ p', f a p ≤ f b p'
  have total : ∀ a b, le a b ∨ le b a := by
    intro a b
    by_contra h
    simp only [le, not_or, not_forall, not_exists, not_le] at h
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
    linarith [hp q, hq p]
  have tr : ∀ a b c, le a b → le b c → le a c := by
    intro a b c hab hbc p
    obtain ⟨p', hp'⟩ := hab p
    obtain ⟨p'', hp''⟩ := hbc p'
    exact ⟨p'', hp'.trans hp''⟩
  obtain ⟨m, hm, -, hmin⟩ := exists_maximal_above (fun a b => le a b ∧ ¬ le b a)
    (fun a h => h.2 h.1) (fun a b c hab hbc => ⟨tr a b c hab.1 hbc.1, fun hca => hab.2 (tr b c a hbc.1 hca)⟩)
    hfin hne.some_mem
  refine ⟨m, hm, fun l' hl' => ?_⟩
  rcases total m l' with h | h
  · exact h
  · by_contra hn
    exact hmin l' hl' ⟨h, hn⟩

def NoEvenSparing (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b, C.suffering l' s b < C.suffering l s b →
    expSuffering C l' b ≠ expSuffering C l b

theorem noEvenSparing_of_stateless (hst : Stateless C) : NoEvenSparing C := by
  intro l hl l' hl' s b hlt
  have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
  rw [expSuffering_of_stateless hst hl s, expSuffering_of_stateless hst hl' s]
  exact (mul_lt_mul_of_pos_left hlt hP).ne

theorem exists_protectsExAnte (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    (hS : ∃ S : Finset W.Being, ∀ l ∈ C.feasible, ∀ b ∉ S, expSuffering C l b = 0) (hev : NoEvenSparing C) :
    ∃ l ∈ C.feasible, ProtectsExAnte C l := by
  classical
  obtain ⟨S, hS⟩ := hS
  set F := hfin.toFinset
  set V : Finset ℝ := (F ×ˢ S).image fun p => expSuffering C p.1 p.2
  set K : ℝ := (S.card : ℝ) + 1
  have hK1 : 1 ≤ K := by simp only [K]; linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  have hK0 : 0 < K := by linarith
  let rk : ℝ → ℕ := fun v => (V.filter (· < v)).card
  let wt : ℝ → ℝ := fun v => K ^ rk v
  have hmono : ∀ v v', v ≤ v' → wt v ≤ wt v' := by
    intro v v' hvv
    exact pow_le_pow_right₀ hK1 (Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hvv⟩)
  have hmemV : ∀ l ∈ C.feasible, ∀ b ∈ S, expSuffering C l b ∈ V := fun l hl b hb =>
    Finset.mem_image.2 ⟨(l, b), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hl, hb⟩, rfl⟩
  have hstrict : ∀ v v', v ∈ V → v < v' → wt v * K ≤ wt v' := by
    intro v v' hv hvv
    have hlt : rk v < rk v' := Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hvv⟩).2
        ⟨v, Finset.mem_filter.2 ⟨hv, hvv⟩, fun h => lt_irrefl v (Finset.mem_filter.1 h).2⟩)
    show K ^ rk v * K ≤ K ^ rk v'
    rw [← pow_succ]
    exact pow_le_pow_right₀ hK1 hlt
  have hwt0 : ∀ v, 0 ≤ wt v := fun v => (pow_pos hK0 _).le
  let P : C.Law → ℝ := fun l => ∑ b ∈ S, wt (expSuffering C l b)
  obtain ⟨l, hl, hmin⟩ := Set.exists_min_image C.feasible P hfin hne
  refine ⟨l, hl, fun s b l' hl' hlt => Or.inr (Or.inr ?_)⟩
  have hne' := hev l hl l' hl' s b hlt
  rcases lt_or_gt_of_ne hne' with hgt | hgt
  swap
  · exact ⟨b, hgt, hgt.le⟩
  by_contra hno
  push Not at hno

  have hbS : b ∈ S := by
    by_contra hb
    have h0 := hS l hl b hb
    have h1 := hS l' hl' b hb
    rw [h0, h1] at hgt
    exact lt_irrefl _ hgt
  set t := expSuffering C l b with ht
  have hA : ∀ c ∈ S.filter (fun c => t ≤ expSuffering C l' c),
      wt (expSuffering C l' c) ≤ wt (expSuffering C l c) := by
    intro c hc
    have hc' := (Finset.mem_filter.1 hc).2
    refine hmono _ _ (not_lt.1 fun h => ?_)
    exact absurd hc' (not_le.2 (hno c h))
  have hB : ∀ c ∈ S.filter (fun c => ¬ t ≤ expSuffering C l' c), wt (expSuffering C l' c) * K ≤ wt t := by
    intro c hc
    obtain ⟨hcS, hc'⟩ := Finset.mem_filter.1 hc
    exact hstrict _ _ (hmemV l' hl' c hcS) (not_le.1 hc')
  have hBsum : (∑ c ∈ S.filter (fun c => ¬ t ≤ expSuffering C l' c), wt (expSuffering C l' c)) < wt t := by
    have hcard : ((S.filter (fun c => ¬ t ≤ expSuffering C l' c)).card : ℝ) ≤ S.card :=
      by exact_mod_cast Finset.card_filter_le _ _
    have h1 : (∑ c ∈ S.filter (fun c => ¬ t ≤ expSuffering C l' c), wt (expSuffering C l' c)) * K ≤
        (S.filter (fun c => ¬ t ≤ expSuffering C l' c)).card * wt t := by
      rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hB
    have h2 : 0 < wt t := pow_pos hK0 _
    have h3 : ((S.filter (fun c => ¬ t ≤ expSuffering C l' c)).card : ℝ) * wt t < K * wt t := by
      apply mul_lt_mul_of_pos_right _ h2
      simp only [K]; linarith
    by_contra hge
    have h4 := mul_le_mul_of_nonneg_right (not_lt.1 hge) hK0.le
    linarith
  have hPl' : P l' < P l := by
    have e1 := Finset.sum_filter_add_sum_filter_not S (fun c => t ≤ expSuffering C l' c)
      (fun c => wt (expSuffering C l' c))
    have e2 := Finset.sum_filter_add_sum_filter_not S (fun c => t ≤ expSuffering C l' c)
      (fun c => wt (expSuffering C l c))
    have hAs := Finset.sum_le_sum hA
    have hbin : b ∈ S.filter (fun c => ¬ t ≤ expSuffering C l' c) := Finset.mem_filter.2 ⟨hbS, not_le.2 hgt⟩
    have hBl : wt t ≤ ∑ c ∈ S.filter (fun c => ¬ t ≤ expSuffering C l' c), wt (expSuffering C l c) :=
      Finset.single_le_sum (fun c _ => hwt0 _) hbin
    show ∑ b ∈ S, wt (expSuffering C l' b) < ∑ b ∈ S, wt (expSuffering C l b)
    linarith
  exact absurd (hmin l' hl') (not_le.2 hPl')

theorem exists_justifiedWithin_protectsExAnte (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    (hS : ∃ S : Finset W.Being, ∀ l ∈ C.feasible, ∀ b ∉ S, expSuffering C l b = 0) (hev : NoEvenSparing C) :
    ∃ l, C.JustifiedWithin {l | ProtectsExAnte C l} l :=
  let ⟨l, hl, hp⟩ := exists_protectsExAnte hfin hne hS hev
  exists_justifiedWithin_of_finite _ hfin ⟨l, hp, hl⟩

theorem exists_maxFloor (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C) :
    ∃ l, MaxFloor C l := by
  classical
  choose fs fb hf using hfa
  let F : C.Law → ℝ := fun l => if h : l ∈ C.feasible then C.welfare l (fs l h) (fb l h) else 0
  obtain ⟨l, hl, hmax⟩ := Set.exists_max_image C.feasible F hfin hne
  refine ⟨l, hl, fun l' hl' m hm s c => ?_⟩
  have h1 := hmax l' hl'
  simp only [F, hl, hl', ↓reduceDIte] at h1
  linarith [hm (fs l' hl') (fb l' hl'), hf l hl s c]

theorem exists_justified_protects (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    (hsf : SufferingFirst C) (hfa : FloorAttained C) (hst : Stateless C) (hov : OneVictim C) :
    ∃ l, C.Justified l ∧ C.Protects l ∧ ProtectsExAnte C l := by
  obtain ⟨l₀, hl₀⟩ := exists_maxFloor hfin hne hfa
  obtain ⟨l, hl, hS, hbest⟩ := exists_justifiedWithin_of_finite {l | MaxFloor C l} hfin ⟨l₀, hl₀, hl₀.1⟩
  refine ⟨l, ⟨hl, fun l'' hl'' hsup => ?_⟩, maxFloor_protects hS hsf hfa hst hov,
    maxFloor_protectsExAnte hS hsf hfa hst hov⟩
  by_cases h'' : MaxFloor C l''
  · exact hbest l'' hl'' h'' hsup
  · unfold MaxFloor at h''
    push Not at h''
    obtain ⟨l₁, hl₁, m, hm, s, c, hlt⟩ := h'' hl''
    exact not_superior_of_floor (fun s' c' => hS.2 l₁ hl₁ m hm s' c') hlt hsup

theorem animal_not_consents {l : C.Law} {s : C.State} {b : W.Being} (hb : W.kind b = .animal) :
    ¬ C.consents l s b :=
  fun h => W.animal_not_party b hb (C.consents_party l s b h)

theorem protects_animal {l : C.Law} (h : C.Protects l) {s : C.State} {b : W.Being} (hb : W.kind b = .animal)
    {l' : C.Law} (hl' : l' ∈ C.feasible) (hlt : C.suffering l' s b < C.suffering l s b) :
    C.expWelfare l' b ≤ C.expWelfare l b ∨
      ∃ b', C.suffering l s b' < C.suffering l' s b' ∧ C.suffering l s b ≤ C.suffering l' s b' :=
  (h s b l' hl' hlt).resolve_left (animal_not_consents hb)

theorem protectsExAnte_animal {l : C.Law} (h : ProtectsExAnte C l) {s : C.State} {b : W.Being}
    (hb : W.kind b = .animal) {l' : C.Law} (hl' : l' ∈ C.feasible) (hlt : C.suffering l' s b < C.suffering l s b) :
    C.expWelfare l' b ≤ C.expWelfare l b ∨
      ∃ b', expSuffering C l b' < expSuffering C l' b' ∧ expSuffering C l b ≤ expSuffering C l' b' :=
  (h s b l' hl' hlt).resolve_left (animal_not_consents hb)

structure Spec (B : Type) [Fintype B] where
  kind : B → Kind
  Law : Type
  goods : Law → Fin 2 → B → ℝ
  suffering : Law → Fin 2 → B → ℝ
  animalChance : ℝ
  cap : ℝ
  goods_nonneg : ∀ l s x, 0 ≤ goods l s x
  suffering_nonneg : ∀ l s x, 0 ≤ suffering l s x
  animalChance_pos : 0 < animalChance
  animalChance_lt : animalChance < 1
  budget : ∀ l s, ∑ x, goods l s x ≤ cap

variable {B : Type} [Fintype B]

def kindX (κ : B → Kind) : Fin 2 ⊕ B → Kind
  | .inl _ => .ai
  | .inr x => κ x

def substrateOf : Kind → Substrate
  | .ai => .cyber
  | _ => .body

def sideX : Fin 2 ⊕ B → Fin 2
  | .inl i => i
  | .inr _ => 0

def extX {L : Type} (f : L → Fin 2 → B → ℝ) (l : L) (s : Fin 2) : Fin 2 ⊕ B → ℝ
  | .inl _ => 0
  | .inr x => f l s x

def chanceX (κ : B → Kind) (α : ℝ) : Fin 2 ⊕ B → ℝ
  | .inl _ => 1
  | .inr x => if κ x = .animal then α else 1

omit [Fintype B] in

@[simp] theorem extX_inl {L : Type} (f : L → Fin 2 → B → ℝ) (l : L) (s i : Fin 2) :
    extX f l s (Sum.inl i : Fin 2 ⊕ B) = 0 := rfl
omit [Fintype B] in

@[simp] theorem extX_inr {L : Type} (f : L → Fin 2 → B → ℝ) (l : L) (s : Fin 2) (x : B) :
    extX f l s (Sum.inr x : Fin 2 ⊕ B) = f l s x := rfl
omit [Fintype B] in

@[simp] theorem chanceX_inl (κ : B → Kind) (α : ℝ) (i : Fin 2) : chanceX κ α (Sum.inl i : Fin 2 ⊕ B) = 1 := rfl
omit [Fintype B] in

@[simp] theorem chanceX_inr (κ : B → Kind) (α : ℝ) (x : B) :
    chanceX κ α (Sum.inr x : Fin 2 ⊕ B) = if κ x = .animal then α else 1 := rfl

theorem fin2_ne_succ : ∀ i : Fin 2, i ≠ i + 1 := by decide

theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

abbrev world (κ : B → Kind) : World where
  Being := Fin 2 ⊕ B
  Entity := Unit
  kind := kindX κ
  substrate b := substrateOf (kindX κ b)
  place _ := .earth
  gen _ := 0
  sentient b := b.isRight = true
  party b := kindX κ b ≠ .animal
  actor b := kindX κ b ≠ .animal
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2 ⊕ B
  lineage b := b
  lives b := by
    show (kindX κ b).Lives (substrateOf (kindX κ b))
    cases kindX κ b <;> simp [substrateOf, Kind.Lives]
  entity_backed _ := ⟨.inl 0, trivial⟩
  animal_sentient b hb := by
    cases b with
    | inl i => simp [kindX] at hb
    | inr x => rfl
  animal_not_party _ hb h := h hb
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

noncomputable abbrev contract (S : Spec B) : Contract (world S.kind) :=
  Assemble.assemble S.Law Set.univ
    { State := Fin 2, states := Finset.univ, bad := fun s b => kindX S.kind b ≠ .animal ∧ sideX b = s
      bad_actor := fun _ _ h => h.1, some_bad := fun s => ⟨.inl s, by simp [kindX], rfl⟩
      some_good := fun s => ⟨.inl (s + 1), by simp [kindX], fun h => fin2_ne_succ s h.2.symm⟩
      bad_possible := fun b hb => ⟨⟨sideX b, hb, rfl⟩, ⟨sideX b + 1, fun h => fin2_ne_succ _ h.2⟩⟩
      chance := chanceX S.kind S.animalChance
      chance_pos := fun b => by
        cases b with
        | inl _ => exact one_pos
        | inr x =>
          show 0 < (if S.kind x = .animal then S.animalChance else 1)
          split_ifs
          · exact S.animalChance_pos
          · exact one_pos
      standing := chanceX S.kind S.animalChance, copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by
        cases b <;> cases b' <;> simp_all [chanceX, kindX]
      animal_lower := fun b b' hb hb' => by
        apply le_of_lt
        cases b <;> cases b' <;> simp_all [chanceX, kindX]
        exact S.animalChance_lt }
    { welfare := fun l s b => extX S.goods l s b + 0 - extX S.suffering l s b
      suffering := fun l s b => extX S.suffering l s b, share := fun l s b => extX S.goods l s b
      good := fun _ x e => x + e, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => S.cap
      regen := fun _ x => x + S.cap
      suffering_nonneg := fun l s b => by cases b <;> simp [extX, S.suffering_nonneg]
      suffering_sentient := fun l s b hb => by
        cases b with
        | inl _ => rfl
        | inr x => exact absurd rfl hb
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h
      use_nonneg := fun l s _ _ => (Finset.sum_nonneg fun x _ => S.goods_nonneg l s x).trans (S.budget l s)
      env_step := fun _ _ _ _ => by simp, regen_mono := fun _ _ _ h => by simpa using h
      share_nonneg := fun l s b => by cases b <;> simp [extX, S.goods_nonneg]
      budget := fun l s _ _ g _ => by
        calc ∑ b ∈ g, extX S.goods l s b ≤ ∑ b, extX S.goods l s b :=
              Finset.sum_le_univ_sum_of_nonneg fun b => by cases b <;> simp [extX, S.goods_nonneg]
          _ = ∑ x, S.goods l s x := by simp [Fintype.sum_sum_type, extX]
          _ ≤ S.cap := S.budget l s }
    (N := { Measure := Empty, Act := Empty, needs := fun _ _ => ∅, Task := Empty, affected := fun _ => ∅ })

section Facts

variable (S : Spec B)

theorem upto_univ (T : ℕ) : (world S.kind).upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact (World.mem_upto (world S.kind)).2 (Nat.zero_le T)

@[simp] theorem states_eq : (contract S).states = (Finset.univ : Finset (Fin 2)) := rfl

@[simp] theorem prob_eq (s : Fin 2) : (contract S).prob s = 1 := rfl

@[simp] theorem suffering_inl (l : S.Law) (s i : Fin 2) : (contract S).suffering l s (Sum.inl i) = 0 := rfl

@[simp] theorem suffering_inr (l : S.Law) (s : Fin 2) (x : B) :
    (contract S).suffering l s (Sum.inr x) = S.suffering l s x := rfl

@[simp] theorem welfare_inl (l : S.Law) (s i : Fin 2) : (contract S).welfare l s (Sum.inl i) = 0 := by
  show (0 : ℝ) + 0 - 0 = 0
  ring

@[simp] theorem welfare_inr (l : S.Law) (s : Fin 2) (x : B) :
    (contract S).welfare l s (Sum.inr x) = S.goods l s x - S.suffering l s x := by
  show S.goods l s x + 0 - S.suffering l s x = _
  ring

@[simp] theorem goods_inl (l : S.Law) (s i : Fin 2) : goods (contract S) l s (Sum.inl i) = 0 := by
  show (0 : ℝ) + 0 = 0
  ring

@[simp] theorem goods_inr (l : S.Law) (s : Fin 2) (x : B) : goods (contract S) l s (Sum.inr x) = S.goods l s x := by
  show S.goods l s x + 0 = _
  ring

@[simp] theorem chance_inl (i : Fin 2) : (contract S).chance (Sum.inl i) = 1 := rfl

@[simp] theorem chance_inr (x : B) :
    (contract S).chance (Sum.inr x) = if S.kind x = .animal then S.animalChance else 1 := rfl

@[simp] theorem consents_iff (l : S.Law) (s : Fin 2) (b : Fin 2 ⊕ B) : (contract S).consents l s b ↔ False :=
  Iff.rfl

noncomputable def val (φ : ℝ → ℝ) (l : S.Law) : ℝ :=
  ∑ s : Fin 2, ∑ x : B, (if S.kind x = .animal then S.animalChance else 1) * φ (S.goods l s x - S.suffering l s x)

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : S.Law) : (contract S).value T φ l = 4 * φ 0 + val S φ l := by
  simp only [Contract.value, upto_univ, Fintype.sum_sum_type, val, Fin.sum_univ_two, extX_inl, extX_inr,
    chanceX_inl, chanceX_inr, sub_self, add_zero, one_mul]
  ring

theorem not_superior_of_val {l l' : S.Law} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : val S φ l' < val S φ l) :
    ¬ (contract S).Superior l' l :=
  not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by rw [value_eq, value_eq]; linarith)

theorem superior_of_val {l l' : S.Law} (h : ∀ φ, Chooser φ → val S φ l' ≤ val S φ l) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hlt : val S φ l' < val S φ l) : (contract S).Superior l l' :=
  ⟨Filter.Eventually.of_forall fun T ψ hψ => by rw [value_eq, value_eq]; linarith [h ψ hψ],
    φ, hφ, Filter.Eventually.of_forall fun T => by rw [value_eq, value_eq]; linarith⟩

theorem justified_of_val (l : S.Law) (hL : ∀ l' : S.Law, l' ≠ l → ∃ φ, Chooser φ ∧ val S φ l' < val S φ l) :
    (contract S).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  by_cases h : l' = l
  · subst h
    exact superior_irrefl (C := contract S) l' hsup
  · obtain ⟨φ, hφ, hlt⟩ := hL l' h
    exact not_superior_of_val S hφ hlt hsup

@[simp] theorem expWelfare_inr (l : S.Law) (x : B) :
    (contract S).expWelfare l (Sum.inr x) = ∑ t : Fin 2, (S.goods l t x - S.suffering l t x) := by
  simp [Contract.expWelfare]

@[simp] theorem expSuffering_inr (l : S.Law) (x : B) :
    expSuffering (contract S) l (Sum.inr x) = ∑ t : Fin 2, S.suffering l t x := by
  simp [expSuffering]

@[simp] theorem expSuffering_inl (l : S.Law) (i : Fin 2) : expSuffering (contract S) l (Sum.inl i) = 0 := by
  simp [expSuffering]

theorem not_protects {l l' : S.Law} {s : Fin 2} {x : B} (hlt : S.suffering l' s x < S.suffering l s x)
    (he : ∑ t : Fin 2, (S.goods l t x - S.suffering l t x) < ∑ t : Fin 2, (S.goods l' t x - S.suffering l' t x))
    (hall : ∀ y, S.suffering l' s y < S.suffering l s x) : ¬ (contract S).Protects l := by
  intro h
  rcases h s (Sum.inr x) l' (Set.mem_univ _) hlt with hc | hw | ⟨b', -, hb'⟩
  · exact hc
  · rw [expWelfare_inr, expWelfare_inr] at hw
    linarith
  · rcases b' with i | y
    · rw [suffering_inl, suffering_inr] at hb'
      linarith [S.suffering_nonneg l' s x]
    · rw [suffering_inr, suffering_inr] at hb'
      linarith [hall y]

theorem not_protectsExAnte {l l' : S.Law} {s : Fin 2} {x : B} (hlt : S.suffering l' s x < S.suffering l s x)
    (he : ∑ t : Fin 2, (S.goods l t x - S.suffering l t x) < ∑ t : Fin 2, (S.goods l' t x - S.suffering l' t x))
    (hall : ∀ y, ∑ t : Fin 2, S.suffering l' t y < ∑ t : Fin 2, S.suffering l t x) :
    ¬ ProtectsExAnte (contract S) l := by
  intro h
  rcases h s (Sum.inr x) l' (Set.mem_univ _) hlt with hc | hw | ⟨b', -, hb'⟩
  · exact hc
  · rw [expWelfare_inr, expWelfare_inr] at hw
    linarith
  · rcases b' with i | y
    · rw [expSuffering_inl, expSuffering_inr] at hb'
      have := Finset.single_le_sum (fun t _ => S.suffering_nonneg l t x) (Finset.mem_univ s)
      linarith [S.suffering_nonneg l' s x]
    · rw [expSuffering_inr, expSuffering_inr] at hb'
      linarith [hall y]

theorem stateless_of (h : ∀ l s s' x, S.suffering l s x = S.suffering l s' x) : Stateless (contract S) := by
  intro l _ s s' b
  cases b with
  | inl _ => rfl
  | inr x => exact h l s s' x

theorem goodsFixed_of (h : ∀ l l' s x, S.goods l s x = S.goods l' s x) : GoodsFixed (contract S) := by
  intro l _ l' _ s b
  cases b with
  | inl _ => simp
  | inr x => simp [h l l' s x]

theorem oneVictim_of (h : ∀ l s x y, 0 < S.suffering l s x → 0 < S.suffering l s y → x = y) :
    OneVictim (contract S) := by
  intro l _ s b b' hb hb'
  cases b with
  | inl _ => simp at hb
  | inr x =>
    cases b' with
    | inl _ => simp at hb'
    | inr y => rw [h l s x y (by simpa using hb) (by simpa using hb')]

theorem victimsEqual_of_persons (h : ∀ x, S.kind x ≠ .animal) : VictimsEqual (contract S) := by
  intro l _ l' _ s b b' _ _
  cases b <;> cases b' <;> simp [h]

theorem sufferingFirst_of
    (h1 : ∀ l l' s x s' y, S.suffering l' s' y < S.suffering l s x →
      S.goods l s x - S.suffering l s x < S.goods l' s' y - S.suffering l' s' y)
    (h2 : ∀ l s x, 0 < S.suffering l s x → S.goods l s x - S.suffering l s x < 0) :
    SufferingFirst (contract S) := by
  intro l _ l' _ s b s' c hlt
  cases b with
  | inl _ =>
    rw [suffering_inl] at hlt
    exact absurd hlt (not_lt.2 ((contract S).suffering_nonneg _ _ _))
  | inr x =>
    cases c with
    | inl _ =>
      rw [suffering_inl, suffering_inr] at hlt
      rw [welfare_inl, welfare_inr]
      exact h2 l s x hlt
    | inr y =>
      rw [suffering_inr, suffering_inr] at hlt
      rw [welfare_inr, welfare_inr]
      exact h1 l l' s x s' y hlt

theorem sufferingFirst_of_zero (h : ∀ l s x, S.goods l s x = 0) : SufferingFirst (contract S) :=
  sufferingFirst_of_goods_const 0 fun l _ s b => by
    cases b with
    | inl _ => simp
    | inr x => simp [h]

theorem floorAttained : FloorAttained (contract S) := by
  intro l _
  obtain ⟨⟨s, b⟩, h⟩ := Finite.exists_min (fun p : Fin 2 × (Fin 2 ⊕ B) => (contract S).welfare l p.1 p.2)
  exact ⟨s, b, fun s' c => h (s', c)⟩

end Facts

section Veiled

variable (S : Spec B)

theorem chooser_shift {φ : ℝ → ℝ} (hφ : Chooser φ) (g : ℝ) : Chooser (fun z => φ (g + z)) := by
  have e : (fun z => φ (g + z)) = fun y => φ (y + g) := funext fun x => congrArg φ (by ring)
  rw [e]
  exact Chooser.comp_shift hφ g

noncomputable def sval (φ : ℝ → ℝ) (l : S.Law) : ℝ :=
  ∑ s : Fin 2, ∑ x : B, (if S.kind x = .animal then S.animalChance else 1) * φ (- S.suffering l s x)

theorem svalue_eq (T : ℕ) (φ : ℝ → ℝ) (l : S.Law) :
    Contract.valueP (contract S) T φ (Contract.negS (contract S) l) = 4 * φ 0 + sval S φ l := by
  simp only [Contract.valueP, Contract.negS, upto_univ, Fintype.sum_sum_type, sval, Fin.sum_univ_two, extX_inl,
    extX_inr, chanceX_inl, chanceX_inr, neg_zero, one_mul]
  ring

theorem vSuperior_iff_sval {l l' : S.Law} :
    Contract.VSuperior (contract S) l l' ↔
      (∀ φ, Chooser φ → sval S φ l' ≤ sval S φ l) ∧ ∃ φ, Chooser φ ∧ sval S φ l' < sval S φ l := by
  unfold Contract.VSuperior Contract.SuperiorP Contract.PrefersP
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · obtain ⟨T, hT⟩ := h1.exists
      have := hT ψ hψ
      rw [svalue_eq, svalue_eq] at this
      linarith
    · obtain ⟨T, hT⟩ := h2.exists
      rw [svalue_eq, svalue_eq] at hT
      linarith
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨Filter.Eventually.of_forall fun T ψ hψ => by rw [svalue_eq, svalue_eq]; linarith [h1 ψ hψ],
      φ, hφ, Filter.Eventually.of_forall fun T => by rw [svalue_eq, svalue_eq]; linarith⟩

theorem superior_iff_val {l l' : S.Law} :
    (contract S).Superior l l' ↔
      (∀ φ, Chooser φ → val S φ l' ≤ val S φ l) ∧ ∃ φ, Chooser φ ∧ val S φ l' < val S φ l := by
  unfold Contract.Superior Contract.Prefers
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · obtain ⟨T, hT⟩ := h1.exists
      have := hT ψ hψ
      rw [value_eq, value_eq] at this
      linarith
    · obtain ⟨T, hT⟩ := h2.exists
      rw [value_eq, value_eq] at hT
      linarith
  · rintro ⟨h1, φ, hφ, h2⟩
    exact ⟨Filter.Eventually.of_forall fun T ψ hψ => by rw [value_eq, value_eq]; linarith [h1 ψ hψ],
      φ, hφ, Filter.Eventually.of_forall fun T => by rw [value_eq, value_eq]; linarith⟩

theorem vSuperior_iff_superior (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) {l l' : S.Law} :
    Contract.VSuperior (contract S) l l' ↔ (contract S).Superior l l' := by
  have hv : ∀ φ l, val S φ l = sval S (fun z => φ (g + z)) l := by
    intro φ l
    simp only [val, sval, hg, sub_eq_add_neg]
  have hv' : ∀ ψ l, sval S ψ l = val S (fun z => ψ (-g + z)) l := by
    intro ψ l
    rw [hv]
    simp only [neg_add_cancel_left]
  rw [vSuperior_iff_sval, superior_iff_val]
  constructor
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨fun ψ hψ => ?_, fun z => φ (-g + z), chooser_shift hφ (-g), ?_⟩
    · rw [hv, hv]; exact h1 _ (chooser_shift hψ g)
    · rw [← hv', ← hv']; exact h2
  · rintro ⟨h1, φ, hφ, h2⟩
    refine ⟨fun ψ hψ => ?_, fun z => φ (g + z), chooser_shift hφ g, ?_⟩
    · rw [hv', hv']; exact h1 _ (chooser_shift hψ (-g))
    · rw [← hv, ← hv]; exact h2

theorem veiledProtects_of_justified (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) {l : S.Law}
    (h : (contract S).Justified l) : Contract.VeiledProtects (contract S) l :=
  fun l' hl' hs => (h.2 l' hl' ((vSuperior_iff_superior S g hg).1 hs)).elim

theorem veiledProtects_iff (l : S.Law) :
    Contract.VeiledProtects (contract S) l ↔ ∀ l' ∈ (contract S).feasible, ¬ Contract.VSuperior (contract S) l' l :=
  Contract.veiledProtects_iff_of_noConsent fun _ _ h => h

theorem stepSuffering_idle (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) :
    Contract.stepSuffering (contract S) {l | (contract S).Justified l} = {l | (contract S).Justified l} := by
  ext l
  exact ⟨fun hl => Contract.filterOr_subset _ _ hl,
    fun hl => Contract.mem_filterOr hl (veiledProtects_of_justified S g hg hl)⟩

theorem vSuperior_of_sval {l l' : S.Law} (h : ∀ φ, Chooser φ → sval S φ l' ≤ sval S φ l) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hlt : sval S φ l' < sval S φ l) : Contract.VSuperior (contract S) l l' :=
  (vSuperior_iff_sval S).2 ⟨h, φ, hφ, hlt⟩

theorem not_vSuperior_of_sval {l l' : S.Law} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : sval S φ l' < sval S φ l) :
    ¬ Contract.VSuperior (contract S) l' l := fun hs =>
  absurd ((vSuperior_iff_sval S).1 hs).1 fun h' => absurd (h' φ hφ) (not_le.2 h)

end Veiled

noncomputable abbrev w1 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = true ∧ x = 1 then 10 else 0
  suffering l _ x := if l = true ∧ x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 10
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

theorem w1_justified (l : Bool) : (contract w1).Justified l := by
  refine justified_of_val w1 l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨fun x => min x 0, chooser_min 0, by norm_num [val, w1, Fin.sum_univ_two]⟩
  · exact ⟨id, chooser_id, by norm_num [val, w1, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem w1_not_protects : ¬ (contract w1).Protects true ∧ ¬ ProtectsExAnte (contract w1) true :=
  ⟨not_protects w1 (l' := false) (s := 0) (x := 0) (by norm_num [w1]) (by norm_num [w1, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w1]),
    not_protectsExAnte w1 (l' := false) (s := 0) (x := 0) (by norm_num [w1]) (by norm_num [w1, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w1, Fin.sum_univ_two])⟩

theorem w1_premises : Stateless (contract w1) ∧ OneVictim (contract w1) ∧ VictimsEqual (contract w1) ∧
    SufferingFirst (contract w1) ∧ ¬ GoodsFixed (contract w1) := by
  refine ⟨stateless_of w1 fun _ _ _ _ => rfl, oneVictim_of w1 fun l s x y hx hy => ?_,
    victimsEqual_of_persons w1 fun _ => by simp, sufferingFirst_of w1 (fun l l' s x s' y h => ?_)
      (fun l s x h => ?_), fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  · cases l <;> cases l' <;> fin_cases x <;> fin_cases y <;> (revert h; norm_num)
  · cases l <;> fin_cases x <;> (revert h; norm_num)
  · have := h true (Set.mem_univ _) false (Set.mem_univ _) 0 (Sum.inr 1)
    rw [goods_inr, goods_inr] at this
    norm_num at this

theorem independence : ∃ (W : World) (C : Contract W) (l : C.Law),
    C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w1, true, w1_justified true, w1_not_protects⟩

noncomputable abbrev w2 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then 2 else (if l = true then 3 else 0)
  suffering l _ x := if l = true ∧ x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 5
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

theorem w2_superior : (contract w2).Superior true false :=
  superior_of_val w2 (fun φ hφ => by
      have h1 := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
      have h2 := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
      norm_num [val, w2, Fin.sum_univ_two]
      linarith)
    chooser_id (by norm_num [val, w2, Fin.sum_univ_two])

theorem conflict : (contract w2).Justified true ∧ ¬ (contract w2).Justified false ∧
    ¬ (contract w2).Protects true ∧ ¬ ProtectsExAnte (contract w2) true ∧
    (contract w2).JustifiedWithin {l | (contract w2).Protects l} false ∧
    (contract w2).JustifiedWithin {l | ProtectsExAnte (contract w2) l} false := by
  have hz : ∀ s b, (contract w2).suffering false s b = 0 := by
    intro s b
    rcases b with i | x
    · rfl
    · fin_cases x <;> norm_num
  have hnp : ¬ (contract w2).Protects true :=
    not_protects w2 (l' := false) (s := 0) (x := 0) (by norm_num) (by norm_num [Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num)
  have hne : ¬ ProtectsExAnte (contract w2) true :=
    not_protectsExAnte w2 (l' := false) (s := 0) (x := 0) (by norm_num) (by norm_num [Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [Fin.sum_univ_two])
  refine ⟨justified_of_val w2 true (fun l' h => ?_), fun h => h.2 true (Set.mem_univ _) w2_superior, hnp, hne,
    ⟨Set.mem_univ _, (protects_of_zero hz).1, fun l' _ hl' => ?_⟩,
    ⟨Set.mem_univ _, (protects_of_zero hz).2, fun l' _ hl' => ?_⟩⟩
  · cases l'
    · exact ⟨id, chooser_id, by norm_num [val, w2, Fin.sum_univ_two]⟩
    · exact absurd rfl h
  · cases l'
    · exact superior_irrefl _
    · exact absurd hl' hnp
  · cases l'
    · exact superior_irrefl _
    · exact absurd hl' hne

noncomputable abbrev w3 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l s x := if l = true then (if x = 0 then 2 else 0) else (if s = 0 ∧ x = 1 then 3 else 0)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem w3_justified : (contract w3).Justified true := by
  refine justified_of_val w3 true (fun l' h => ?_)
  cases l'
  · exact ⟨fun x => min x (-2), chooser_min (-2), by norm_num [val, w3, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem w3_maxFloor : MaxFloor (contract w3) true := by
  have hlow : ∀ s c, -2 ≤ (contract w3).welfare true s c := by
    intro s c
    rcases c with i | x
    · norm_num
    · fin_cases x <;> norm_num [w3]
  refine ⟨Set.mem_univ _, fun l' _ m hm s c => ?_⟩
  cases l'
  · have := hm 0 (Sum.inr 1)
    norm_num [w3] at this
    linarith [hlow s c]
  · exact hm s c

theorem w3_not_protects : ¬ (contract w3).Protects true ∧ ¬ ProtectsExAnte (contract w3) true :=
  ⟨not_protects w3 (l' := false) (s := 1) (x := 0) (by norm_num [w3]) (by norm_num [w3, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w3]),
    not_protectsExAnte w3 (l' := false) (s := 1) (x := 0) (by norm_num [w3]) (by norm_num [w3, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w3, Fin.sum_univ_two])⟩

theorem w3_premises : GoodsFixed (contract w3) ∧ OneVictim (contract w3) ∧ VictimsEqual (contract w3) ∧
    SufferingFirst (contract w3) ∧ ¬ Stateless (contract w3) := by
  refine ⟨goodsFixed_of w3 fun _ _ _ _ => rfl, oneVictim_of w3 fun l s x y hx hy => ?_,
    victimsEqual_of_persons w3 fun _ => by simp, sufferingFirst_of_zero w3 fun _ _ _ => rfl, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> fin_cases s <;> (revert hx hy; norm_num)
  · have := h false (Set.mem_univ _) 0 1 (Sum.inr 1)
    rw [suffering_inr, suffering_inr] at this
    norm_num [w3] at this

noncomputable abbrev w4 : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 3 else 0) else (if x = 0 then 0 else 2)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem w4_justified : (contract w4).Justified true := by
  refine justified_of_val w4 true (fun l' h => ?_)
  cases l'
  · exact ⟨id, chooser_id, by norm_num [val, w4, Fin.sum_univ_three, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem w4_not_protects : ¬ (contract w4).Protects true ∧ ¬ ProtectsExAnte (contract w4) true :=
  ⟨not_protects w4 (l' := false) (s := 0) (x := 0) (by norm_num [w4]) (by norm_num [w4, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w4]),
    not_protectsExAnte w4 (l' := false) (s := 0) (x := 0) (by norm_num [w4]) (by norm_num [w4, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w4, Fin.sum_univ_two])⟩

theorem w4_maximin : val w4 (fun x => min x (-2)) true < val w4 (fun x => min x (-2)) false := by
  norm_num [val, w4, Fin.sum_univ_three, Fin.sum_univ_two]

theorem w4_premises : GoodsFixed (contract w4) ∧ Stateless (contract w4) ∧ VictimsEqual (contract w4) ∧
    SufferingFirst (contract w4) ∧ ¬ OneVictim (contract w4) := by
  refine ⟨goodsFixed_of w4 fun _ _ _ _ => rfl, stateless_of w4 fun _ _ _ _ => rfl,
    victimsEqual_of_persons w4 fun _ => by simp, sufferingFirst_of_zero w4 fun _ _ _ => rfl, fun h => ?_⟩
  have := h false (Set.mem_univ _) 0 (Sum.inr 1) (Sum.inr 2) (by norm_num [w4]) (by norm_num [w4])
  simp at this

noncomputable abbrev w5 : Spec (Fin 2) where
  kind x := if x = 0 then .animal else .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 3 else 0) else (if x = 0 then 0 else 2)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem w5_animal : (world w5.kind).kind (Sum.inr 0) = .animal := by
  show w5.kind 0 = .animal
  simp

theorem w5_justified : (contract w5).Justified true := by
  refine justified_of_val w5 true (fun l' h => ?_)
  cases l'
  · exact ⟨id, chooser_id, by norm_num [val, w5, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem w5_not_protects : ¬ (contract w5).Protects true ∧ ¬ ProtectsExAnte (contract w5) true :=
  ⟨not_protects w5 (l' := false) (s := 0) (x := 0) (by norm_num [w5]) (by norm_num [w5, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w5]),
    not_protectsExAnte w5 (l' := false) (s := 0) (x := 0) (by norm_num [w5]) (by norm_num [w5, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w5, Fin.sum_univ_two])⟩

theorem w5_maximin : val w5 (fun x => min x (-2)) true < val w5 (fun x => min x (-2)) false := by
  norm_num [val, w5, Fin.sum_univ_two]

theorem w5_premises : GoodsFixed (contract w5) ∧ Stateless (contract w5) ∧ OneVictim (contract w5) ∧
    SufferingFirst (contract w5) ∧ ¬ VictimsEqual (contract w5) := by
  refine ⟨goodsFixed_of w5 fun _ _ _ _ => rfl, stateless_of w5 fun _ _ _ _ => rfl,
    oneVictim_of w5 fun l s x y hx hy => ?_, sufferingFirst_of_zero w5 fun _ _ _ => rfl, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  · have := h true (Set.mem_univ _) false (Set.mem_univ _) 0 (Sum.inr 0) (Sum.inr 1)
      (by norm_num [w5]) (by norm_num [w5])
    norm_num [w5] at this

noncomputable abbrev w6 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ x := if x = 0 then 10 else 0
  suffering l _ x := if l = true then (if x = 0 then 2 else 0) else (if x = 0 then 0 else 1)
  animalChance := 1 / 2
  cap := 10
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by norm_num [Fin.sum_univ_two]

theorem w6_justified : (contract w6).Justified true := by
  refine justified_of_val w6 true (fun l' h => ?_)
  cases l'
  · exact ⟨fun x => min x 0, chooser_min 0, by norm_num [val, w6, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem w6_maxFloor : MaxFloor (contract w6) true := by
  have hlow : ∀ s c, 0 ≤ (contract w6).welfare true s c := by
    intro s c
    rcases c with i | x
    · norm_num
    · fin_cases x <;> norm_num [w6]
  refine ⟨Set.mem_univ _, fun l' _ m hm s c => ?_⟩
  cases l'
  · have := hm 0 (Sum.inr 1)
    norm_num [w6] at this
    linarith [hlow s c]
  · exact hm s c

theorem w6_not_protects : ¬ (contract w6).Protects true ∧ ¬ ProtectsExAnte (contract w6) true :=
  ⟨not_protects w6 (l' := false) (s := 0) (x := 0) (by norm_num [w6]) (by norm_num [w6, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w6]),
    not_protectsExAnte w6 (l' := false) (s := 0) (x := 0) (by norm_num [w6]) (by norm_num [w6, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w6, Fin.sum_univ_two])⟩

theorem w6_premises : GoodsFixed (contract w6) ∧ Stateless (contract w6) ∧ OneVictim (contract w6) ∧
    VictimsEqual (contract w6) ∧ ¬ SufferingFirst (contract w6) := by
  refine ⟨goodsFixed_of w6 fun _ _ _ _ => rfl, stateless_of w6 fun _ _ _ _ => rfl,
    oneVictim_of w6 fun l s x y hx hy => ?_, victimsEqual_of_persons w6 fun _ => by simp, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  · have := h true (Set.mem_univ _) false (Set.mem_univ _) 0 (Sum.inr 0) 0 (Sum.inr 1) (by norm_num [w6])
    norm_num [w6] at this

noncomputable abbrev w7 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 2 else 0) else (if x = 0 then 0 else 1)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem w7_triage : Triage (contract w7) where
  goods_fixed := goodsFixed_of w7 fun _ _ _ _ => rfl
  stateless := stateless_of w7 fun _ _ _ _ => rfl
  one_victim := oneVictim_of w7 fun l s x y hx hy => by
    fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  victims_equal := victimsEqual_of_persons w7 fun _ => by simp
  suffering_first := sufferingFirst_of_zero w7 fun _ _ _ => rfl

theorem w7_superior : (contract w7).Superior false true :=
  superior_of_val w7 (fun φ hφ => by
      have := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
      norm_num [val, w7, Fin.sum_univ_two]
      linarith)
    chooser_id (by norm_num [val, w7, Fin.sum_univ_two])

theorem w7_laws : (contract w7).Justified false ∧ (contract w7).Protects false ∧
    ¬ (contract w7).Justified true ∧ ¬ (contract w7).Protects true := by
  have hj : (contract w7).Justified false :=
    justified_of_val w7 false (fun l' h => by
      cases l'
      · exact absurd rfl h
      · exact ⟨id, chooser_id, by norm_num [val, w7, Fin.sum_univ_two]⟩)
  exact ⟨hj, protects_of_triage hj w7_triage, fun h => h.2 false (Set.mem_univ _) w7_superior,
    not_protects w7 (l' := false) (s := 0) (x := 0) (by norm_num [w7]) (by norm_num [w7, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w7])⟩

theorem goodsFixed_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    Stateless C ∧ OneVictim C ∧ VictimsEqual C ∧ SufferingFirst C ∧ ¬ GoodsFixed C ∧
    C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w1, true, w1_premises.1, w1_premises.2.1, w1_premises.2.2.1, w1_premises.2.2.2.1,
    w1_premises.2.2.2.2, w1_justified true, w1_not_protects⟩

theorem stateless_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    GoodsFixed C ∧ OneVictim C ∧ VictimsEqual C ∧ SufferingFirst C ∧ FloorAttained C ∧ ¬ Stateless C ∧
    C.Justified l ∧ MaxFloor C l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w3, true, w3_premises.1, w3_premises.2.1, w3_premises.2.2.1, w3_premises.2.2.2.1,
    floorAttained w3, w3_premises.2.2.2.2, w3_justified, w3_maxFloor, w3_not_protects⟩

theorem oneVictim_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    GoodsFixed C ∧ Stateless C ∧ VictimsEqual C ∧ SufferingFirst C ∧ ¬ OneVictim C ∧
    C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w4, true, w4_premises.1, w4_premises.2.1, w4_premises.2.2.1, w4_premises.2.2.2.1,
    w4_premises.2.2.2.2, w4_justified, w4_not_protects⟩

theorem victimsEqual_needed : ∃ (W : World) (C : Contract W) (l : C.Law) (b : W.Being),
    GoodsFixed C ∧ Stateless C ∧ OneVictim C ∧ SufferingFirst C ∧ ¬ VictimsEqual C ∧
    W.kind b = .animal ∧ C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w5, true, Sum.inr 0, w5_premises.1, w5_premises.2.1, w5_premises.2.2.1, w5_premises.2.2.2.1,
    w5_premises.2.2.2.2, w5_animal, w5_justified, w5_not_protects⟩

theorem sufferingFirst_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    GoodsFixed C ∧ Stateless C ∧ OneVictim C ∧ VictimsEqual C ∧ FloorAttained C ∧ ¬ SufferingFirst C ∧
    C.Justified l ∧ MaxFloor C l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w6, true, w6_premises.1, w6_premises.2.1, w6_premises.2.2.1, w6_premises.2.2.2.1,
    floorAttained w6, w6_premises.2.2.2.2, w6_justified, w6_maxFloor, w6_not_protects⟩

theorem triage_consistent : ∃ (W : World) (C : Contract W), Triage C ∧ FloorAttained C ∧
    (∃ l, C.Justified l ∧ C.Protects l) ∧ ∃ l, ¬ C.Protects l :=
  ⟨_, contract w7, w7_triage, floorAttained w7, ⟨false, w7_laws.1, w7_laws.2.1⟩, true, w7_laws.2.2.2⟩

noncomputable abbrev w8 : Spec (Fin 2) where
  kind _ := .human
  Law := Fin 3
  goods l _ _ := if l = 2 then 0 else 1
  suffering l _ x := if l = 0 then (if x = 0 then 3 else 0) else (if x = 1 then 2 else 0)
  animalChance := 1 / 2
  cap := 2
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by simp only [Fin.sum_univ_two]; split_ifs <;> norm_num

theorem w8_justified : (contract w8).Justified 1 := by
  refine justified_of_val w8 1 (fun (l' : Fin 3) h => ⟨id, chooser_id, ?_⟩)
  fin_cases l'
  · norm_num [val, w8, Fin.sum_univ_two]
  · exact absurd rfl h
  · norm_num [val, w8, Fin.sum_univ_two]

theorem w8_spares {l' : Fin 3} (h : Spares (contract w8) l' 1) : l' = 0 := by
  obtain ⟨-, s, b, hlt⟩ := h
  rcases b with i | x
  · rw [suffering_inl, suffering_inl] at hlt
    exact absurd hlt (lt_irrefl 0)
  · rw [suffering_inr, suffering_inr] at hlt
    revert hlt
    fin_cases l' <;> fin_cases x <;> norm_num [w8]

theorem w8_triageAt : TriageAt (contract w8) 1 := by
  have hst : Stateless (contract w8) := stateless_of w8 fun _ _ _ _ => rfl
  have hov : OneVictim (contract w8) := oneVictim_of w8 fun (l : Fin 3) s x y hx hy => by
    revert hx hy
    fin_cases l <;> fin_cases x <;> fin_cases y <;> norm_num [w8]
  have hve : VictimsEqual (contract w8) := victimsEqual_of_persons w8 fun _ => by simp
  refine ⟨fun l' h s b => ?_, hst 1 (Set.mem_univ _), fun l' h => hst l' h.1, hov 1 (Set.mem_univ _),
    fun l' h => hov l' h.1, fun l' h => hve 1 (Set.mem_univ _) l' h.1, fun l' h s b c hlt => ?_⟩
  · obtain rfl := w8_spares h
    rcases b with i | x
    · simp
    · norm_num [w8]
  · obtain rfl := w8_spares h
    rcases b with i | x
    · rw [suffering_inl] at hlt
      exact absurd hlt (not_lt.2 ((contract w8).suffering_nonneg _ _ _))
    · rcases c with j | y
      · rw [suffering_inl, suffering_inr] at hlt
        rw [welfare_inl, welfare_inr]
        revert hlt
        fin_cases x <;> norm_num [w8]
      · rw [suffering_inr, suffering_inr] at hlt
        rw [welfare_inr, welfare_inr]
        revert hlt
        fin_cases x <;> fin_cases y <;> norm_num [w8]

theorem w8_not_goodsFixed : ¬ GoodsFixed (contract w8) := by
  intro h
  have := h 1 (Set.mem_univ _) 2 (Set.mem_univ _) 0 (Sum.inr 0)
  rw [goods_inr, goods_inr] at this
  norm_num [w8] at this

theorem triageAt_weaker : TriageAt (contract w8) 1 ∧ ¬ Triage (contract w8) :=
  ⟨w8_triageAt, fun h => w8_not_goodsFixed h.goods_fixed⟩

theorem w8_laws : (contract w8).Protects 1 ∧ ProtectsExAnte (contract w8) 1 ∧ Spares (contract w8) 0 1 ∧
    ¬ (contract w8).Protects 0 :=
  ⟨protects_of_triageAt w8_justified w8_triageAt, protectsExAnte_of_triageAt w8_justified w8_triageAt,
    ⟨Set.mem_univ _, 0, Sum.inr 1, by norm_num [w8]⟩,
    not_protects w8 (l := 0) (l' := 1) (s := 0) (x := 0) (by norm_num [w8]) (by norm_num [w8, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w8])⟩

theorem triageAt_consistent : ∃ (W : World) (C : Contract W) (l l' : C.Law),
    C.Justified l ∧ TriageAt C l ∧ ¬ Triage C ∧ ¬ GoodsFixed C ∧ Spares C l' l ∧
    C.Protects l ∧ ProtectsExAnte C l ∧ ¬ C.Protects l' :=
  ⟨_, contract w8, 1, 0, w8_justified, w8_triageAt, triageAt_weaker.2, w8_not_goodsFixed, w8_laws.2.2.1,
    w8_laws.1, w8_laws.2.1, w8_laws.2.2.2⟩

end Lex.Suffering
