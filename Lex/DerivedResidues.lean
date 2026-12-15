import Lex.DeterrenceMargin
import Lex.ModelPriors
import Lex.Sanctions
import Lex.VeilAnimals
import Lex.RuleResidues
import Lex.ChoicesSettled
import Lex.GeneralTheorems

open Finset

namespace Lex.DerivedResidues

section Indifferent

open DeterrenceMargin

variable {G π K c : ℝ}

theorem least_unit_weak (hπ : 0 < π) (hc : 0 < c) {u : ℝ} (hu : 0 < u) :
    IsLeast {k : ℕ | G ≤ expected π K c (u * k)} ⌈threshold G π K c / u⌉₊ := by
  simp only [deters_iff hπ hc]
  have e : ∀ k : ℕ, threshold G π K c ≤ u * k ↔ threshold G π K c / u ≤ k := fun k => by
    rw [div_le_iff₀ hu, mul_comm]
  exact ⟨(e _).2 (Nat.le_ceil _), fun k hk => Nat.ceil_le.2 ((e k).1 hk)⟩

theorem unit_gap {x : ℝ} (hx : 0 ≤ x) (hn : ¬ ∃ k : ℕ, x = k) : ⌊x⌋₊ + 1 = ⌈x⌉₊ := by
  have hlt : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) fun e => hn ⟨_, e.symm⟩
  have h1 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.2 (by push_cast; exact (Nat.lt_floor_add_one x).le)
  have h2 : ⌊x⌋₊ < ⌈x⌉₊ := Nat.lt_ceil.2 hlt
  omega

theorem leastWhole_gap (hπ : 0 < π) (hc : 0 < c) (h0 : 0 ≤ threshold G π K c) {u : ℝ} (hu : 0 < u) :
    IsLeast {k : ℕ | G < expected π K c (u * k)} (⌊threshold G π K c / u⌋₊ + 1) ∧
      IsLeast {k : ℕ | G ≤ expected π K c (u * k)} ⌈threshold G π K c / u⌉₊ ∧
      ((¬ ∃ k : ℕ, threshold G π K c / u = k) → ⌊threshold G π K c / u⌋₊ + 1 = ⌈threshold G π K c / u⌉₊) ∧
      ∀ k : ℕ, threshold G π K c / u = k →
        ⌊threshold G π K c / u⌋₊ + 1 = k + 1 ∧ ⌈threshold G π K c / u⌉₊ = k :=
  ⟨least_unit hπ hc h0 hu, least_unit_weak hπ hc hu, unit_gap (div_nonneg h0 hu.le),
    fun k hk => by rw [hk, Nat.floor_natCast, Nat.ceil_natCast]; exact ⟨rfl, rfl⟩⟩

theorem indifferent_idle (hπ : 0 < π) (hc : 0 < c) (h0 : 0 ≤ threshold G π K c) {u : ℝ} (hu : 0 < u)
    (hn : ¬ ∃ k : ℕ, threshold G π K c / u = k) :
    IsLeast {k : ℕ | G < expected π K c (u * k)} ⌈threshold G π K c / u⌉₊ ∧
      IsLeast {k : ℕ | G ≤ expected π K c (u * k)} ⌈threshold G π K c / u⌉₊ := by
  obtain ⟨h1, h2, h3, -⟩ := leastWhole_gap hπ hc h0 hu
  rw [h3 hn] at h1
  exact ⟨h1, h2⟩

theorem indifferent_one_unit (hπ : 0 < π) (hc : 0 < c) {u : ℝ} (hu : 0 < u) {k : ℕ}
    (hk : threshold G π K c / u = k) :
    IsLeast {j : ℕ | G < expected π K c (u * j)} (k + 1) ∧ IsLeast {j : ℕ | G ≤ expected π K c (u * j)} k := by
  have h0 : 0 ≤ threshold G π K c := by
    have : 0 ≤ threshold G π K c / u := by rw [hk]; exact Nat.cast_nonneg k
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hu)
  obtain ⟨h1, h2, -, h4⟩ := leastWhole_gap hπ hc h0 hu
  obtain ⟨e1, e2⟩ := h4 k hk
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

theorem least_unit_zero (hπ : 0 < π) (hc : 0 < c) (h0 : threshold G π K c < 0) {u : ℝ} (_hu : 0 < u) :
    IsLeast {k : ℕ | G < expected π K c (u * k)} 0 ∧ IsLeast {k : ℕ | G ≤ expected π K c (u * k)} 0 := by
  simp only [strictly_deters_iff hπ hc, deters_iff hπ hc]
  refine ⟨⟨by simpa using h0, fun k _ => Nat.zero_le k⟩, ⟨by simpa using h0.le, fun k _ => Nat.zero_le k⟩⟩

theorem detersAt_id_iff {p g w F : ℝ} : Sanctions.DetersAt id p g w F ↔ g ≤ expected p 0 1 F := by
  unfold Sanctions.DetersAt
  rw [Sanctions.fineLoss_id]
  simp [expected]

end Indifferent

section Models

open ModelCertify

variable {n : ℕ}

def CertifiedWith (Agg : Set ((Fin n → ℝ) → ℝ)) (a b : Fin n → (ℝ → ℝ) → ℝ) : Prop :=
  (WeakEvery a b ∧ ∀ g ∈ Agg, ∀ φ, Chooser φ → g (fun m => b m φ) ≤ g (fun m => a m φ)) ∧
    ((∃ m φ, Chooser φ ∧ b m φ < a m φ) ∨ ∃ g ∈ Agg, ∃ φ, Chooser φ ∧ g (fun m => b m φ) < g (fun m => a m φ))

theorem certifiedWith_iff {Agg : Set ((Fin n → ℝ) → ℝ)} (hAgg : ∀ g ∈ Agg, Monotone g)
    (a b : Fin n → (ℝ → ℝ) → ℝ) : CertifiedWith Agg a b ↔ Certified a b := by
  rw [certified_iff]
  constructor
  · rintro ⟨⟨hw, -⟩, h | ⟨g, -, φ, hφ, hlt⟩⟩
    · exact ⟨hw, h⟩
    · refine ⟨hw, ?_⟩
      by_contra hne
      push Not at hne
      have e : (fun m => a m φ) = fun m => b m φ := funext fun m => le_antisymm (hne m φ hφ) (hw m φ hφ)
      rw [e] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨hw, h⟩
    exact ⟨⟨hw, fun g hg φ hφ => hAgg g hg fun m => hw m φ hφ⟩, Or.inl h⟩

noncomputable def worst (hne : (univ : Finset (Fin n)).Nonempty) : (Fin n → ℝ) → ℝ := fun v => univ.inf' hne v

theorem worst_monotone (hne : (univ : Finset (Fin n)).Nonempty) : Monotone (worst hne) :=
  fun _ _ h => (le_inf'_iff hne _).2 fun m hm => (inf'_le _ hm).trans (h m)

theorem worst_idle (hne : (univ : Finset (Fin n)).Nonempty) (a b : Fin n → (ℝ → ℝ) → ℝ) :
    CertifiedWith {worst hne} a b ↔ Certified a b :=
  certifiedWith_iff (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact worst_monotone hne) a b

section Across

variable {W : World} {C : Contract W} {ι : Type*}

open RuleResidues Contract

def inModel (br : C.Law → Set (Fin n × ι)) (l : C.Law) (m : Fin n) : Set ι := {i | (m, i) ∈ br l}

theorem meets_iff_every_model (br : C.Law → Set (Fin n × ι)) (l : C.Law) :
    l ∈ Meets br ↔ ∀ m, inModel br l m = ∅ := by
  constructor
  · intro h m
    ext i
    simp only [inModel, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hi
    have e : br l = ∅ := h
    rw [e] at hi
    exact hi
  · intro h
    show br l = ∅
    ext ⟨m, i⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hi
    have : i ∈ inModel br l m := hi
    rw [h m] at this
    exact this

theorem kept_meets_every_model {S : Set C.Law} {br : C.Law → Set (Fin n × ι)}
    (h : ∃ l ∈ S, ∀ m, inModel br l m = ∅) {l : C.Law} (hl : l ∈ keepLeast C S br) :
    ∀ m, inModel br l m = ∅ := by
  obtain ⟨l0, h0, hm⟩ := h
  have hx : ∃ l ∈ S, l ∈ Meets br := ⟨l0, h0, (meets_iff_every_model br l0).2 hm⟩
  rw [keepLeast_eq_filterOr hx] at hl
  exact (meets_iff_every_model br l).1 (filterOr_of_exists hx hl)

theorem breach_in_one_model_binds {S : Set C.Law} {br : C.Law → Set (Fin n × ι)} {l l' : C.Law} {m : Fin n}
    {i : ι} (hl' : l' ∈ S) (hle : br l' ⊆ br l) (hi : i ∈ inModel br l m) (hi' : i ∉ inModel br l' m) :
    l ∉ keepLeast C S br :=
  avoidable_case_binds hl' hle hi hi'

end Across

end Models

section Fund

variable {W : World} {C : Contract W}

theorem proceeds_idle_of_whole (K : Fund C) {l l' : C.Law} {v : W.Being} (hv : v ∈ K.victims)
    (x : C.State → ℝ) (θ : W.Being → ℝ)
    (hbase_v : ∀ s, K.base l s v = K.base l' s v + x s)
    (hpay_v : ∀ s, K.payout l s v = K.payout l' s v - x s)
    (hfines : ∀ s, K.fromFines l s = K.fromFines l' s - x s)
    (hbase : ∀ s b, b ≠ v → K.base l s b = K.base l' s b)
    (hpay : ∀ s b, b ≠ v → K.payout l s b = K.payout l' s b)
    (hshare : ∀ s b, K.levy l s b = θ b * ∑ b' ∈ K.payers, K.levy l s b')
    (hshare' : ∀ s b, K.levy l' s b = θ b * ∑ b' ∈ K.payers, K.levy l' s b') :
    ∀ s b, C.welfare l s b = C.welfare l' s b := by
  classical
  intro s
  have hp : ∀ b, K.payout l s b = K.payout l' s b - if b = v then x s else 0 := fun b => by
    by_cases hb : b = v
    · subst hb; simp [hpay_v]
    · simp [hb, hpay s b hb]
  have htot : ∑ b ∈ K.payers, K.levy l s b = ∑ b ∈ K.payers, K.levy l' s b := by
    rw [K.levy_total, K.levy_total, Finset.sum_congr rfl fun b _ => hp b, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', hfines]
    simp only [hv, ite_true]
    ring
  have hlevy : ∀ b, K.levy l s b = K.levy l' s b := fun b => by rw [hshare, hshare', htot]
  intro b
  rw [K.welfare_eq, K.welfare_eq, hlevy b]
  by_cases hb : b = v
  · rw [hb, hbase_v, hpay_v]; ring
  · rw [hbase s b hb, hpay s b hb]

theorem proceeds_value_eq {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l = C.value T φ l' := by
  unfold Contract.value
  simp_rw [h]

theorem proceeds_not_superior {l l' : C.Law} (h : ∀ s b, C.welfare l s b = C.welfare l' s b) :
    ¬ C.Superior l l' ∧ ¬ C.Superior l' l := by
  constructor
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [proceeds_value_eq h T φ] at hT
    exact lt_irrefl _ hT
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [proceeds_value_eq h T φ] at hT
    exact lt_irrefl _ hT

theorem proceeds_justified_iff {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l s b = C.welfare l' s b) : C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hf hf' fun s b => (h s b).symm

theorem proceeds_tie {v x z : ℝ} (hx : 0 ≤ x) (hz : z ≤ x) :
    ∀ φ : ℝ → ℝ, Chooser φ →
      φ (VeilAnimals.capped v v z 0) + φ (VeilAnimals.capped v v z 1) ≤
        φ (VeilAnimals.whole v v x 0) + φ (VeilAnimals.whole v v x 1) :=
  ((VeilAnimals.proceeds_choice v v x z).2).2
    ⟨le_min ((min_le_left _ _).trans (by linarith)) (min_le_left _ _), hz⟩

theorem proceeds_tie_pure (v x : ℝ) (φ : ℝ → ℝ) :
    φ (VeilAnimals.capped v v x 0) + φ (VeilAnimals.capped v v x 1) =
      φ (VeilAnimals.whole v v x 0) + φ (VeilAnimals.whole v v x 1) := by
  simp only [VeilAnimals.capped, VeilAnimals.whole, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

end Fund

section Line

variable {W : World} {C : Contract W}

theorem line_idle {tb1 tb2 : C.Law → Prop} (hsub : ∀ l, tb1 l → tb2 l)
    (h : ∀ l ∈ C.feasible, tb2 l → ∃ l' ∈ C.feasible, ¬ tb2 l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, VeilAnimals.AWL C l l' cost concern) (l : C.Law) :
    C.JustifiedWithin {l | ¬ tb1 l} l ↔ C.JustifiedWithin {l | ¬ tb2 l} l := by
  have h1 : ∀ l ∈ C.feasible, tb1 l → ∃ l' ∈ C.feasible, ¬ tb1 l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, VeilAnimals.AWL C l l' cost concern := fun l hl ht => by
    obtain ⟨l', hl', hn, hA⟩ := h l hl (hsub l ht)
    exact ⟨l', hl', fun h' => hn (hsub l' h'), hA⟩
  rw [VeilAnimals.limit_b_idle h1, VeilAnimals.limit_b_idle h]
  constructor
  · rintro ⟨hj, -⟩
    refine ⟨hj, fun ht => ?_⟩
    obtain ⟨l', hl', -, cost, concern, hA⟩ := h l hj.1 ht
    exact hj.2 l' hl' (VeilAnimals.total_ban_rejected hA).superior
  · rintro ⟨hj, hn⟩
    exact ⟨hj, fun ht => hn (hsub l ht)⟩

theorem line_idle_justified {tb : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, tb l → ∃ l' ∈ C.feasible, ¬ tb l' ∧
      ∃ cost concern : C.State → W.Being → ℝ, VeilAnimals.AWL C l l' cost concern) (l : C.Law) :
    C.JustifiedWithin {l | ¬ tb l} l ↔ C.Justified l := by
  rw [VeilAnimals.limit_b_idle h]
  refine ⟨fun h' => h'.1, fun hj => ⟨hj, fun ht => ?_⟩⟩
  obtain ⟨l', hl', -, cost, concern, hA⟩ := h l hj.1 ht
  exact hj.2 l' hl' (VeilAnimals.total_ban_rejected hA).superior

end Line

section Threshold

open VeilRanked (valFines valConf)

theorem cap_step_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w c) ↔ c / H ≤ q :=
  ChoicesSettled.threshold_iff hq0 hq1 hH

theorem cap_steps_initial {q r : ℕ → ℝ} (hq : Antitone q) (hr : Monotone r) {N N' : ℕ} (h : N' ≤ N)
    (hN : r N ≤ q N) : r N' ≤ q N' :=
  (hr h).trans (hN.trans (hq h))

theorem presumption_of_eval {w q q0 H c : ℝ} (hq0 : 0 ≤ q0) (hq : q0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H)
    (heval : c / H ≤ q0) : ∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w c :=
  (ChoicesSettled.threshold_iff (hq0.trans hq) hq1 hH).2 (heval.trans hq)

theorem presumption_overrides {w q H c : ℝ} (hH : 0 < H) (hlow : q < c / H) :
    valConf id w c < valFines id w q H := by
  rw [lt_div_iff₀ hH] at hlow
  simp only [valFines, valConf, id]
  nlinarith

end Threshold

section Level

def SinglePeaked (f : ℝ → ℝ) (p : ℝ) : Prop := General.SinglePeaked f p

theorem default_level (d : ℝ) :
    (∀ (f : ℝ → ℝ) (p D : ℝ), SinglePeaked f p → d ≤ p → D ≤ d → f D ≤ f d) ∧
      ∀ D, d < D → ∃ (f : ℝ → ℝ) (p : ℝ), SinglePeaked f p ∧ d ≤ p ∧ f D < f d :=
  General.default_level d

theorem held_singlePeaked {A K : ℝ} (hK : 0 < K) : SinglePeaked (ChoicesSettled.held A K) (A / K) :=
  General.singlePeaked_quadratic hK

theorem period_of_decay (d : ℝ) :
    (∀ A K D, 0 < K → d ≤ A / K → D ≤ d → ChoicesSettled.held A K D ≤ ChoicesSettled.held A K d) ∧
      ∀ D, d < D → ∃ A K, 0 < K ∧ d ≤ A / K ∧ ChoicesSettled.held A K D < ChoicesSettled.held A K d :=
  ⟨fun _ _ D hK hd hD => (default_level d).1 _ _ D (held_singlePeaked hK) hd hD,
    (ChoicesSettled.default_period d).2⟩

end Level

section Order

variable {W : World} {C : Contract W} {ι : Type*}

open RuleResidues Contract

theorem keepLeast_eq_of_meets {S : Set C.Law} {br : C.Law → Set ι} (h : ∃ l ∈ S, l ∈ Meets br) :
    keepLeast C S br = {l | l ∈ S ∧ l ∈ Meets br} := by
  ext l
  constructor
  · intro hl
    refine ⟨hl.1, ?_⟩
    rw [keepLeast_eq_filterOr h] at hl
    exact filterOr_of_exists h hl
  · rintro ⟨hl, hm⟩
    refine ⟨hl, fun l' _ _ => ?_⟩
    have e : br l = ∅ := hm
    rw [e]
    exact Set.empty_subset _

theorem order_idle_of_joint {P T : C.Law → Set ι} (h : ∃ l ∈ C.feasible, l ∈ Meets P ∧ l ∈ Meets T) :
    ruleBaseLeast C [P, T] = ruleBaseLeast C [T, P] := by
  obtain ⟨l0, h0, hP, hT⟩ := h
  simp only [ruleBaseLeast, List.foldl_cons, List.foldl_nil]
  rw [keepLeast_eq_of_meets ⟨l0, h0, hP⟩, keepLeast_eq_of_meets ⟨l0, h0, hT⟩]
  have m1 : l0 ∈ {l | l ∈ C.feasible ∧ l ∈ Meets P} := ⟨h0, hP⟩
  have m2 : l0 ∈ {l | l ∈ C.feasible ∧ l ∈ Meets T} := ⟨h0, hT⟩
  rw [keepLeast_eq_of_meets ⟨l0, m1, hT⟩, keepLeast_eq_of_meets ⟨l0, m2, hP⟩]
  ext l
  simp only [Set.mem_ofPred_eq]
  tauto

theorem keepLeast_singleton (l0 : C.Law) (br : C.Law → Set ι) : keepLeast C {l0} br = {l0} := by
  ext l
  constructor
  · exact fun h => h.1
  · intro h
    rw [Set.mem_singleton_iff.1 h]
    exact ⟨rfl, fun l' hl' _ => by rw [Set.mem_singleton_iff.1 hl']⟩

theorem conflict_orders {P T : C.Law → Set ι} {L1 L2 : C.Law} (hfeas : C.feasible = {L1, L2})
    (h1P : L1 ∈ Meets P) (h1T : L1 ∉ Meets T) (h2T : L2 ∈ Meets T) (h2P : L2 ∉ Meets P) :
    ruleBaseLeast C [P, T] = {L1} ∧ ruleBaseLeast C [T, P] = {L2} := by
  have k1 : keepLeast C C.feasible P = {L1} := by
    rw [keepLeast_eq_of_meets ⟨L1, by rw [hfeas]; exact Set.mem_insert _ _, h1P⟩, hfeas]
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hm⟩
      · rfl
      · exact absurd hm h2P
    · rintro rfl
      exact ⟨Or.inl rfl, h1P⟩
  have k2 : keepLeast C C.feasible T = {L2} := by
    rw [keepLeast_eq_of_meets ⟨L2, by rw [hfeas]; exact Set.mem_insert_of_mem _ rfl, h2T⟩, hfeas]
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hm⟩
      · exact absurd hm h1T
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, h2T⟩
  simp only [ruleBaseLeast, List.foldl_cons, List.foldl_nil]
  rw [k1, k2, keepLeast_singleton, keepLeast_singleton]
  exact ⟨rfl, rfl⟩

theorem conflict_veil {L1 L2 : C.Law} (hfeas : C.feasible = {L1, L2}) :
    (C.Justified L1 ↔ ¬ C.Superior L2 L1) ∧ (C.Justified L2 ↔ ¬ C.Superior L1 L2) :=
  General.justified_iff_of_eq_pair hfeas

theorem conflict_veil_weak {P T : C.Law → Set ι} {L1 L2 : C.Law} (hfeas : C.feasible = {L1, L2})
    (h1P : L1 ∈ Meets P) (h1T : L1 ∉ Meets T) (h2T : L2 ∈ Meets T) (h2P : L2 ∉ Meets P) :
    ((∀ l ∈ ruleBaseLeast C [P, T], C.Justified l) ↔ ¬ C.Superior L2 L1) ∧
      ((∀ l ∈ ruleBaseLeast C [T, P], C.Justified l) ↔ ¬ C.Superior L1 L2) ∧
      (C.Superior L1 L2 → (∀ l ∈ ruleBaseLeast C [P, T], C.Justified l) ∧
        ∃ l ∈ ruleBaseLeast C [T, P], ¬ C.Justified l) := by
  obtain ⟨o1, o2⟩ := conflict_orders hfeas h1P h1T h2T h2P
  obtain ⟨v1, v2⟩ := conflict_veil hfeas
  rw [o1, o2]
  have e : ∀ L : C.Law, (∀ l ∈ ({L} : Set C.Law), C.Justified l) ↔ C.Justified L := fun L =>
    ⟨fun h => h L rfl, fun h l hl => by rw [Set.mem_singleton_iff.1 hl]; exact h⟩
  rw [e, e, ← v1, ← v2]
  refine ⟨Iff.rfl, Iff.rfl, fun hs => ⟨v1.2 (Contract.superior_asymm hs), L2, rfl, fun hj => v2.1 hj hs⟩⟩

end Order

section Many

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def wholeN (base : ι → ℝ) (v : ι) (x : ℝ) : ι → ℝ := fun i => if i = v then base i + x else base i

def cappedN (base z : ι → ℝ) : ι → ℝ := fun i => base i + z i

theorem sum_ite_sub (p z : ι → ℝ) (v : ι) (x : ℝ) :
    ∑ i, p i * ((if i = v then x else 0) - z i) = p v * x - ∑ i, p i * z i := by
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite, Finset.sum_ite_eq']

theorem sum_sub_ite (p z : ι → ℝ) (v : ι) (x : ℝ) :
    ∑ i, p i * (z i - if i = v then x else 0) = ∑ i, p i * z i - p v * x := by
  simp [mul_sub, Finset.sum_sub_distrib, mul_ite, Finset.sum_ite_eq']

theorem proceeds_fund_many (p base z : ι → ℝ) (v : ι) (x : ℝ) (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0 ≤ z i)
    (hzv : z v = 0) (hsum : p v * x ≤ ∑ i, p i * z i) (hlow : ∀ j, 0 < z j → base j + z j ≤ base v) :
    ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ p (wholeN base v x) ≤ Application.EV φ p (cappedN base z) := by
  have e : wholeN base v x = fun i => cappedN base z i + ((if i = v then x else 0) - z i) := by
    funext i
    by_cases hi : i = v
    · subst hi; simp [wholeN, cappedN, hzv]
    · simp [wholeN, cappedN, hi]
  rw [e]
  refine VeilAnimals.spread_prefers p (cappedN base z) _ hp (by rw [sum_ite_sub]; linarith) ?_
  intro i j hi hj
  have hiv : i = v := by
    by_contra h
    simp only [h, ite_false] at hi
    linarith [hz i]
  have hjv : j ≠ v := by
    rintro rfl
    rw [hiv] at hi
    simp only [ite_true, hzv, sub_zero] at hi hj
    linarith
  simp only [hjv, ite_false, zero_sub, Left.neg_neg_iff] at hj
  subst hiv
  simp only [cappedN, hzv, add_zero]
  exact hlow j hj

theorem proceeds_fund_many_strict (p base z : ι → ℝ) (v : ι) (x : ℝ) (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0 ≤ z i)
    (hzv : z v = 0) (hlow : ∀ j, 0 < z j → base j + z j ≤ base v) {j : ι} (hj : 0 < z j) (hpj : 0 < p j) :
    Application.EV (fun y => min y (cappedN base z j)) p (wholeN base v x) <
      Application.EV (fun y => min y (cappedN base z j)) p (cappedN base z) := by
  have e : wholeN base v x = fun i => cappedN base z i + ((if i = v then x else 0) - z i) := by
    funext i
    by_cases hi : i = v
    · subst hi; simp [wholeN, cappedN, hzv]
    · simp [wholeN, cappedN, hi]
  have hjv : j ≠ v := by rintro rfl; rw [hzv] at hj; exact lt_irrefl _ hj
  rw [e]
  refine VeilAnimals.spread_strict p (cappedN base z) _ hp ?_ j (by simp [hjv, hj]) hpj
  intro i k hi hk
  have hiv : i = v := by
    by_contra h
    simp only [h, ite_false] at hi
    linarith [hz i]
  have hkv : k ≠ v := by
    rintro rfl
    rw [hiv] at hi
    simp only [ite_true, hzv, sub_zero] at hi hk
    linarith
  simp only [hkv, ite_false, zero_sub, Left.neg_neg_iff] at hk
  subst hiv
  simp only [cappedN, hzv, add_zero]
  exact hlow k hk

theorem proceeds_victim_many (p base z : ι → ℝ) (v : ι) (x : ℝ) (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, 0 ≤ z i)
    (hx : 0 ≤ x) (hzv : z v = 0) (hsum : ∑ i, p i * z i ≤ p v * x)
    (hhigh : ∀ j, 0 < z j → base v + x ≤ base j) :
    ∀ φ : ℝ → ℝ, Chooser φ → Application.EV φ p (cappedN base z) ≤ Application.EV φ p (wholeN base v x) := by
  have e : cappedN base z = fun i => wholeN base v x i + (z i - if i = v then x else 0) := by
    funext i
    by_cases hi : i = v
    · subst hi; simp [wholeN, cappedN, hzv]
    · simp [wholeN, cappedN, hi]
  rw [e]
  refine VeilAnimals.spread_prefers p (wholeN base v x) _ hp (by rw [sum_sub_ite]; linarith) ?_
  intro i j hi hj
  have hiv : i ≠ v := by
    rintro rfl
    simp only [ite_true, hzv, zero_sub] at hi
    linarith
  have hjv : j = v := by
    by_contra h
    simp only [h, ite_false, sub_zero] at hj
    linarith [hz j]
  simp only [hiv, ite_false, sub_zero] at hi
  subst hjv
  simp only [wholeN, ite_true, hiv, ite_false]
  exact hhigh i hi

end Many

end Lex.DerivedResidues
