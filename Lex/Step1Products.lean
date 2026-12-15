import Lex.Step1Residues

namespace Lex
namespace Step1Products

open Contract ChoicesSettled SettledFamilies Step1Residues

section General

variable {W : World} {C : Contract W}

def PassesAgainst (C : Contract W) (l l' : C.Law) : Prop :=
  ∀ s b, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨
      ∃ b', expSuffering C l b' < expSuffering C l' b' ∧ expSuffering C l b ≤ expSuffering C l' b'

theorem protects_iff_passesAgainst {l : C.Law} : ProtectsExAnte C l ↔ ∀ l' ∈ C.feasible, PassesAgainst C l l' :=
  ⟨fun h l' hl' s b => h s b l' hl', fun h s b l' hl' => h l' hl' s b⟩

end General

section Product

variable {W : World} {C : Contract W}

structure Separable (C : Contract W) (ι : Type) (R : ι → Type) where
  L : (∀ i, R i) → C.Law
  F : ∀ i, Set (R i)
  feasible_iff : ∀ k, k ∈ C.feasible ↔ ∃ r : ∀ i, R i, (∀ i, r i ∈ F i) ∧ L r = k
  record : W.Being → ι
  suf : ∀ i, R i → C.State → W.Being → ℝ
  wel : ∀ i, R i → C.State → W.Being → ℝ
  con : ∀ i, R i → C.State → W.Being → Prop
  suf_eq : ∀ r s b, C.suffering (L r) s b = suf (record b) (r (record b)) s b
  wel_eq : ∀ r s b, C.welfare (L r) s b = wel (record b) (r (record b)) s b
  con_iff : ∀ r s b, C.consents (L r) s b ↔ con (record b) (r (record b)) s b

namespace Separable

variable {ι : Type} {R : ι → Type}

noncomputable def expS (S : Separable C ι R) (i : ι) (x : R i) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * S.suf i x s b

noncomputable def expW (S : Separable C ι R) (i : ι) (x : R i) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * S.wel i x s b

def RecProtects (S : Separable C ι R) (i : ι) (x : R i) : Prop :=
  ∀ s b, S.record b = i → ∀ y ∈ S.F i, S.suf i y s b < S.suf i x s b →
    S.con i x s b ∨ S.expW i y b ≤ S.expW i x b ∨
      ∃ b', S.record b' = i ∧ S.expS i x b' < S.expS i y b' ∧ S.expS i x b ≤ S.expS i y b'

theorem suf_eq' (S : Separable C ι R) (r : ∀ i, R i) {s : C.State} {b : W.Being} {i : ι} (hb : S.record b = i) :
    C.suffering (S.L r) s b = S.suf i (r i) s b := by
  subst hb
  exact S.suf_eq r s b

theorem con_iff' (S : Separable C ι R) (r : ∀ i, R i) {s : C.State} {b : W.Being} {i : ι} (hb : S.record b = i) :
    C.consents (S.L r) s b ↔ S.con i (r i) s b := by
  subst hb
  exact S.con_iff r s b

theorem expSuffering_eq (S : Separable C ι R) (r : ∀ i, R i) {b : W.Being} {i : ι} (hb : S.record b = i) :
    expSuffering C (S.L r) b = S.expS i (r i) b := by
  subst hb
  unfold expSuffering expS
  simp only [S.suf_eq]

theorem expWelfare_eq (S : Separable C ι R) (r : ∀ i, R i) {b : W.Being} {i : ι} (hb : S.record b = i) :
    C.expWelfare (S.L r) b = S.expW i (r i) b := by
  subst hb
  unfold Contract.expWelfare expW
  simp only [S.wel_eq]

theorem mem_feasible (S : Separable C ι R) {r : ∀ i, R i} (hr : ∀ i, r i ∈ S.F i) : S.L r ∈ C.feasible :=
  (S.feasible_iff _).2 ⟨r, hr, rfl⟩

theorem update_mem [DecidableEq ι] (S : Separable C ι R) {r : ∀ i, R i} (hr : ∀ i, r i ∈ S.F i) {i : ι} {y : R i}
    (hy : y ∈ S.F i) : ∀ j, Function.update r i y j ∈ S.F j := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hy
  · rw [Function.update_of_ne hj]
    exact hr j

theorem recProtects_of_passes [DecidableEq ι] (S : Separable C ι R) {r : ∀ i, R i} {i : ι}
    (h : ∀ y ∈ S.F i, PassesAgainst C (S.L r) (S.L (Function.update r i y))) : S.RecProtects i (r i) := by
  intro s b hb y hy hlt
  have hri : Function.update r i y i = y := Function.update_self i y r
  have hlt' : C.suffering (S.L (Function.update r i y)) s b < C.suffering (S.L r) s b := by
    rw [S.suf_eq' (Function.update r i y) hb, S.suf_eq' r hb, hri]
    exact hlt
  rcases h y hy s b hlt' with hc | hw | ⟨b', h1, h2⟩
  · left
    exact (S.con_iff' r hb).1 hc
  · right; left
    rw [S.expWelfare_eq (Function.update r i y) hb, S.expWelfare_eq r hb, hri] at hw
    exact hw
  · right; right
    by_cases hb' : S.record b' = i
    · refine ⟨b', hb', ?_, ?_⟩
      · rw [S.expSuffering_eq r hb', S.expSuffering_eq (Function.update r i y) hb', hri] at h1
        exact h1
      · rw [S.expSuffering_eq r hb, S.expSuffering_eq (Function.update r i y) hb', hri] at h2
        exact h2
    · exfalso
      have e : Function.update r i y (S.record b') = r (S.record b') := Function.update_of_ne hb' y r
      rw [S.expSuffering_eq r (b := b') rfl, S.expSuffering_eq (Function.update r i y) (b := b') rfl, e] at h1
      exact lt_irrefl _ h1

theorem protects_iff [DecidableEq ι] (S : Separable C ι R) {r : ∀ i, R i} (hr : ∀ i, r i ∈ S.F i) :
    ProtectsExAnte C (S.L r) ↔ ∀ i, S.RecProtects i (r i) := by
  constructor
  · intro h i
    exact S.recProtects_of_passes fun y hy => (protects_iff_passesAgainst.1 h) _ (S.mem_feasible (S.update_mem hr hy))
  · intro h s b l' hl' hlt
    obtain ⟨r', hr', rfl⟩ := (S.feasible_iff l').1 hl'
    rw [S.suf_eq, S.suf_eq] at hlt
    rcases h (S.record b) s b rfl (r' (S.record b)) (hr' _) hlt with hc | hw | ⟨b', hb', h1, h2⟩
    · left
      exact (S.con_iff r s b).2 hc
    · right; left
      rw [S.expWelfare_eq r' (b := b) rfl, S.expWelfare_eq r (b := b) rfl]
      exact hw
    · right; right
      refine ⟨b', ?_, ?_⟩
      · rw [S.expSuffering_eq r hb', S.expSuffering_eq r' hb']
        exact h1
      · rw [S.expSuffering_eq r (b := b) rfl, S.expSuffering_eq r' hb']
        exact h2

theorem protects_iff_one_record [DecidableEq ι] (S : Separable C ι R) {r : ∀ i, R i} (hr : ∀ i, r i ∈ S.F i) :
    ProtectsExAnte C (S.L r) ↔ ∀ i, ∀ y ∈ S.F i, PassesAgainst C (S.L r) (S.L (Function.update r i y)) := by
  constructor
  · intro h i y hy
    exact (protects_iff_passesAgainst.1 h) _ (S.mem_feasible (S.update_mem hr hy))
  · intro h
    exact (S.protects_iff hr).2 fun i => S.recProtects_of_passes (h i)

theorem filterOr_of_exists {S : Set C.Law} {P : C.Law → Prop} (h : ∃ l ∈ S, P l) :
    filterOr C S P = {l | l ∈ S ∧ P l} := by
  ext l
  constructor
  · rintro ⟨hl, hP | hn⟩
    · exact ⟨hl, hP⟩
    · obtain ⟨k, hk, hPk⟩ := h
      exact absurd hPk (hn k hk)
  · rintro ⟨hl, hP⟩
    exact ⟨hl, Or.inl hP⟩

theorem step1_rect [DecidableEq ι] (S : Separable C ι R) {J : ∀ i, Set (R i)} (hJF : ∀ i, J i ⊆ S.F i)
    (hP : ∀ i, ∃ x ∈ J i, S.RecProtects i x) :
    filterOr C (S.L '' {r | ∀ i, r i ∈ J i}) (ProtectsExAnte C) =
      S.L '' {r | ∀ i, r i ∈ J i ∧ S.RecProtects i (r i)} := by
  have hex : ∃ l ∈ S.L '' {r | ∀ i, r i ∈ J i}, ProtectsExAnte C l := by
    choose x hxJ hxP using hP
    exact ⟨S.L x, ⟨x, hxJ, rfl⟩, (S.protects_iff fun i => hJF i (hxJ i)).2 hxP⟩
  rw [filterOr_of_exists hex]
  ext l
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hp⟩
    exact ⟨r, fun i => ⟨hr i, (S.protects_iff fun i => hJF i (hr i)).1 hp i⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, fun i => (hr i).1, rfl⟩, (S.protects_iff fun i => hJF i (hr i).1).2 fun i => (hr i).2⟩

theorem step1_idle [DecidableEq ι] (S : Separable C ι R) {T : Set C.Law} (hT : T ⊆ C.feasible) {j : ι}
    (hj : ∀ x ∈ S.F j, ¬ S.RecProtects j x) : filterOr C T (ProtectsExAnte C) = T := by
  refine filterOr_none fun l hl hp => ?_
  obtain ⟨r, hr, rfl⟩ := (S.feasible_iff l).1 (hT hl)
  exact hj (r j) (hr j) ((S.protects_iff hr).1 hp j)

theorem justified_component [DecidableEq ι] (S : Separable C ι R) {r : ∀ i, R i} (hr : ∀ i, r i ∈ S.F i)
    (hJ : C.Justified (S.L r)) {i : ι} {y : R i} (hy : y ∈ S.F i) :
    ¬ C.Superior (S.L (Function.update r i y)) (S.L r) :=
  hJ.2 _ (S.mem_feasible (S.update_mem hr hy))

theorem cascade_record_wise [DecidableEq ι] (S : Separable C ι R) {r : ∀ i, R i}
    (hr : ∀ i, r i ∈ S.F i) (hpass : ∀ i, S.RecProtects i (r i))
    (huniq : ∀ i, ∀ x ∈ S.F i, S.RecProtects i x → x = r i) (hJ : C.Justified (S.L r)) :
    stepP5 C = {S.L r} := by
  have hP : ProtectsExAnte C (S.L r) := (S.protects_iff hr).2 hpass
  show filterOr C _ (ProtectsExAnte C) = _
  rw [filterOr_of_exists ⟨S.L r, hJ, hP⟩]
  ext l
  constructor
  · rintro ⟨hl, hp⟩
    obtain ⟨r', hr', rfl⟩ := (S.feasible_iff l).1 hl.1
    have e : r' = r := funext fun i => huniq i (r' i) (hr' i) ((S.protects_iff hr').1 hp i)
    rw [e]
    exact Set.mem_singleton _
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨hJ, hP⟩

def RecHarmed (S : Separable C ι R) (i : ι) (x y : R i) (b : W.Being) : Prop :=
  S.record b = i ∧ ∃ s, S.suf i y s b < S.suf i x s b ∧ ¬ S.con i x s b ∧ S.expW i x b < S.expW i y b

def RecSpares (S : Separable C ι R) (i : ι) (x y : R i) (b : W.Being) : Prop :=
  S.record b = i ∧ S.expS i x b < S.expS i y b

structure RecPair (S : Separable C ι R) (i : ι) (x y : R i) : Prop where
  feas : ∀ z ∈ S.F i, z = x ∨ z = y
  memx : x ∈ S.F i
  memy : y ∈ S.F i
  sides : ∀ b, S.record b = i → (∀ s, S.suf i y s b ≤ S.suf i x s b) ∨ (∀ s, S.suf i x s b ≤ S.suf i y s b)

theorem RecPair.symm {S : Separable C ι R} {i : ι} {x y : R i} (h : S.RecPair i x y) : S.RecPair i y x :=
  ⟨fun z hz => (h.feas z hz).symm, h.memy, h.memx, fun b hb => (h.sides b hb).symm⟩

theorem expS_le (S : Separable C ι R) {i : ι} {x y : R i} {b : W.Being} (h : ∀ s, S.suf i x s b ≤ S.suf i y s b) :
    S.expS i x b ≤ S.expS i y b :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le

theorem expS_lt (S : Separable C ι R) {i : ι} {x y : R i} {b : W.Being} (h : ∀ s, S.suf i x s b ≤ S.suf i y s b)
    {s₀ : C.State} (h₀ : S.suf i x s₀ b < S.suf i y s₀ b) : S.expS i x b < S.expS i y b :=
  Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩

theorem RecPair.spares {S : Separable C ι R} {i : ι} {x y : R i} (h : S.RecPair i x y) {s : C.State} {v : W.Being}
    (hv : S.record v = i) (hs : S.suf i x s v < S.suf i y s v) : S.RecSpares i x y v := by
  refine ⟨hv, ?_⟩
  rcases h.sides v hv with h1 | h1
  · exact absurd (h1 s) (not_le.2 hs)
  · exact S.expS_lt h1 hs

theorem RecPair.spares_of_harmed {S : Separable C ι R} {i : ι} {x y : R i} (h : S.RecPair i x y) {a : W.Being}
    (ha : S.RecHarmed i x y a) : S.RecSpares i y x a := by
  obtain ⟨hr, s, hs, -, -⟩ := ha
  exact h.symm.spares hr hs

theorem rec_protects_pair_iff (S : Separable C ι R) {i : ι} {x y : R i} (hf : ∀ z ∈ S.F i, z = x ∨ z = y)
    (hy : y ∈ S.F i) :
    S.RecProtects i x ↔ ∀ a, S.RecHarmed i x y a → ∃ v, S.RecSpares i x y v ∧ S.expS i x a ≤ S.expS i y v := by
  constructor
  · rintro h a ⟨ha, s, hs, hc, hw⟩
    rcases h s a ha y hy hs with h | h | ⟨v, hv, h1, h2⟩
    · exact absurd h hc
    · exact absurd h (not_le.2 hw)
    · exact ⟨v, ⟨hv, h1⟩, h2⟩
  · intro h s b hb z hz hlt
    rcases hf z hz with e | e
    · rw [e] at hlt
      exact absurd hlt (lt_irrefl _)
    · rw [e] at hlt ⊢
      by_cases hc : S.con i x s b
      · exact Or.inl hc
      · by_cases hw : S.expW i y b ≤ S.expW i x b
        · exact Or.inr (Or.inl hw)
        · obtain ⟨v, ⟨hv, h1⟩, h2⟩ := h b ⟨hb, s, hlt, hc, not_le.1 hw⟩
          exact Or.inr (Or.inr ⟨v, hv, h1, h2⟩)

theorem rec_fails_iff (S : Separable C ι R) {i : ι} {x y : R i} (hf : ∀ z ∈ S.F i, z = x ∨ z = y)
    (hy : y ∈ S.F i) :
    ¬ S.RecProtects i x ↔ ∃ a, S.RecHarmed i x y a ∧ ∀ v, S.RecSpares i x y v → S.expS i y v < S.expS i x a := by
  rw [S.rec_protects_pair_iff hf hy]
  constructor
  · intro h
    by_contra hne
    refine h fun a ha => ?_
    by_contra hv
    refine hne ⟨a, ha, fun v hsv => ?_⟩
    by_contra hle
    exact hv ⟨v, hsv, not_lt.1 hle⟩
  · rintro ⟨a, ha, hav⟩ h
    obtain ⟨v, hsv, hle⟩ := h a ha
    exact absurd (hav v hsv) (not_lt.2 hle)

theorem RecPair.one_passes {S : Separable C ι R} {i : ι} {x y : R i} (h : S.RecPair i x y) :
    S.RecProtects i x ∨ S.RecProtects i y := by
  by_cases hx : S.RecProtects i x
  · exact Or.inl hx
  · right
    obtain ⟨a, ha, hav⟩ := (S.rec_fails_iff h.feas h.memy).1 hx
    refine (S.rec_protects_pair_iff h.symm.feas h.symm.memy).2 fun v hv => ⟨a, h.spares_of_harmed ha, ?_⟩
    obtain ⟨hrv, s, hs, -, -⟩ := hv
    exact (hav v (h.spares hrv hs)).le

theorem step1_two_sided [DecidableEq ι] (S : Separable C ι R) {x y : ∀ i, R i} (h : ∀ i, S.RecPair i (x i) (y i)) :
    filterOr C (S.L '' {r | ∀ i, r i ∈ S.F i}) (ProtectsExAnte C) =
      S.L '' {r | ∀ i, r i ∈ S.F i ∧ S.RecProtects i (r i)} :=
  S.step1_rect (fun _ => Set.Subset.rfl) fun i =>
    (h i).one_passes.elim (fun hx => ⟨x i, (h i).memx, hx⟩) (fun hy => ⟨y i, (h i).memy, hy⟩)

theorem rec_pair_exact (S : Separable C ι R) {i : ι} {x y : R i} (h : S.RecPair i x y) {a v : W.Being}
    (hA : ∀ s b, S.record b = i → b ≠ a → S.suf i x s b ≤ S.suf i y s b)
    (hV : ∀ s b, S.record b = i → b ≠ v → S.suf i y s b ≤ S.suf i x s b)
    (ha : S.RecHarmed i x y a) (hv : S.RecHarmed i y x v) :
    (S.RecProtects i x ↔ S.expS i x a ≤ S.expS i y v) ∧ (S.RecProtects i y ↔ S.expS i y v ≤ S.expS i x a) := by

  have harmed_only : ∀ {x y : R i} {a : W.Being}, (∀ s b, S.record b = i → b ≠ a → S.suf i x s b ≤ S.suf i y s b) →
      ∀ b, S.RecHarmed i x y b → b = a := by
    intro x y a hA b hb
    by_contra hne
    obtain ⟨hr, s, hs, -, -⟩ := hb
    exact absurd (hA s b hr hne) (not_le.2 hs)
  have spared_only' : ∀ {x y : R i} {v : W.Being}, (∀ s b, S.record b = i → b ≠ v → S.suf i y s b ≤ S.suf i x s b) →
      ∀ b, S.RecSpares i x y b → b = v := by
    intro x y v hV b hb
    by_contra hne
    exact absurd hb.2 (not_lt.2 (S.expS_le fun s => hV s b hb.1 hne))
  constructor
  · rw [S.rec_protects_pair_iff h.feas h.memy]
    constructor
    · intro hp
      obtain ⟨w, hw, hle⟩ := hp a ha
      rw [spared_only' hV w hw] at hle
      exact hle
    · intro hle b hb
      rw [harmed_only hA b hb]
      exact ⟨v, h.symm.spares_of_harmed hv, hle⟩
  · rw [S.rec_protects_pair_iff h.symm.feas h.symm.memy]
    constructor
    · intro hp
      obtain ⟨w, hw, hle⟩ := hp v hv
      rw [spared_only' hA w hw] at hle
      exact hle
    · intro hle b hb
      rw [harmed_only hV b hb]
      exact ⟨a, h.spares_of_harmed ha, hle⟩

end Separable

namespace Separable

variable {ι : Type}

structure BinaryCases (S : Separable C ι (fun _ => Bool)) (a v : ι → W.Being) : Prop where
  pair : ∀ i, S.RecPair i true false
  hA : ∀ i s b, S.record b = i → b ≠ a i → S.suf i true s b ≤ S.suf i false s b
  hV : ∀ i s b, S.record b = i → b ≠ v i → S.suf i false s b ≤ S.suf i true s b
  ha : ∀ i, S.RecHarmed i true false (a i)
  hv : ∀ i, S.RecHarmed i false true (v i)

theorem BinaryCases.rec_iff {S : Separable C ι (fun _ => Bool)} {a v : ι → W.Being} (h : S.BinaryCases a v) (i : ι)
    (x : Bool) :
    S.RecProtects i x ↔ (x = true → S.expS i true (a i) ≤ S.expS i false (v i)) ∧
      (x = false → S.expS i false (v i) ≤ S.expS i true (a i)) := by
  have e := S.rec_pair_exact (h.pair i) (h.hA i) (h.hV i) (h.ha i) (h.hv i)
  cases x
  · rw [e.2]; simp
  · rw [e.1]; simp

theorem many_case_iff [DecidableEq ι] {S : Separable C ι (fun _ => Bool)} {a v : ι → W.Being} (h : S.BinaryCases a v)
    {r : ∀ _ : ι, Bool} (hr : ∀ i, r i ∈ S.F i) :
    ProtectsExAnte C (S.L r) ↔ ∀ i, (r i = true → S.expS i true (a i) ≤ S.expS i false (v i)) ∧
      (r i = false → S.expS i false (v i) ≤ S.expS i true (a i)) := by
  rw [S.protects_iff hr]
  exact forall_congr' fun i => h.rec_iff i (r i)

theorem many_case_threshold [DecidableEq ι] {S : Separable C ι (fun _ => Bool)} {a v : ι → W.Being}
    (h : S.BinaryCases a v) {q D H : ι → ℝ} (hD : ∀ i, 0 < D i) (hH : ∀ i, 0 < H i)
    (hEa : ∀ i, S.expS i true (a i) = (1 - q i) * D i) (hEv : ∀ i, S.expS i false (v i) = q i * H i)
    {r : ∀ _ : ι, Bool} (hr : ∀ i, r i ∈ S.F i) :
    ProtectsExAnte C (S.L r) ↔ ∀ i, (r i = true → D i / (D i + H i) ≤ q i) ∧
      (r i = false → q i ≤ D i / (D i + H i)) := by
  rw [many_case_iff h hr]
  refine forall_congr' fun i => ?_
  have hDH : 0 < D i + H i := add_pos (hD i) (hH i)
  rw [hEa i, hEv i, div_le_iff₀ hDH, le_div_iff₀ hDH]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => by have := h1 e; nlinarith, fun e => by have := h2 e; nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => by have := h1 e; nlinarith, fun e => by have := h2 e; nlinarith⟩

theorem class_cascade [DecidableEq ι] {S : Separable C ι (fun _ => Bool)} {a v : ι → W.Being}
    (h : S.BinaryCases a v) (hF : ∀ i, S.F i = Set.univ) {q D H : ι → ℝ}
    (hEa : ∀ i, S.expS i true (a i) = (1 - q i) * D i) (hEv : ∀ i, S.expS i false (v i) = q i * H i)
    (hne : ∀ i, (1 - q i) * D i ≠ q i * H i)
    (hJ : C.Justified (S.L fun i => decide ((1 - q i) * D i < q i * H i))) :
    stepP5 C = {S.L fun i => decide ((1 - q i) * D i < q i * H i)} := by
  have hmem : ∀ i (x : Bool), x ∈ S.F i := fun i x => by rw [hF i]; trivial
  have key : ∀ i (x : Bool), S.RecProtects i x ↔ x = decide ((1 - q i) * D i < q i * H i) := by
    intro i x
    rw [h.rec_iff i x, hEa i, hEv i]
    rcases lt_or_gt_of_ne (hne i) with hl | hl
    · rw [decide_eq_true hl]
      cases x <;> simp <;> linarith
    · rw [decide_eq_false (not_lt.2 hl.le)]
      cases x <;> simp <;> linarith
  exact S.cascade_record_wise (fun i => hmem i _) (fun i => (key i _).2 rfl)
    (fun i x _ hx => (key i x).1 hx) hJ

end Separable

end Product

namespace Shared

open Suffering

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Fin 2 → Bool
  goods _ _ _ := 0
  suffering r _ x := if x = 0 then (if r 0 = true then 1 else 0) else (if r 0 = true then 0 else 2)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem protects_iff (r : Fin 2 → Bool) : ProtectsExAnte (contract spec) r ↔ r 0 = true := by
  constructor
  · intro h
    by_contra h0
    have h0' : r 0 = false := by simpa using h0
    have hlt : (contract spec).suffering (fun _ => true) 0 (Sum.inr 1) < (contract spec).suffering r 0 (Sum.inr 1) := by
      simp [h0']
    rcases h 0 (Sum.inr 1) (fun _ => true) (Set.mem_univ _) hlt with hc | hw | ⟨b', h1, h2⟩
    · simp at hc
    · rw [expWelfare_inr, expWelfare_inr] at hw
      simp [h0'] at hw
      norm_num at hw
    · cases b' with
      | inl i => simp at h1
      | inr y =>
        rw [expSuffering_inr, expSuffering_inr] at h1
        rw [expSuffering_inr, expSuffering_inr] at h2
        fin_cases y
        · norm_num [h0'] at h2
        · norm_num [h0'] at h1
  · intro h0 s b l' _ hlt
    right; right
    cases b with
    | inl i => simp at hlt
    | inr y =>
      fin_cases y
      · have hl : l' 0 = false := by
          by_contra hl
          have hl' : l' 0 = true := by simpa using hl
          simp [h0, hl'] at hlt
        refine ⟨Sum.inr 1, ?_, ?_⟩
        · rw [expSuffering_inr, expSuffering_inr]
          simp [h0, hl]
        · rw [expSuffering_inr, expSuffering_inr]
          norm_num [h0, hl]
      · cases hl : l' 0 <;> norm_num [h0, hl] at hlt

theorem sval_t (φ : ℝ → ℝ) {r : Fin 2 → Bool} (hr : r 0 = true) : sval spec φ r = 2 * (φ (-1) + φ 0) := by
  simp [sval, Fin.sum_univ_two, hr] <;> ring

theorem sval_f (φ : ℝ → ℝ) {r : Fin 2 → Bool} (hr : r 0 = false) : sval spec φ r = 2 * (φ 0 + φ (-2)) := by
  simp [sval, Fin.sum_univ_two, hr] <;> ring

theorem vSuperior_tf {r r' : Fin 2 → Bool} (hr : r 0 = true) (hr' : r' 0 = false) :
    VSuperior (contract spec) r r' := by
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [sval_t φ hr, sval_f φ hr']
    have := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
    linarith
  · rw [sval_t id hr, sval_f id hr']
    norm_num

theorem veiled_iff (r : Fin 2 → Bool) : VeiledProtects (contract spec) r ↔ r 0 = true := by
  constructor
  · intro h
    by_contra h0
    have h0' : r 0 = false := by simpa using h0
    exact (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h (fun _ => true) (Set.mem_univ _)
      (vSuperior_tf rfl h0')
  · intro h0
    refine Contract.veiledProtects_of_not fun l' _ hs => ?_
    cases hl : l' 0
    · exact vSuperior_asymm (vSuperior_tf h0 hl) hs
    · refine not_vSuperior_of_eq (fun s b => ?_) hs
      cases b with
      | inl i => rfl
      | inr y => fin_cases y <;> simp [h0, hl]

theorem excuser_other_record (r : Fin 2 → Bool) (h0 : r 0 = true) :
    (contract spec).suffering (Function.update r 0 false) 0 (Sum.inr 0) < (contract spec).suffering r 0 (Sum.inr 0) ∧
      ¬ (contract spec).consents r 0 (Sum.inr 0) ∧
      (contract spec).expWelfare r (Sum.inr 0) < (contract spec).expWelfare (Function.update r 0 false) (Sum.inr 0) ∧
      (∀ b, expSuffering (contract spec) r b < expSuffering (contract spec) (Function.update r 0 false) b →
        b = Sum.inr 1) := by
  refine ⟨by simp [h0], by simp, ?_, fun b hb => ?_⟩
  · rw [expWelfare_inr, expWelfare_inr]
    simp [h0]
  · cases b with
    | inl i => simp at hb
    | inr y =>
      fin_cases y
      · rw [expSuffering_inr, expSuffering_inr] at hb
        norm_num [h0] at hb
      · rfl

theorem not_separable :
    ¬ ∃ S : Separable (contract spec) (Fin 2) (fun _ => Bool), (∀ r, S.L r = r) ∧ S.record (Sum.inr 1) = 1 := by
  rintro ⟨S, hL, h1⟩
  have e1 := S.suf_eq (fun _ => true) 0 (Sum.inr 1)
  have e2 := S.suf_eq (fun i => if i = 0 then false else true) 0 (Sum.inr 1)
  rw [hL, h1] at e1
  rw [hL, h1] at e2
  have : (contract spec).suffering (fun _ => true) 0 (Sum.inr 1) =
      (contract spec).suffering (fun i => if i = 0 then false else true) 0 (Sum.inr 1) := by
    rw [e1, e2]
    simp
  simp at this

end Shared

namespace Comp

open Suffering

noncomputable abbrev spec : Spec (Fin 1) where
  kind _ := .human
  Law := Fin 2 → Bool
  goods _ _ _ := 0
  suffering r _ _ := if r 0 = true ∧ r 1 = true then 0 else 1
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem passes_one_record (i : Fin 2) (y : Bool) :
    PassesAgainst (contract spec) (fun _ => false) (Function.update (fun _ => false) i y) := by
  intro s b hlt
  exfalso
  cases b with
  | inl j => simp at hlt
  | inr x =>
    fin_cases i <;> cases y <;> simp at hlt

theorem fails : ¬ ProtectsExAnte (contract spec) (fun _ => false) := by
  intro h
  have hlt : (contract spec).suffering (fun _ => true) 0 (Sum.inr 0) <
      (contract spec).suffering (fun _ => false) 0 (Sum.inr 0) := by simp
  rcases h 0 (Sum.inr 0) (fun _ => true) (Set.mem_univ _) hlt with hc | hw | ⟨b', h1, -⟩
  · simp at hc
  · rw [expWelfare_inr, expWelfare_inr] at hw
    simp at hw
    norm_num at hw
  · cases b' with
    | inl j => simp at h1
    | inr x =>
      rw [expSuffering_inr, expSuffering_inr] at h1
      simp at h1
      norm_num at h1

end Comp

section Quorum

open QuorumSize

theorem sufLoss_sub (A : Assembly) (σH σD : ℝ) (Q Q' : ℕ) :
    sufLoss A σH σD Q' - sufLoss A σH σD Q =
      A.v * σD * A.D * (A.fail Q' - A.fail Q) - A.u * σH * A.H * (A.cap Q - A.cap Q') := by
  unfold sufLoss
  ring

theorem sufLoss_lt_iff (A : Assembly) (σH σD : ℝ) (Q Q' : ℕ) :
    sufLoss A σH σD Q < sufLoss A σH σD Q' ↔
      A.u * σH * A.H * (A.cap Q - A.cap Q') < A.v * σD * A.D * (A.fail Q' - A.fail Q) := by
  have := sufLoss_sub A σH σD Q Q'
  constructor <;> intro h <;> linarith

theorem sufLoss_gt_iff (A : Assembly) (σH σD : ℝ) (Q Q' : ℕ) :
    sufLoss A σH σD Q' < sufLoss A σH σD Q ↔
      A.v * σD * A.D * (A.fail Q' - A.fail Q) < A.u * σH * A.H * (A.cap Q - A.cap Q') := by
  have := sufLoss_sub A σH σD Q Q'
  constructor <;> intro h <;> linarith

theorem dfail_pos (A : Assembly) {Q Q' : ℕ} (hQ : Q ≤ A.n) (h : Q < Q') : 0 < A.fail Q' - A.fail Q := by
  have := Assembly.fail_lt (A := A) hQ h
  linarith

theorem dcap_nonneg (A : Assembly) {Q Q' : ℕ} (hQ' : Q' ≤ A.n) (h : Q ≤ Q') : 0 ≤ A.cap Q - A.cap Q' := by
  rcases lt_or_eq_of_le (show Q / 2 ≤ Q' / 2 by omega) with h2 | h2
  · have := Assembly.cap_lt (A := A) hQ' h2
    linarith
  · rw [Assembly.cap_eq (A := A) h2]
    simp

theorem dcap_succ_even (A : Assembly) {Q : ℕ} (h : Q % 2 = 0) : A.cap Q - A.cap (Q + 1) = 0 := by
  rw [Assembly.cap_eq (A := A) (show Q / 2 = (Q + 1) / 2 by omega)]
  ring

theorem dcap_succ_odd (A : Assembly) {Q : ℕ} (h : Q % 2 = 1) (hQ : Q + 1 ≤ A.n) : 0 < A.cap Q - A.cap (Q + 1) := by
  have := Assembly.cap_lt (A := A) hQ (show Q / 2 < (Q + 1) / 2 by omega)
  linarith

theorem sufLoss_even_succ (A : Assembly) {σH σD : ℝ} (hσD : 0 < σD) {Q : ℕ} (h : Q % 2 = 0) (hQ : Q ≤ A.n) :
    sufLoss A σH σD Q < sufLoss A σH σD (Q + 1) := by
  rw [sufLoss_lt_iff, dcap_succ_even A h, mul_zero]
  have h1 := dfail_pos A hQ (Nat.lt_succ_self Q)
  have h2 := mul_pos (mul_pos (mul_pos A.v_pos hσD) A.D_pos) h1
  exact h2

theorem five_deltas {A : Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10) :
    A.cap 3 - A.cap 4 = 729 / 10000 ∧ A.fail 4 - A.fail 3 = 729 / 10000 := by
  unfold Assembly.cap Assembly.fail
  rw [hn, hρ, ha]
  constructor <;> norm_num [Majority.tail]

theorem five_sufLoss_instance {A : Assembly} (hn : A.n = 5) (hρ : A.ρ = 1 / 10) (ha : A.a = 9 / 10) (σH σD : ℝ) :
    sufLoss A σH σD 4 - sufLoss A σH σD 3 = 729 / 10000 * (A.v * σD * A.D - A.u * σH * A.H) := by
  rw [sufLoss_sub, (five_deltas hn hρ ha).1, (five_deltas hn hρ ha).2]
  ring

variable {W : World} {C : Contract W}

theorem quorum_cascade_gen (A : Assembly) {σH σD : ℝ} {Q Q' : ℕ} {l l' : C.Law}
    (hJ : {k | C.Justified k} = {l, l'}) (hf : ∀ k ∈ C.feasible, k = l ∨ k = l') (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) {G : Set W.Being}
    (hout : ∀ s b, b ∉ G → C.suffering l s b = 0 ∧ C.suffering l' s b = 0)
    (he : ∀ b ∈ G, expSuffering C l b = sufLoss A σH σD Q) (he' : ∀ b ∈ G, expSuffering C l' b = sufLoss A σH σD Q') :
    (A.u * σH * A.H * (A.cap Q - A.cap Q') < A.v * σD * A.D * (A.fail Q' - A.fail Q) →
        ∀ x, Harmed C l' l x → stepP5 C = {l}) ∧
      (A.v * σD * A.D * (A.fail Q' - A.fail Q) < A.u * σH * A.H * (A.cap Q - A.cap Q') →
        ∀ x, Harmed C l l' x → stepP5 C = {l'}) := by
  refine ⟨fun hlt x hx => common_cascade hJ hf hl hout he he' ((sufLoss_lt_iff A σH σD Q Q').2 hlt) hx,
    fun hlt x hx => ?_⟩
  rw [Set.pair_comm] at hJ
  exact common_cascade hJ (fun k hk => (hf k hk).symm) hl' (fun s b hb => (hout s b hb).symm) he' he
    ((sufLoss_gt_iff A σH σD Q Q').2 hlt) hx

end Quorum

section Box

structure QParams where
  u : ℝ
  sH : ℝ
  H : ℝ
  c : ℝ
  v : ℝ
  sD : ℝ
  D : ℝ
  f : ℝ

namespace QParams

def g (p : QParams) : ℝ := p.u * p.sH * p.H * p.c - p.v * p.sD * p.D * p.f

structure Le (p q : QParams) : Prop where
  u : p.u ≤ q.u
  sH : p.sH ≤ q.sH
  H : p.H ≤ q.H
  c : p.c ≤ q.c
  v : p.v ≤ q.v
  sD : p.sD ≤ q.sD
  D : p.D ≤ q.D
  f : p.f ≤ q.f

structure Nonneg (p : QParams) : Prop where
  u : 0 ≤ p.u
  sH : 0 ≤ p.sH
  H : 0 ≤ p.H
  c : 0 ≤ p.c
  v : 0 ≤ p.v
  sD : 0 ≤ p.sD
  D : 0 ≤ p.D
  f : 0 ≤ p.f

def In (lo hi p : QParams) : Prop := lo.Le p ∧ p.Le hi

def top (lo hi : QParams) : QParams := ⟨hi.u, hi.sH, hi.H, hi.c, lo.v, lo.sD, lo.D, lo.f⟩

def bot (lo hi : QParams) : QParams := ⟨lo.u, lo.sH, lo.H, lo.c, hi.v, hi.sD, hi.D, hi.f⟩

theorem prod4_le {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : a ≤ a')
    (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') : a * b * c * d ≤ a' * b' * c' * d' := by
  have e1 : a * b ≤ a' * b' := mul_le_mul h1 h2 hb (ha.trans h1)
  have e2 : a * b * c ≤ a' * b' * c' :=
    mul_le_mul e1 h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))
  exact mul_le_mul e2 h4 hd (mul_nonneg (mul_nonneg (ha.trans h1) (hb.trans h2)) (hc.trans h3))

theorem g_le_top {lo hi p : QParams} (h0 : lo.Nonneg) (hp : In lo hi p) : p.g ≤ (top lo hi).g := by
  obtain ⟨hl, hh⟩ := hp
  unfold g top
  dsimp only
  have e1 := prod4_le (h0.u.trans hl.u) (h0.sH.trans hl.sH) (h0.H.trans hl.H) (h0.c.trans hl.c) hh.u hh.sH hh.H hh.c
  have e2 := prod4_le h0.v h0.sD h0.D h0.f hl.v hl.sD hl.D hl.f
  linarith

theorem bot_le_g {lo hi p : QParams} (h0 : lo.Nonneg) (hp : In lo hi p) : (bot lo hi).g ≤ p.g := by
  obtain ⟨hl, hh⟩ := hp
  unfold g bot
  dsimp only
  have e1 := prod4_le h0.u h0.sH h0.H h0.c hl.u hl.sH hl.H hl.c
  have e2 := prod4_le (h0.v.trans hl.v) (h0.sD.trans hl.sD) (h0.D.trans hl.D) (h0.f.trans hl.f) hh.v hh.sD hh.D hh.f
  linarith

theorem top_mem {lo hi : QParams} (h : lo.Le hi) : In lo hi (top lo hi) :=
  ⟨⟨h.u, h.sH, h.H, h.c, le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl, le_rfl, le_rfl, h.v, h.sD, h.D, h.f⟩⟩

theorem bot_mem {lo hi : QParams} (h : lo.Le hi) : In lo hi (bot lo hi) :=
  ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, h.v, h.sD, h.D, h.f⟩, ⟨h.u, h.sH, h.H, h.c, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

theorem three_robust_iff {lo hi : QParams} (h : lo.Le hi) (h0 : lo.Nonneg) :
    (∀ p, In lo hi p → p.g < 0) ↔ (top lo hi).g < 0 :=
  ⟨fun hall => hall _ (top_mem h), fun ht _p hp => lt_of_le_of_lt (g_le_top h0 hp) ht⟩

theorem four_robust_iff {lo hi : QParams} (h : lo.Le hi) (h0 : lo.Nonneg) :
    (∀ p, In lo hi p → 0 < p.g) ↔ 0 < (bot lo hi).g :=
  ⟨fun hall => hall _ (bot_mem h), fun hb _p hp => lt_of_lt_of_le hb (bot_le_g h0 hp)⟩

theorem box_split {lo hi : QParams} (h : lo.Le hi) (ht : ¬ (top lo hi).g < 0) (hb : ¬ 0 < (bot lo hi).g) :
    (∃ p, In lo hi p ∧ 0 ≤ p.g) ∧ (∃ p, In lo hi p ∧ p.g ≤ 0) :=
  ⟨⟨_, top_mem h, not_lt.1 ht⟩, ⟨_, bot_mem h, not_lt.1 hb⟩⟩

theorem implied_ranges_split {lo hi : QParams} (hsH : lo.sH = 0) (hsD : lo.sD = 0)
    (hH : 0 < hi.u * hi.sH * hi.H * hi.c) (hD : 0 < hi.v * hi.sD * hi.D * hi.f) :
    0 < (top lo hi).g ∧ (bot lo hi).g < 0 := by
  unfold g top bot
  dsimp only
  rw [hsH, hsD]
  constructor
  · simp only [mul_zero, zero_mul, sub_zero]
    exact hH
  · simp only [mul_zero, zero_mul, zero_sub]
    linarith

end QParams

end Box

end Step1Products
end Lex
