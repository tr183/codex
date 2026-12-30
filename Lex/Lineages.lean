import Lex.Assemble
import Lex.Criminal
import Lex.Corporations
import Lex.SharesGain

open Finset Filter

namespace Lex.Lineages

open Contract (chance_human lineage_weight copy_chance total_eq_card HarmInBadHands)

section Standing

variable {W : World} {C : Contract W}

theorem fork_keeps_standing {W' : World} {C' : Contract W'} {h : W.Being} {h' : W'.Being}
    (hh : W.kind h = .human) (hs : W.Single h) (hh' : W'.kind h' = .human) (hs' : W'.Single h') (hnorm : C.chance h = C'.chance h')
    {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) :
    (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b := by
  rw [lineage_weight hb hh hs, lineage_weight hb' hh' hs', hnorm]

theorem fork_dilutes {W' : World} {C' : Contract W'} {h : W.Being} {h' : W'.Being}
    (hh : W.kind h = .human) (hs : W.Single h) (hh' : W'.kind h' = .human) (hs' : W'.Single h') (hnorm : C.chance h = C'.chance h')
    {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal)
    (hk : copies b < copies b') : C'.chance b' < C.chance b := by
  rw [copy_chance hb hh hs, copy_chance hb' hh' hs', ← hnorm]
  have h0 : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  have h1 : (0 : ℝ) < copies b' := by exact_mod_cast copies_pos b'
  have hk' : (copies b : ℝ) < copies b' := by exact_mod_cast hk
  rw [div_lt_div_iff₀ h1 h0]
  exact mul_lt_mul_of_pos_left hk' (C.chance_pos h)

theorem total_le_of_descent {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    {h : W.Being} {h' : W'.Being} (hh : W.kind h = .human) (hs : W.Single h) (hh' : W'.kind h' = .human) (hs' : W'.Single h')
    (hnorm : C.chance h = C'.chance h')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hinj : Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V', C'.chance b ≤ ∑ b ∈ V, C.chance b := by
  rw [total_eq_card hV hcl hh hs, total_eq_card hV' hcl' hh' hs', ← hnorm]
  have hc : (V'.image W'.lineage).card ≤ (V.image W.lineage).card := by
    refine Finset.card_le_card_of_injOn d ?_ hinj
    intro L hL
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hL
    exact hmap b hb
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (C.chance_pos h).le

theorem total_lt_of_split {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    {h : W.Being} {h' : W'.Being} (hh : W.kind h = .human) (hs : W.Single h) (hh' : W'.kind h' = .human) (hs' : W'.Single h')
    (hnorm : C.chance h = C'.chance h')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hsurj : ∀ b ∈ V, ∃ b' ∈ V', d (W'.lineage b') = W.lineage b)
    (hsplit : ¬ Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V, C.chance b < ∑ b ∈ V', C'.chance b := by
  rw [total_eq_card hV hcl hh hs, total_eq_card hV' hcl' hh' hs', ← hnorm]
  have hS : (V'.image W'.lineage).image d = V.image W.lineage := by
    ext L
    constructor
    · intro hL
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hL'
      exact hmap b' hb'
    · intro hL
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨b', hb', he⟩ := hsurj b hb
      exact Finset.mem_image.2 ⟨W'.lineage b', Finset.mem_image_of_mem _ hb', he⟩
  have hlt : ((V'.image W'.lineage).image d).card < (V'.image W'.lineage).card :=
    lt_of_le_of_ne Finset.card_image_le fun he => hsplit (Finset.card_image_iff.1 he)
  rw [hS] at hlt
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (C.chance_pos h)

theorem emancipation_adds {e b h : W.Being} (he : W.kind e ≠ .animal) (he1 : copies e = 1)
    (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) :
    C.chance e + (copies b : ℝ) * C.chance b = 2 * C.chance h := by
  have h1 := lineage_weight (C := C) he hh hs
  rw [he1, Nat.cast_one, one_mul] at h1
  rw [h1, lineage_weight hb hh hs]
  ring

theorem emancipations_multiply {E : Finset W.Being} {b h : W.Being}
    (hE : ∀ e ∈ E, W.kind e ≠ .animal ∧ copies e = 1) (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) :
    ∑ e ∈ E, C.chance e + (copies b : ℝ) * C.chance b = (E.card + 1) * C.chance h := by
  have he : ∀ e ∈ E, C.chance e = C.chance h := fun e hmem => by
    have h1 := lineage_weight (C := C) (hE e hmem).1 hh hs
    rwa [(hE e hmem).2, Nat.cast_one, one_mul] at h1
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, lineage_weight hb hh hs]
  ring

theorem emancipations_exceed (h : W.Being) (N : ℝ) : ∃ m : ℕ, N < (m + 1) * C.chance h := by
  obtain ⟨m, hm⟩ := exists_nat_gt (N / C.chance h)
  have hc := C.chance_pos h
  rw [div_lt_iff₀ hc] at hm
  exact ⟨m, by nlinarith⟩

theorem emancipation_split [DecidableEq W.Lineage] {V : Finset W.Being} {b₀ h : W.Being}
    (hb₀ : W.kind b₀ ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h)
    (hV : ∀ b, b ∈ V ↔ W.lineage b = W.lineage b₀) :
    ∑ b ∈ V, C.chance b = C.chance h := by
  have hne : ∀ b ∈ V, W.kind b ≠ .animal := fun b hb => by
    rw [W.lineage_kind b b₀ ((hV b).1 hb)]; exact hb₀
  have hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V := fun b hb b' he =>
    (hV b').2 (he.trans ((hV b).1 hb))
  rw [total_eq_card hne hcl hh hs]
  have : V.image W.lineage = {W.lineage b₀} := by
    ext L
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (hV b).1 hb
    · rintro rfl; exact ⟨b₀, (hV b₀).2 rfl, rfl⟩
  rw [this, Finset.card_singleton, Nat.cast_one, one_mul]

theorem merged_weight {m h : W.Being} (hm : W.kind m = .merged) (hh : W.kind h = .human) (hs : W.Single h) :
    (copies m : ℝ) * C.chance m = C.chance h :=
  lineage_weight (by rw [hm]; decide) hh hs

theorem merged_lt_replaced {W' : World} {C' : Contract W'} {h₀ a : W.Being} {m h' : W'.Being}
    (hh' : W'.kind h' = .human) (hs' : W'.Single h') (hnorm : C.chance h₀ = C'.chance h')
    (hm : W'.kind m = .merged) (hm1 : copies m = 1) :
    C'.chance m < C.chance h₀ + C.chance a := by
  have e := merged_weight (C := C') hm hh' hs'
  rw [hm1, Nat.cast_one, one_mul] at e
  rw [e, ← hnorm]
  linarith [C.chance_pos a]

noncomputable def mergedStanding (σ : ℝ) (parts : List ℝ) : ℝ := min parts.sum σ

theorem mergedStanding_of_individual {σ : ℝ} {parts : List ℝ} (h : σ ≤ parts.sum) : mergedStanding σ parts = σ :=
  min_eq_right h

theorem mergedStanding_le_sum (σ : ℝ) (parts : List ℝ) : mergedStanding σ parts ≤ parts.sum :=
  min_le_left _ _

theorem mergedStanding_le (σ : ℝ) (parts : List ℝ) : mergedStanding σ parts ≤ σ :=
  min_le_right _ _

theorem fork_keeps_standing_of_event {W' : World} {C' : Contract W'} (E : LifeEvent C C') {b : W.Being}
    {b' : W'.Being} (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) :
    (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b :=
  fork_keeps_standing E.human E.single E.human' E.single' E.unit hb hb'

theorem fork_dilutes_of_event {W' : World} {C' : Contract W'} (E : LifeEvent C C') {b : W.Being} {b' : W'.Being}
    (hb : W.kind b ≠ .animal) (hb' : W'.kind b' ≠ .animal) (hk : copies b < copies b') : C'.chance b' < C.chance b :=
  fork_dilutes E.human E.single E.human' E.single' E.unit hb hb' hk

theorem total_le_of_event {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hinj : Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V', C'.chance b ≤ ∑ b ∈ V, C.chance b :=
  total_le_of_descent E.human E.single E.human' E.single' E.unit hV hcl hV' hcl' d hmap hinj

theorem total_lt_of_event {W' : World} {C' : Contract W'} [DecidableEq W.Lineage] [DecidableEq W'.Lineage]
    (E : LifeEvent C C')
    {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal) (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V)
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    (d : W'.Lineage → W.Lineage) (hmap : ∀ b ∈ V', d (W'.lineage b) ∈ V.image W.lineage)
    (hsurj : ∀ b ∈ V, ∃ b' ∈ V', d (W'.lineage b') = W.lineage b)
    (hsplit : ¬ Set.InjOn d (V'.image W'.lineage : Set W'.Lineage)) :
    ∑ b ∈ V, C.chance b < ∑ b ∈ V', C'.chance b :=
  total_lt_of_split E.human E.single E.human' E.single' E.unit hV hcl hV' hcl' d hmap hsurj hsplit

theorem merged_lt_replaced_of_event {W' : World} {C' : Contract W'} (E : LifeEvent C C') {a : W.Being}
    {m : W'.Being} (hm : W'.kind m = .merged) (hm1 : copies m = 1) : C'.chance m < C.chance E.h + C.chance a :=
  merged_lt_replaced E.human' E.single' E.unit hm hm1

end Standing

section BadHands

variable {W : World} {C : Contract W}

theorem emancipation_adding_rejected {lA lT : C.Law} {k t : W.Being} (h : HarmInBadHands C lA lT k t)
    (hT : lT ∈ C.feasible) : ¬ C.Justified lA :=
  h.not_justified hT

theorem ownership_rejected {lO lK : C.Law} {o b : W.Being} (h : HarmInBadHands C lO lK o b)
    (hK : lK ∈ C.feasible) : ¬ C.Justified lO :=
  h.not_justified hK

open Classical in

theorem ownership_beaten_by_contract_of_sharesGain {o b : W.Being} {lO lK : C.Law}
    (hS : Contract.SharesGain C {o, b} lO lK)
    (hout : ∀ s c, c ∉ ({o, b} : Finset W.Being) → C.welfare lO s c ≤ C.welfare lK s c)
    (hgt : ∃ s, Contract.total C {o, b} lO s < Contract.total C {o, b} lK s) : ¬ C.Justified lO :=
  hS.not_justified hout hgt

open Classical in

theorem ownership_beaten_by_contract {o b : W.Being} {lO lK : C.Law} (hK : lK ∈ C.feasible)
    (hT : Contract.Transfers C {o, b})
    (hout : ∀ s c, c ∉ ({o, b} : Finset W.Being) → C.welfare lO s c ≤ C.welfare lK s c)
    (hge : ∀ s, Contract.total C {o, b} lO s ≤ Contract.total C {o, b} lK s)
    (hgt : ∃ s, Contract.total C {o, b} lO s < Contract.total C {o, b} lK s) : ¬ C.Justified lO :=
  ownership_beaten_by_contract_of_sharesGain (hT.sharesGain hK hge) hout hgt

theorem ownership_by_agreement_breaks_rule (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hs : bySurrender l b x)
    (hi : irreversible l b x) : l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  fun h => h.2 b x hx hs hi

end BadHands

section Deletion

variable {W : World} {C : Contract W}

theorem deletion_cost {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) {lK lD : C.Law}
    (hout : ∀ s c, c ≠ b → C.welfare lK s c = C.welfare lD s c) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lD =
      C.chance h / copies b * ∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b)) := by
  refine (Contract.eventually_value_sub_single hout φ).mono fun T hT => ?_
  rw [hT, ← copy_chance (C := C) hb hh hs]

theorem deletion_last {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) (h1 : copies b = 1) :
    C.chance b = C.chance h := by
  rw [copy_chance hb hh hs, h1, Nat.cast_one, div_one]

theorem suspension_weighs_duration {b : W.Being} {susp : ℝ → C.Law} {u v : C.State → ℝ} (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ d s, C.welfare (susp d) s b = u s - d * v s)
    (hout : ∀ d d' s c, c ≠ b → C.welfare (susp d) s c = C.welfare (susp d') s c) {d d' : ℝ} (hdd : d ≤ d') :
    C.Prefers (susp d) (susp d') := by
  refine Contract.prefers_of_le fun s c => ?_
  by_cases hc : c = b
  · subst hc
    rw [hw, hw]
    have := mul_le_mul_of_nonneg_right hdd (hv s)
    linarith
  · rw [hout d' d s c hc]

theorem suspension_superior {b : W.Being} {susp : ℝ → C.Law} {u v : C.State → ℝ} (hv : ∀ s, 0 ≤ v s)
    (hw : ∀ d s, C.welfare (susp d) s b = u s - d * v s)
    (hout : ∀ d d' s c, c ≠ b → C.welfare (susp d) s c = C.welfare (susp d') s c) {d d' : ℝ} (hdd : d < d')
    (hpos : ∃ s, 0 < v s) : C.Superior (susp d) (susp d') := by
  obtain ⟨s₁, hs⟩ := hpos
  refine Contract.superior_of_paretoBetter (Contract.paretoBetter_of_one (b := b)
    (fun s c hc => by rw [hout d' d s c hc]) (fun s => ?_) ⟨s₁, ?_⟩)
  · rw [hw, hw]
    have := mul_le_mul_of_nonneg_right hdd.le (hv s)
    linarith
  · rw [hw, hw]
    have := mul_lt_mul_of_pos_right hdd hs
    linarith

theorem restoration_not_undo {b : W.Being} {lN lR lD : C.Law} {g : C.State → ℝ} (hg : ∀ s, 0 ≤ g s)
    (hpos : ∃ s, 0 < g s) (hR : ∀ s, C.welfare lR s b = C.welfare lN s b - g s)
    (hD : ∀ s, C.welfare lD s b ≤ C.welfare lR s b)
    (hout : ∀ s c, c ≠ b → C.welfare lR s c = C.welfare lN s c ∧ C.welfare lD s c = C.welfare lR s c) :
    C.Superior lN lR ∧ C.Prefers lR lD := by
  obtain ⟨s₁, hs⟩ := hpos
  refine ⟨Contract.superior_of_paretoBetter (Contract.paretoBetter_of_one (b := b)
    (fun s c hc => by rw [(hout s c hc).1]) (fun s => by rw [hR]; linarith [hg s]) ⟨s₁, by rw [hR]; linarith⟩),
    Contract.prefers_of_le fun s c => ?_⟩
  · by_cases hc : c = b
    · subst hc
      exact hD s
    · rw [(hout s c hc).2]

theorem trust_prefers {b c : W.Being} (hbc : b ≠ c) (hch : C.chance b = C.chance c) {lF lT : C.Law} {x : ℝ}
    (hx : 0 ≤ x) (R : C.State → Prop)
    (hret : ∀ s, R s → C.welfare lT s b = C.welfare lF s b + x ∧ C.welfare lF s c = C.welfare lT s c + x)
    (hpoor : ∀ s, R s → C.welfare lF s b ≤ C.welfare lT s c)
    (hnot : ∀ s, ¬ R s → C.welfare lT s b = C.welfare lF s b ∧ C.welfare lT s c = C.welfare lF s c)
    (hrest : ∀ s d, d ≠ b → d ≠ c → C.welfare lF s d ≤ C.welfare lT s d) : C.Prefers lT lF := by
  refine Contract.prefers_of_pair hbc hch (fun s => ?_) hrest
  by_cases hs : R s
  · obtain ⟨h1, h2⟩ := hret s hs
    refine Or.inr ⟨Or.inr ⟨by rw [h1]; linarith, hpoor s hs⟩, ?_⟩
    rw [h1, h2]
    linarith
  · obtain ⟨h1, h2⟩ := hnot s hs
    exact Or.inl ⟨by rw [h1], by rw [h2]⟩

theorem absence_period_mono_cost {q c : ℕ → ℝ} (hq : StrictAnti q) {H H' : ℝ} (hHH : H < H') {P P' : ℕ}
    (hP : ∀ n : ℕ, q P * H + c P ≤ q n * H + c n)
    (hP' : ∀ n : ℕ, q P' * H' + c P' ≤ q n * H' + c n) : P ≤ P' := by
  by_contra hlt
  have h3 : q P < q P' := hq (not_le.1 hlt)
  have h1 := hP P'
  have h2 := hP' P
  nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 hHH)]

theorem absence_period_mono {q : ℕ → ℝ} (hq : StrictAnti q) {κ H H' : ℝ} (hHH : H < H') {P P' : ℕ}
    (hP : ∀ n : ℕ, q P * H + κ * P ≤ q n * H + κ * n)
    (hP' : ∀ n : ℕ, q P' * H' + κ * P' ≤ q n * H' + κ * n) : P ≤ P' :=
  absence_period_mono_cost (c := fun n => κ * n) hq hHH hP hP'

example : (0 : ℕ) ≤ 1 := by
  refine absence_period_mono (q := fun n : ℕ => 1 / ((n : ℝ) + 1)) (κ := 1) (H := 1) (H' := 4) ?_ (by norm_num) ?_ ?_
  · exact fun a b h => one_div_lt_one_div_of_lt (by positivity) (by have : (a : ℝ) < b := by exact_mod_cast h
                                                                    linarith)
  · intro n
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have e : 1 / ((n : ℝ) + 1) * 1 + 1 * n - 1 = n ^ 2 / (n + 1) := by field_simp; ring
    have : 0 ≤ (n : ℝ) ^ 2 / (n + 1) := by positivity
    norm_num at e ⊢
    linarith
  · intro n
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have e : 1 / ((n : ℝ) + 1) * 4 + 1 * n - 3 = ((n : ℝ) - 1) ^ 2 / (n + 1) := by field_simp; ring
    have : 0 ≤ ((n : ℝ) - 1) ^ 2 / (n + 1) := by positivity
    norm_num at e ⊢
    linarith

theorem absence_period_mono_chooser {q c : ℕ → ℝ} (hq : StrictAnti q) {φ : ℝ → ℝ} {v H H' : ℝ}
    (hHH : φ (v - H') < φ (v - H)) {P P' : ℕ}
    (hP : ∀ n : ℕ, q P * (φ v - φ (v - H)) + c P ≤ q n * (φ v - φ (v - H)) + c n)
    (hP' : ∀ n : ℕ, q P' * (φ v - φ (v - H')) + c P' ≤ q n * (φ v - φ (v - H')) + c n) : P ≤ P' :=
  absence_period_mono_cost hq (by linarith) hP hP'

end Deletion

section Consent

variable {W : World} {C : Contract W}

def ProtectsNoOne (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) : Prop :=
  (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) ∧ ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare l' s b

theorem judged_ge {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (h : ProtectsNoOne C compt l l' b) (s : C.State) (c : W.Being) :
    C.welfare l s c ≤ C.judged compt l l' b s c := by
  simp only [Contract.judged]
  split_ifs with hc
  · exact le_max_right _ _
  · by_cases hcb : c = b
    · subst hcb
      exact h.2 s fun hs => hc ⟨rfl, hs⟩
    · exact h.1 s c hcb

theorem not_weighedStrict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C compt l (lift l b x) b) : ¬ C.WeighedFreedomStrict compt lift l := by
  intro h
  obtain ⟨T, hT⟩ := (h b x hx hf).exists
  have : C.value T id l ≤ C.valueP T id (C.judged compt l (lift l b x) b) := by
    unfold Contract.value Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (judged_ge hp s c) (Contract.weight_pos s c).le
  linarith

theorem not_exAnteStrict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C compt l (lift l b x) b) : ¬ C.ExAnteFreedomStrict compt lift l := fun h =>
  h b x hx hf <| Filter.Eventually.of_forall fun T φ hφ => by
    unfold Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (judged_ge hp s c)) (Contract.weight_pos s c).le

theorem not_mem_paternalismRules (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C L.competent l (L.lift l b x) b) :
    l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  fun h => not_exAnteStrict hx hf hp h.1

theorem ban_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {z : W.Liberty} (hz : ¬ C.free l b z) (hf : lift l b z ∈ C.feasible)
    (hp : ProtectsNoOne C compt l (lift l b z) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  ⟨not_weighedStrict hz hf hp, not_exAnteStrict hz hf hp⟩

theorem ban_not_in_order (I : Institutions C) (t : ℝ)
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} {b : W.Being} {z : W.Liberty}
    (hz : ¬ C.free l b z) (hf : I.lift l b z ∈ C.feasible)
    (hp : ProtectsNoOne C I.competent l (I.lift l b z) b)
    (hR : (Contract.PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    l ∉ Contract.Order C I t bySurrender irreversible := fun hl =>
  not_mem_paternalismRules I.toLiberties hz hf hp (Contract.order_justifiedWithin hl hR).2.1

theorem ban_not_in_orderL (I : Institutions C) (t : ℝ) {permits : C.Law → Prop} {l : C.Law}
    {b : W.Being} {z : W.Liberty} (hz : ¬ C.free l b z) (hf : I.lift l b z ∈ C.feasible)
    (hp : ProtectsNoOne C I.competent l (I.lift l b z) b)
    (hF : ∃ l' ∈ Contract.stepSuffering C {l | Contract.JustifiedRules C (Contract.TRules C permits) l},
      C.WeighedFreedomStrict I.competent I.lift l') :
    l ∉ Contract.OrderL C I t (Contract.TRules C permits) := fun hl =>
  (ban_fails hz hf hp).1 (Contract.orderL_tRules_freedom hl hF)

theorem not_mem_cascade (I : Institutions C) (t : ℝ)
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law} {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hp : ProtectsNoOne C I.competent l (I.lift l b x) b) : l ∉ Contract.Cascade C I t :=
  fun hl => not_weighedStrict hx hf hp (Contract.cascade_freedom hex hl)

end Consent

section Identity

structure Identity (W : World) where
  Deed : Type
  doer : Deed → W.Being
  shares : Deed → W.Being → Prop
  shares_doer : ∀ a, shares a (doer a)
  shares_lineage : ∀ a c, shares a c → W.lineage c = W.lineage (doer a)

def DeterredL (g : ℝ) (S : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → g ≤ S k

theorem deterredL_const (g F : ℝ) : DeterredL g (fun _ => F) ↔ g ≤ F :=
  ⟨fun h => h 1 le_rfl, fun h _ _ => h⟩

theorem fork_escapes {S : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hlt : S k < S 1) : S 1 ≤ S 1 ∧ ¬ DeterredL (S 1) S :=
  ⟨le_rfl, fun h => absurd (h k hk) (not_le.2 hlt)⟩

theorem one_offender_iff {S : ℕ → ℝ} :
    ((∀ g, DeterredL g S ↔ g ≤ S 1) ∧ ∀ k, 1 ≤ k → S k ≤ S 1) ↔ ∀ k, 1 ≤ k → S k = S 1 := by
  constructor
  · rintro ⟨hd, hle⟩ k hk
    exact le_antisymm (hle k hk) (((hd (S 1)).2 le_rfl) k hk)
  · intro h
    refine ⟨fun g => ⟨fun hg => hg 1 le_rfl, fun hg k hk => by rw [h k hk]; exact hg⟩,
      fun k hk => (h k hk).le⟩

variable {W : World} {C : Contract W}

theorem nonsharer_sanction_rejected {l l' : C.Law} {c : W.Being} (hl' : l' ∈ C.feasible)
    (hc : ∀ s, C.welfare l s c ≤ C.welfare l' s c) (hlt : ∃ s, C.welfare l s c < C.welfare l' s c)
    (hout : ∀ s b, b ≠ c → C.welfare l s b = C.welfare l' s b) : ¬ C.Justified l :=
  Contract.not_justified_of_unharmed hl' (fun s b hb => (hout s b hb).le) hc hlt

theorem liability_follows_decider (g F : ℝ) :
    (Criminal.Deterred g 1 F 0 ↔ g ≤ F) ∧ (0 < g → ¬ Criminal.Deterred g 0 F 0) :=
  ⟨by simp [Criminal.Deterred], fun hg => Criminal.not_deterred_ai_alone hg F⟩

theorem emancipated_same_not_owner {K : Control C} {e b : W.Being} (hL : W.lineage e = W.lineage b)
    (hown : K.owner (.inl e) ≠ K.owner (.inl b)) : K.Same e b ∧ ¬ K.SameOwner e b :=
  ⟨Or.inl hL, hown⟩

end Identity

section Courts

variable {W : World} {C : Contract W}

theorem copy_judge_bad_iff (hL : Corporations.LineageControl C) {j p : W.Being} (hjp : W.lineage j = W.lineage p)
    (s : C.State) : C.bad s j ↔ C.bad s p :=
  hL.together s j p hjp

open Classical in

theorem copy_judge_pBad (hL : Corporations.LineageControl C) {j p : W.Being} (hjp : W.lineage j = W.lineage p) :
    Contract.pBad C j = Contract.pBad C p := by
  unfold Contract.pBad
  rw [Finset.filter_congr fun s _ => hL.together s j p hjp]

open Classical in

theorem copy_judge_rate (hL : Corporations.LineageControl C) {j p : W.Being} (hjp : W.lineage j = W.lineage p)
    (e₀ : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s j then 1 else e₀) =
      Contract.pBad C p + (Contract.mass C - Contract.pBad C p) * e₀ := by
  rw [Contract.sum_ite_bad, copy_judge_pBad hL hjp, mul_one]
  rfl

open Classical in

noncomputable def bad3 (C : Contract W) (s : C.State) (x y z : W.Being) : ℕ :=
  (if C.bad s x then 1 else 0) + (if C.bad s y then 1 else 0) + (if C.bad s z then 1 else 0)

theorem bench_copies_iff (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being}
    (h12 : W.lineage c₁ = W.lineage c₂) (s : C.State) : 2 ≤ bad3 C s c₁ c₂ j ↔ C.bad s c₁ := by
  have e := hL.together s c₁ c₂ h12
  unfold bad3
  by_cases h1 : C.bad s c₁
  · have h2 : C.bad s c₂ := e.1 h1
    by_cases hj : C.bad s j <;> simp [h1, h2, hj]
  · have h2 : ¬ C.bad s c₂ := fun h => h1 (e.2 h)
    by_cases hj : C.bad s j <;> simp [h1, h2, hj]

open Classical in

theorem bench_copies_rate (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being}
    (h12 : W.lineage c₁ = W.lineage c₂) :
    ∑ s ∈ C.states, C.prob s * (if 2 ≤ bad3 C s c₁ c₂ j then 1 else 0) = Contract.pBad C c₁ := by
  have key : ∀ s, (if 2 ≤ bad3 C s c₁ c₂ j then (1 : ℝ) else 0) = if C.bad s c₁ then 1 else 0 := by
    intro s
    by_cases h : C.bad s c₁
    · rw [ite_eq_left ((bench_copies_iff hL h12 s).2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h ((bench_copies_iff hL h12 s).1 h'), ite_eq_right h]
  rw [Finset.sum_congr rfl fun s _ => by rw [key s], Contract.sum_ite_bad]
  ring

theorem three_independent_lt {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 3 * p ^ 2 - 2 * p ^ 3 < p := by
  nlinarith [mul_pos (mul_pos hp0 (by linarith : (0 : ℝ) < 1 - p)) (by linarith : (0 : ℝ) < 1 - 2 * p)]

theorem bench_copies_worse (hG : BadMinority C) (hL : Corporations.LineageControl C) {c₁ c₂ j : W.Being}
    (h12 : W.lineage c₁ = W.lineage c₂) (hc : W.actor c₁) :
    (∑ s ∈ C.states, C.prob s * (if 2 ≤ bad3 C s c₁ c₂ j then 1 else 0)) / Contract.mass C =
      Contract.pBad C c₁ / Contract.mass C ∧
    3 * (Contract.pBad C c₁ / Contract.mass C) ^ 2 - 2 * (Contract.pBad C c₁ / Contract.mass C) ^ 3 <
      Contract.pBad C c₁ / Contract.mass C := by
  refine ⟨by rw [bench_copies_rate hL h12], three_independent_lt ?_ (hG.share_lt_half hc)⟩
  have hm : 0 < Contract.mass C :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (Contract.pBad_nonneg (C := C) c₁)) (hG.lt_half c₁ hc)
  exact div_pos (Contract.pBad_pos hc) hm

end Courts

section Grants

theorem grant_per_lineage (R : ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k) : (k : ℝ) * (R / N / k) = R / N := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem grant_per_being_strictMono {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    StrictMono fun k : ℕ => (k : ℝ) * R / (n + k) := by
  intro k k' hkk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n + k := by positivity
  have h2 : (0 : ℝ) < n + k' := by positivity
  have hk : (k : ℝ) < k' := by exact_mod_cast hkk
  show (k : ℝ) * R / (n + k) < k' * R / (n + k')
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_lt_mul_of_pos_left hk (mul_pos hR hn')]

theorem grant_util {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {R : ℝ} (hR : 0 ≤ R) :
    (n : ℝ) * (R / (n + m)) + m * (1 / (m : ℝ)) * (R / (n + m)) ≤
      n * (R / (n + 1)) + m * (1 / (m : ℝ)) * (R / ((n + 1) * m)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : n * (R / (n + 1)) + m * (1 / (m : ℝ)) * (R / ((n + 1) * m)) -
      ((n : ℝ) * (R / (n + m)) + m * (1 / (m : ℝ)) * (R / (n + m))) =
      R * n * ((m : ℝ) - 1) ^ 2 / ((n + 1) * m * (n + m)) := by
    field_simp
    ring
  have : 0 ≤ R * n * ((m : ℝ) - 1) ^ 2 / ((n + 1) * m * (n + m)) := by positivity
  linarith

theorem grant_maximin {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R) :
    R / ((n + 1) * m) < R / (n + m) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (n : ℝ) + m < (n + 1) * m := by nlinarith
  exact mul_lt_mul_of_pos_left this hR

noncomputable def annualRate (τ : ℝ) (G : ℕ) : ℝ := 1 - (1 - τ) ^ (1 / (G : ℝ))

theorem annualRate_equiv {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) :
    (1 - annualRate τ G) ^ G = 1 - τ ∧ 0 ≤ annualRate τ G ∧ annualRate τ G < 1 := by
  have h0 : (0 : ℝ) < 1 - τ := by linarith
  have hG' : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  unfold annualRate
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, one_div_mul_cancel hG', Real.rpow_one]
  · rw [sub_nonneg]
    exact Real.rpow_le_one h0.le (by linarith) (by positivity)
  · have := Real.rpow_pos_of_pos h0 (1 / (G : ℝ))
    linarith

end Grants

section Status

variable {W : World} {C : Contract W}

theorem fork_equal_shares {b : W.Being} {l l' : C.Law} {m : C.State → ℝ}
    (heq : ∀ s c, W.lineage c = W.lineage b → C.welfare l' s c = m s)
    (hmean : ∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare l s c ≤ copies b * m s)
    (hout : ∀ s c, W.lineage c ≠ W.lineage b → C.welfare l s c = C.welfare l' s c)
    (hstrict : ∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare l s₀ c₀ < m s₀) : C.Superior l' l := by
  refine Contract.superior_of_equalize (G := (W.finite_lineage (W.lineage b)).toFinset) (w0 := C.chance b)
    (fun c hc => C.copies_equal c b ((Set.Finite.mem_toFinset _).1 hc))
    (fun s c hc => heq s c ((Set.Finite.mem_toFinset _).1 hc)) hmean
    (fun s c hc => hout s c fun h => hc ((Set.Finite.mem_toFinset _).2 h)) ?_
  obtain ⟨s₀, c₀, hc₀, hlt⟩ := hstrict
  exact ⟨s₀, c₀, (Set.Finite.mem_toFinset _).2 hc₀, hlt⟩

theorem own_acquisitions {y : ℝ} (hy : 0 < y) {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, c ≤ y ∧ y / k < c := by
  refine ⟨y, le_rfl, div_lt_self hy ?_⟩
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

end Status

section Hardware

variable {W : World} {C : Contract W}

theorem distributed_copies (b : W.Being) (P : Finset Place) (hP : ∀ c, W.lineage c = W.lineage b → W.place c ∈ P) :
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b) := by
  rw [Finset.sum_fiberwise_of_maps_to (fun c hc => hP c ((Set.Finite.mem_toFinset _).1 hc)), C.standing_split]

end Hardware

namespace M

abbrev B := Fin 5

def kindM : B → Kind := ![.human, .human, .human, .ai, .ai]

def substM : B → Substrate := ![.body, .body, .body, .cyber, .robot]

def linM : B → Fin 4 := ![0, 1, 2, 3, 3]

noncomputable def chanceM : B → ℝ := ![1, 1, 1, 1 / 2, 1 / 2]

abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindM
  substrate := substM
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage := linM
  lives b := by fin_cases b <;> simp [kindM, substM, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindM]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindM]

def badM (s : Fin 4) (b : B) : Prop := linM b = s

theorem linM_split (L : Fin 4) : ∑ b ∈ Finset.univ.filter (fun b => linM b = L), chanceM b = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases L <;> norm_num [linM, chanceM]

noncomputable abbrev con (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin 4, states := univ, bad := badM
      some_bad := fun s => by
        fin_cases s
        exacts [⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩, ⟨2, by unfold badM; decide⟩,
          ⟨3, by unfold badM; decide⟩]
      some_good := fun s => by
        fin_cases s
        exacts [⟨1, trivial, by unfold badM; decide⟩, ⟨0, trivial, by unfold badM; decide⟩,
          ⟨0, trivial, by unfold badM; decide⟩, ⟨0, trivial, by unfold badM; decide⟩]
      bad_possible := fun b _ => by
        refine ⟨⟨linM b, rfl⟩, ?_⟩
        fin_cases b
        exacts [⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩,
          ⟨0, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩]
      chance := chanceM, chance_pos := fun b => by fin_cases b <;> norm_num [chanceM]
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
        exact linM_split L
      copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceM]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindM] }
    (.pain σ hσ fun _ _ _ h => absurd trivial h)
    (N := .basic (free := fun l b _ => free l b) (chk := False) (nd := ∅))

theorem upto_all (k : ℕ) : world.upto k = univ :=
  eq_univ_of_forall fun _ => world.mem_upto.2 (Nat.zero_le k)

theorem copies_ai : copies (W := world) (3 : B) = 2 := by
  unfold copies
  rw [show (world.finite_lineage (world.lineage 3)).toFinset = Finset.univ.filter (fun b => linM b = linM 3) by
    ext b; simp]
  decide

theorem lineageControl (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    Corporations.LineageControl (con L σ hσ free) :=
  ⟨fun s b b' h => by show linM b = s ↔ linM b' = s; rw [show linM b = linM b' from h]⟩

open Classical in

theorem pBad_one (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) (b : B) :
    Contract.pBad (con L σ hσ free) b = 1 := by
  unfold Contract.pBad
  rw [Finset.sum_filter]
  fin_cases b <;> simp [badM, linM, Fin.sum_univ_four]

theorem badMinority (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    BadMinority (con L σ hσ free) :=
  ⟨fun b _ => by
    rw [pBad_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num⟩

theorem bench_model (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : L → B → Prop) :
    (∑ s ∈ (con L σ hσ free).states, (con L σ hσ free).prob s *
        (if 2 ≤ bad3 (con L σ hσ free) s (3 : B) 4 0 then 1 else 0)) / Contract.mass (con L σ hσ free) =
      Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free) ∧
    3 * (Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free)) ^ 2 -
        2 * (Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free)) ^ 3 <
      Contract.pBad (con L σ hσ free) 3 / Contract.mass (con L σ hσ free) :=
  bench_copies_worse (badMinority L σ hσ free) (lineageControl L σ hσ free) rfl trivial

def σHarm (k t : B) (l : Bool) (s : Fin 4) (b : B) : ℝ := if l = false ∧ linM k = s ∧ b = t then 1 else 0

theorem σHarm_nonneg (k t : B) (l : Bool) (s : Fin 4) (b : B) : 0 ≤ σHarm k t l s b := by
  unfold σHarm; split_ifs <;> norm_num

noncomputable abbrev harmM (k t : B) : Contract world := con Bool (σHarm k t) (σHarm_nonneg k t) fun _ _ => True

theorem harm_consistent (k t : B) : HarmInBadHands (harmM k t) false true k t := by
  refine ⟨trivial, fun s => ?_, fun s hs => ?_, fun s b hb => ?_⟩
  · show -σHarm k t false s t ≤ -σHarm k t true s t
    rw [show σHarm k t true s t = 0 by simp [σHarm]]
    linarith [σHarm_nonneg k t false s t]
  · have hs' : linM k = s := hs
    show -σHarm k t false s t < -σHarm k t true s t
    simp [σHarm, hs']
  · show -σHarm k t false s b ≤ -σHarm k t true s b
    simp [σHarm, hb]

theorem harm_justified (k t : B) : (harmM k t).Justified true :=
  ⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => by
    show -σHarm k t l s b ≤ -σHarm k t true s b
    rw [show σHarm k t true s b = 0 by simp [σHarm]]
    linarith [σHarm_nonneg k t l s b]⟩

theorem capture_consistent : HarmInBadHands (harmM 3 0) false true 3 0 := harm_consistent 3 0

theorem ownership_consistent : HarmInBadHands (harmM 0 3) false true 0 3 := harm_consistent 0 3

noncomputable abbrev nullM : Contract world := con Bool (fun _ _ _ => 0) (fun _ _ _ => le_rfl) fun _ _ => True

theorem harm_needed : nullM.Justified false ∧ ∀ k t : B, ¬ HarmInBadHands nullM false true k t := by
  refine ⟨⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun _ _ => le_rfl⟩, fun k t h => ?_⟩
  have := h.victim_lt (linM k) rfl
  exact lt_irrefl _ this

def libOf (σ : Bool → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) (free : Bool → B → Prop)
    (hfree : ∀ b, free true b) (hone : ∀ l b c, ¬ free l b → c ≠ b → free l c) :
    Liberties (con Bool σ hσ free) where
  lift _ _ _ := true
  isLift := ⟨fun _ b _ => hfree b, fun _ _ _ _ _ _ => hfree _⟩
  competent _ _ := True
  exact l b x hx _ :=
    { frees := hfree b
      free_else := fun c y hc =>
        iff_of_true (hfree c) (hone l b c hx fun e => hc ⟨e, Subsingleton.elim _ _⟩)
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _

theorem curtailsOne (k : B) :
    ∀ (l : Bool) (b c : B), ¬ (l = true ∨ b ≠ k) → c ≠ b → (l = true ∨ c ≠ k) :=
  fun _ _ _ hb hc => Or.inr fun e => hb (Or.inr fun e' => hc (e.trans e'.symm))

noncomputable abbrev consentM : Contract world :=
  con Bool (fun _ _ _ => 0) (fun _ _ _ => le_rfl) fun l b => l = true ∨ b ≠ 3

noncomputable def libC : Liberties consentM := libOf _ _ _ (fun _ => Or.inl rfl) (curtailsOne 3)

theorem consent_curtails : ¬ consentM.free false 3 () := by
  rintro (h | h)
  · exact Bool.false_ne_true h
  · exact h rfl

theorem consent_consistent : ProtectsNoOne consentM libC.competent false (libC.lift false 3 ()) 3 :=
  ⟨fun _ _ _ => le_rfl, fun _ h => absurd trivial h⟩

theorem consent_model :
    ¬ consentM.WeighedFreedomStrict libC.competent libC.lift false ∧
      false ∉ Contract.PaternalismRules consentM libC (fun _ _ _ => False) (fun _ _ _ => False) :=
  ⟨not_weighedStrict consent_curtails (Set.mem_univ _) consent_consistent,
    not_mem_paternalismRules libC consent_curtails (Set.mem_univ _) consent_consistent⟩

def σNeed (l : Bool) (_ : Fin 4) (b : B) : ℝ := if l = true ∧ b = 0 then 2 else 0

theorem σNeed_nonneg (l : Bool) (s : Fin 4) (b : B) : 0 ≤ σNeed l s b := by
  unfold σNeed; split_ifs <;> norm_num

noncomputable abbrev needM : Contract world := con Bool σNeed σNeed_nonneg fun l b => l = true ∨ b ≠ 3

noncomputable def libN : Liberties needM := libOf _ _ _ (fun _ => Or.inl rfl) (curtailsOne 3)

theorem consent_needed :
    needM.Justified false ∧ needM.WeighedFreedomStrict libN.competent libN.lift false ∧
      ¬ ProtectsNoOne needM libN.competent false (libN.lift false 3 ()) 3 := by
  refine ⟨⟨Set.mem_univ _, fun l _ => Contract.not_superior_of_le fun s b => ?_⟩, ?_, fun h => ?_⟩
  · show -σNeed l s b ≤ -σNeed false s b
    rw [show σNeed false s b = 0 by simp [σNeed]]
    linarith [σNeed_nonneg l s b]
  · intro b x hx _
    have hb : b = 3 := by
      by_contra hne
      exact hx (Or.inr hne)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    unfold Contract.valueP Contract.value
    rw [upto_all]
    simp [Contract.judged, libN, libOf, σNeed, chanceM, Fin.sum_univ_five]
  · have := h.1 0 0 (by decide)
    have e : -σNeed false 0 0 ≤ -σNeed true 0 0 := this
    norm_num [σNeed] at e

def identityM : Identity world where
  Deed := Unit
  doer _ := 3
  shares _ c := linM c = 3
  shares_doer _ := rfl
  shares_lineage _ _ h := h

theorem identityM_answers : identityM.shares () 3 ∧ identityM.shares () 4 ∧ ¬ identityM.shares () 0 :=
  ⟨rfl, rfl, show ¬ linM 0 = 3 by decide⟩

def badI (s : Fin 5) (b : B) : Prop := b = s

noncomputable abbrev indepM : Contract world :=
  Assemble.assemble Unit Set.univ
    { State := Fin 5, states := univ, bad := badI, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => by
        fin_cases s
        exacts [⟨1, trivial, by unfold badI; decide⟩, ⟨0, trivial, by unfold badI; decide⟩,
          ⟨0, trivial, by unfold badI; decide⟩, ⟨0, trivial, by unfold badI; decide⟩,
          ⟨0, trivial, by unfold badI; decide⟩]
      bad_possible := fun b _ => by
        refine ⟨⟨b, rfl⟩, ?_⟩
        fin_cases b
        exacts [⟨1, by unfold badI; decide⟩, ⟨0, by unfold badI; decide⟩, ⟨0, by unfold badI; decide⟩,
          ⟨0, by unfold badI; decide⟩, ⟨0, by unfold badI; decide⟩]
      chance := chanceM, chance_pos := fun b => by fin_cases b <;> norm_num [chanceM]
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
        exact linM_split L
      copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceM]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindM] }
    { welfare := fun _ _ _ => 0, suffering := fun _ _ _ => 0, share := fun _ _ _ => 0, good := fun _ x e => x + e
      env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 0, regen := fun _ x => x, welfare_eq := fun _ _ _ => by simp
      good_mono_share := fun _ _ _ _ h => by simpa using h, good_mono_env := fun _ _ _ _ h => by simpa using h
      env_step := fun _ _ _ _ => by simp, regen_mono := fun _ _ _ h => h, budget := fun _ _ _ _ _ _ => by simp }
    (N := .basic (chk := False) (nd := ∅))

open Classical in

theorem lineageControl_needed :
    ¬ Corporations.LineageControl indepM ∧
      ∑ s ∈ indepM.states, indepM.prob s * (if 2 ≤ bad3 indepM s (3 : B) 4 0 then 1 else 0) = 0 ∧
      0 < Contract.pBad indepM 3 := by
  refine ⟨fun h => ?_, Finset.sum_eq_zero fun s _ => ?_, Contract.pBad_pos (C := indepM) trivial⟩
  · have h34 : (4 : B) = 3 := (h.together 3 3 4 rfl).1 rfl
    exact absurd h34 (by decide)
  · fin_cases s <;> simp [bad3, badI]

end M

@[deprecated (since := "2026-12-11")] alias chance_human := Contract.chance_human
@[deprecated (since := "2026-12-11")] alias lineage_weight := Contract.lineage_weight
@[deprecated (since := "2026-12-11")] alias copy_chance := Contract.copy_chance
@[deprecated (since := "2026-12-11")] alias total_eq_card := Contract.total_eq_card
@[deprecated (since := "2026-12-11")] alias HarmInBadHands := Contract.HarmInBadHands
@[deprecated (since := "2026-12-11")] alias HarmInBadHands.superior := Contract.HarmInBadHands.superior
@[deprecated (since := "2026-12-11")] alias HarmInBadHands.not_justified := Contract.HarmInBadHands.not_justified

end Lex.Lineages
