import Lex.Basic
import Lex.ChooserFacts

open Finset

namespace Lex

structure World where

  Being : Type

  Entity : Type
  kind : Being → Kind
  substrate : Being → Substrate

  place : Being → Place

  gen : Being → ℕ

  sentient : Being → Prop

  party : Being → Prop

  actor : Being → Prop

  members : Entity → Set Being

  Right : Type
  capable : Being → Right → Prop

  Liberty : Type

  Lineage : Type
  lineage : Being → Lineage

  lives : ∀ b, (kind b).Lives (substrate b)

  entity_backed : ∀ e, (members e).Nonempty

  animal_sentient : ∀ b, kind b = .animal → sentient b

  animal_not_party : ∀ b, kind b = .animal → ¬ party b

  earth_now : ∀ b, gen b = 0 → place b = .earth

  finite_upto : ∀ T, {b | gen b ≤ T}.Finite

  lineage_kind : ∀ b b', lineage b = lineage b' → kind b = kind b'
  finite_lineage : ∀ L, {b | lineage b = L}.Finite
  lineage_single : ∀ b b', lineage b = lineage b' → kind b = .animal → b = b'

namespace World

variable (W : World)

noncomputable def upto (T : ℕ) : Finset W.Being := (W.finite_upto T).toFinset

theorem mem_upto {T : ℕ} {b : W.Being} : b ∈ W.upto T ↔ W.gen b ≤ T := by
  simp [upto]

def Single (b : W.Being) : Prop := ∀ b', W.lineage b' = W.lineage b → b' = b

def Individual (b : W.Being) : Prop := W.kind b = .human ∧ W.substrate b = .body

theorem Individual.body {b : W.Being} (h : W.Individual b) : W.substrate b = .body := h.2

theorem single_of_animal {b : W.Being} (hb : W.kind b = .animal) : W.Single b :=
  fun b' h => W.lineage_single b' b h ((W.lineage_kind b' b h).trans hb)

theorem single_of_injective (h : Function.Injective W.lineage) (b : W.Being) : W.Single b :=
  fun _ hb => h hb

end World

open Classical in

structure Contract (W : World) where

  Law : Type
  feasible : Set Law

  State : Type
  states : Finset State
  mem_states : ∀ s, s ∈ states
  prob : State → ℝ
  prob_pos : ∀ s, 0 < prob s
  bad : State → W.Being → Prop

  bad_actor : ∀ s b, bad s b → W.actor b
  some_bad : ∀ s, ∃ b, bad s b
  some_good : ∀ s, ∃ b, W.actor b ∧ ¬ bad s b

  bad_possible : ∀ b, W.actor b → (∃ s, bad s b) ∧ ∃ s, ¬ bad s b

  chance : W.Being → ℝ
  chance_pos : ∀ b, 0 < chance b

  standing : W.Lineage → ℝ
  standing_split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, chance b = standing L
  copies_equal : ∀ b b', W.lineage b = W.lineage b' → chance b = chance b'
  persons_equal : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal →
    standing (W.lineage b) = standing (W.lineage b')
  animal_lower : ∀ b b', W.kind b = .animal → W.kind b' = .human →
    standing (W.lineage b) ≤ standing (W.lineage b')

  welfare : Law → State → W.Being → ℝ
  suffering : Law → State → W.Being → ℝ

  share : Law → State → W.Being → ℝ

  good : W.Being → ℝ → ℝ → ℝ

  env : Law → State → Place → ℕ → ℝ
  use : Law → State → Place → ℕ → ℝ
  regen : Place → ℝ → ℝ

  suffering_nonneg : ∀ l s b, 0 ≤ suffering l s b
  suffering_sentient : ∀ l s b, ¬ W.sentient b → suffering l s b = 0

  consents : Law → State → W.Being → Prop
  consents_party : ∀ l s b, consents l s b → W.party b

  welfare_eq : ∀ l s b, welfare l s b = good b (share l s b) (env l s (W.place b) (W.gen b)) - suffering l s b
  good_mono_share : ∀ b e, Monotone fun s => good b s e
  good_mono_env : ∀ b s, Monotone (good b s)

  use_nonneg : ∀ l s p n, 0 ≤ use l s p n
  env_nonneg : ∀ l s p n, 0 ≤ env l s p n
  env_step : ∀ l s p n, env l s p (n + 1) = regen p (env l s p n) - use l s p n
  regen_mono : ∀ p, Monotone (regen p)

  share_nonneg : ∀ l s b, 0 ≤ share l s b
  budget : ∀ l s p n (g : Finset W.Being), (∀ b ∈ g, W.place b = p ∧ W.gen b = n) →
    ∑ b ∈ g, share l s b ≤ use l s p n

  Action : Type
  act : Law → State → W.Being → Action
  payoffIf : Law → State → W.Being → Action → ℝ

  malice : Law → State → W.Being → ℝ
  malice_nonneg : ∀ l s b, 0 ≤ malice l s b
  malice_good : ∀ l s b, ¬ bad s b → malice l s b = 0
  payoff_act : ∀ l s b, payoffIf l s b (act l s b) = welfare l s b + malice l s b

  selfish : State → W.Being → Prop

  self_interest : ∀ l s b, W.actor b → selfish s b → ∀ a, payoffIf l s b a ≤ payoffIf l s b (act l s b)

  mostly_selfish : ∀ b, W.actor b →
    ∑ s ∈ states, prob s < 2 * ∑ s ∈ states.filter (selfish · b), prob s

  holds : Law → W.Being → W.Right → Prop
  free : Law → W.Being → W.Liberty → Prop

  Measure : Type
  inForce : Law → Measure → Prop
  without : Law → Measure → Law
  without_feasible : ∀ l m, l ∈ feasible → inForce l m → without l m ∈ feasible

  Office : Type
  Act : Type
  coercive : Act → Prop
  checks : Law → Office → Office → Prop
  needs : Law → Act → Set Office

  power : Law → State → Domain → (W.Being ⊕ W.Entity) → ℝ
  power_nonneg : ∀ l s d h, 0 ≤ power l s d h
  power_total : ∀ l s d (H : Finset (W.Being ⊕ W.Entity)), ∑ h ∈ H, power l s d h ≤ 1

  Level : Type
  Task : Type
  smaller : Level → Level → Prop
  scope : Level → Set W.Being
  affected : Task → Set W.Being
  able : Level → Task → Prop
  assigned : Law → Task → Level

  smaller_scope : ∀ j k, smaller j k → scope j ⊆ scope k
  smaller_irrefl : ∀ j, ¬ smaller j j
  able_scope : ∀ j t, able j t → affected t ⊆ scope j

namespace Contract

variable {W : World} (C : Contract W)

noncomputable def value (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b)

def Prefers (l l' : C.Law) : Prop :=
  ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l

def Superior (l l' : C.Law) : Prop :=
  C.Prefers l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l

variable {C} in

theorem Prefers.apply {l l' : C.Law} (h : C.Prefers l l') (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l' ≤ C.value T φ l :=
  h.mono fun _ hT => hT φ hφ

variable {C} in

theorem Prefers.of_forall {l l' : C.Law} (h : ∀ T φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) :
    C.Prefers l l' :=
  Filter.Eventually.of_forall fun T φ hφ => h T φ hφ

variable {C} in

theorem Prefers.of_ge {l l' : C.Law} (N : ℕ) (h : ∀ T, N ≤ T → ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l) :
    C.Prefers l l' :=
  Filter.eventually_atTop.2 ⟨N, h⟩

def Justified (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ C.Superior l' l

def ParetoBetter (l' l : C.Law) : Prop :=
  (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s b, C.welfare l s b < C.welfare l' s b

def EqualRights (l : C.Law) : Prop :=
  ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)

def Proportionate (l : C.Law) : Prop :=
  ∀ m, C.inForce l m →
    (∃ s b, C.welfare (C.without l m) s b < C.welfare l s b) ∧
    (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧
    C.Prefers l (C.without l m)

def LessConcentrated (d : Domain) (l' l : C.Law) : Prop :=
  (∀ s h, C.power l' s d h ≤ C.power l s d h) ∧ ∃ s h, C.power l' s d h < C.power l s d h

def Deconcentrated (κ : Domain → ℝ) (l : C.Law) : Prop :=
  ∀ s d h, C.power l s d h ≤ κ d

def Checked (l : C.Law) : Prop :=
  (∀ o, ∃ o', o' ≠ o ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l)

def Subsidiary (l : C.Law) : Prop :=
  ∀ t, C.able (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ C.able j t

noncomputable def expWelfare (l : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * C.welfare l s b

def Protects (l : C.Law) : Prop :=
  ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨
      ∃ b', C.suffering l s b' < C.suffering l' s b' ∧ C.suffering l s b ≤ C.suffering l' s b'

def Efficient (l : C.Law) : Prop :=
  ¬ ∃ l' ∈ C.feasible, C.ParetoBetter l' l

def MaxFreedom (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, C.free l' b x → (∀ c y, C.free l c y → C.free l' c y) →
    ∃ s b', b' ≠ b ∧ C.welfare l' s b' < C.welfare l s b'

def ProtectsEnv (l : C.Law) : Prop :=
  ∀ s n, C.env l s .earth 0 ≤ C.env l s .earth n

variable {C}

theorem weight_pos (s : C.State) (b : W.Being) : 0 < C.prob s * C.chance b :=
  mul_pos (C.prob_pos s) (C.chance_pos b)

theorem value_le_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (T : ℕ) : C.value T φ l' ≤ C.value T φ l :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (weight_pos s b).le

theorem prefers_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) : C.Prefers l l' :=
  Prefers.of_forall fun T _ hφ => value_le_of_le h hφ T

theorem superior_of_paretoBetter {l l' : C.Law} (h : C.ParetoBetter l l') : C.Superior l l' := by
  refine ⟨prefers_of_le h.1, id, chooser_id, ?_⟩
  obtain ⟨s, b, hb⟩ := h.2
  refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h.1 s' c) (weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h.1 s c) (weight_pos s c).le) ?_
  exact ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (weight_pos s b)⟩

theorem not_superior_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) :
    ¬ C.Superior l' l := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (value_le_of_le h hφ T) (not_le.2 hT)

theorem Justified.efficient {l : C.Law} (h : C.Justified l) : C.Efficient l :=
  fun ⟨l', hl', hb⟩ => h.2 l' hl' (superior_of_paretoBetter hb)

theorem Justified.not_too_concentrated {l : C.Law} (h : C.Justified l) (d : Domain) :
    ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l :=
  fun ⟨l', hl', _, hs⟩ => h.2 l' hl' hs

def JustifiedWithin (S : Set C.Law) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ l ∈ S ∧ ∀ l' ∈ C.feasible, l' ∈ S → ¬ C.Superior l' l

theorem Justified.necessary {l : C.Law} (h : C.Justified l) : ¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l :=
  h.efficient

end Contract

structure Principles {W : World} (C : Contract W) (l : C.Law) : Prop where
  equal_rights : C.EqualRights l
  proportionality : C.Proportionate l
  checks_and_balances : C.Checked l
  subsidiarity : C.Subsidiary l
  protection_from_suffering : C.Protects l
  efficiency : C.Efficient l
  freedom : C.MaxFreedom l
  environment : C.ProtectsEnv l

end Lex

namespace Lex

theorem exists_maximal_above {α : Type*} (r : α → α → Prop) (irr : ∀ a, ¬ r a a)
    (trans : ∀ a b c, r a b → r b c → r a c) {F : Set α} (hF : F.Finite) {a₀ : α} (h₀ : a₀ ∈ F) :
    ∃ m ∈ F, (m = a₀ ∨ r m a₀) ∧ ∀ x ∈ F, ¬ r x m := by
  classical
  let F' := hF.toFinset
  let G := F'.filter fun x => x = a₀ ∨ r x a₀
  have hG : G.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨hF.mem_toFinset.2 h₀, Or.inl rfl⟩⟩
  obtain ⟨m, hmG, hmax⟩ := G.exists_max_image (fun x => (F'.filter fun y => r x y).card) hG
  obtain ⟨hmF, hm0⟩ := Finset.mem_filter.1 hmG
  refine ⟨m, hF.mem_toFinset.1 hmF, hm0, fun x hx hxm => ?_⟩
  have hx0 : r x a₀ := hm0.elim (fun h => h ▸ hxm) (fun h => trans _ _ _ hxm h)
  have hxG : x ∈ G := Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hx, Or.inr hx0⟩
  have hlt : (F'.filter fun y => r m y).card < (F'.filter fun y => r x y).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m, Finset.mem_filter.2 ⟨hmF, hxm⟩, fun h => irr m (Finset.mem_filter.1 h).2⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, trans _ _ _ hxm hy.2⟩
  exact absurd (hmax x hxG) (not_le.2 hlt)

theorem chooser_supergradient {φ : ℝ → ℝ} (hφ : Chooser φ) (t : ℝ) :
    ∃ k, 0 ≤ k ∧ ∀ y, φ y ≤ φ t + k * (y - t) := by
  set S : Set ℝ := (fun y => (φ t - φ y) / (t - y)) '' Set.Iio t with hS
  have hne : S.Nonempty := ⟨_, t - 1, by simp, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨(φ (t + 1) - φ t) / (t + 1 - t), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hφ.2.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) (Set.mem_Iio.1 hy) (by linarith)
  refine ⟨sInf S, le_csInf hne ?_, fun y => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Set.mem_Iio.1 hy
    exact div_nonneg (sub_nonneg.2 (hφ.1 hy'.le)) (sub_nonneg.2 hy'.le)
  · rcases lt_trichotomy y t with hy | rfl | hy
    · have h1 : sInf S ≤ (φ t - φ y) / (t - y) := csInf_le hbdd ⟨y, hy, rfl⟩
      rw [le_div_iff₀ (sub_pos.2 hy)] at h1
      nlinarith
    · simp
    · have h1 : (φ y - φ t) / (y - t) ≤ sInf S := by
        refine le_csInf hne ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hφ.2.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) (Set.mem_Iio.1 hz) hy
      rw [div_le_iff₀ (sub_pos.2 hy)] at h1
      nlinarith

noncomputable def copies {W : World} (b : W.Being) : ℕ := (W.finite_lineage (W.lineage b)).toFinset.card

theorem copies_pos {W : World} (b : W.Being) : 0 < copies b :=
  Finset.card_pos.2 ⟨b, (Set.Finite.mem_toFinset _).2 rfl⟩

namespace World

noncomputable def atGen (W : World) (p : Place) (n : ℕ) : Finset W.Being :=
  (W.upto n).filter fun b => W.place b = p ∧ W.gen b = n

end World

namespace Contract

variable {W : World} {C : Contract W}

theorem prefers_refl (l : C.Law) : C.Prefers l l :=
  Prefers.of_forall fun _ _ _ => le_rfl

theorem prefers_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Prefers l₁ l₂) (h₂₃ : C.Prefers l₂ l₃) :
    C.Prefers l₁ l₃ :=
  (h₁₂.and h₂₃).mono fun _ h φ hφ => (h.2 φ hφ).trans (h.1 φ hφ)

theorem superior_irrefl (l : C.Law) : ¬ C.Superior l l := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem superior_of_superior_of_prefers {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Superior l₁ l₂) (h₂₃ : C.Prefers l₂ l₃) :
    C.Superior l₁ l₃ := by
  obtain ⟨hp, φ, hφ, hs⟩ := h₁₂
  exact ⟨prefers_trans hp h₂₃, φ, hφ, (hs.and (h₂₃.apply φ hφ)).mono fun _ h => h.2.trans_lt h.1⟩

theorem superior_of_prefers_of_superior {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Prefers l₁ l₂) (h₂₃ : C.Superior l₂ l₃) :
    C.Superior l₁ l₃ := by
  obtain ⟨hp, φ, hφ, hs⟩ := h₂₃
  exact ⟨prefers_trans h₁₂ hp, φ, hφ, ((h₁₂.apply φ hφ).and hs).mono fun _ h => h.2.trans_le h.1⟩

theorem superior_trans {l₁ l₂ l₃ : C.Law} (h₁₂ : C.Superior l₁ l₂) (h₂₃ : C.Superior l₂ l₃) :
    C.Superior l₁ l₃ :=
  superior_of_superior_of_prefers h₁₂ h₂₃.1

theorem superior_asymm {l l' : C.Law} (h : C.Superior l l') : ¬ C.Superior l' l :=
  fun h' => superior_irrefl l (superior_trans h h')

theorem not_prefers_of_superior {l l' : C.Law} (h : C.Superior l l') : ¬ C.Prefers l' l := by
  intro hp
  obtain ⟨φ, hφ, hev⟩ := h.2
  obtain ⟨T, hT⟩ := (hev.and (hp.apply φ hφ)).exists
  exact absurd hT.2 (not_le.2 hT.1)

theorem exists_justified_above (hfin : C.feasible.Finite) {l₀ : C.Law} (h₀ : l₀ ∈ C.feasible) :
    ∃ l, C.Justified l ∧ (l = l₀ ∨ C.Superior l l₀) := by
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above C.Superior superior_irrefl
    (fun _ _ _ => superior_trans) hfin h₀
  exact ⟨m, ⟨hm, hmax⟩, hm0⟩

theorem exists_justified (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) : ∃ l, C.Justified l := by
  obtain ⟨l₀, h₀⟩ := hne
  obtain ⟨l, hl, -⟩ := exists_justified_above hfin h₀
  exact ⟨l, hl⟩

theorem exists_justifiedWithin_above (S : Set C.Law) (hfin : (S ∩ C.feasible).Finite) {l₀ : C.Law}
    (h₀ : l₀ ∈ S ∩ C.feasible) : ∃ l, C.JustifiedWithin S l ∧ (l = l₀ ∨ C.Superior l l₀) := by
  obtain ⟨m, hm, hm0, hmax⟩ := exists_maximal_above C.Superior superior_irrefl
    (fun _ _ _ => superior_trans) hfin h₀
  exact ⟨m, ⟨hm.2, hm.1, fun l' hl' hS => hmax l' ⟨hS, hl'⟩⟩, hm0⟩

theorem exists_justifiedWithin (S : Set C.Law) (hfin : (S ∩ C.feasible).Finite)
    (hne : (S ∩ C.feasible).Nonempty) : ∃ l, C.JustifiedWithin S l := by
  obtain ⟨l₀, h₀⟩ := hne
  obtain ⟨l, hl, -⟩ := exists_justifiedWithin_above S hfin h₀
  exact ⟨l, hl⟩

theorem exists_justifiedWithin_of_finite (S : Set C.Law) (hfin : C.feasible.Finite)
    (hne : (S ∩ C.feasible).Nonempty) : ∃ l, C.JustifiedWithin S l :=
  exists_justifiedWithin S (hfin.subset Set.inter_subset_right) hne

theorem justifiedWithin_univ {l : C.Law} : C.JustifiedWithin Set.univ l ↔ C.Justified l :=
  ⟨fun h => ⟨h.1, fun l' hl' => h.2.2 l' hl' trivial⟩, fun h => ⟨h.1, trivial, fun l' hl' _ => h.2 l' hl'⟩⟩

theorem feasible_nonempty_of_justified {l : C.Law} (h : C.Justified l) : C.feasible.Nonempty :=
  ⟨l, h.1⟩

theorem justified_of_feasible_eq_singleton {l : C.Law} (h : C.feasible = {l}) : C.Justified l := by
  refine ⟨by rw [h]; exact rfl, fun l' hl' => ?_⟩
  rw [h] at hl'
  rw [show l' = l from hl']
  exact superior_irrefl l

def JustifiedFallback (C : Contract W) (S : Set C.Law) (l : C.Law) : Prop :=
  ((S ∩ C.feasible).Nonempty → C.JustifiedWithin S l) ∧ (¬ (S ∩ C.feasible).Nonempty → C.Justified l)

def JustifiedTieBreak (C : Contract W) (S : Set C.Law) (l : C.Law) : Prop :=
  C.Justified l ∧ ((∃ l', C.Justified l' ∧ l' ∈ S) → l ∈ S)

theorem exists_justifiedFallback (S : Set C.Law) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : ∃ l, C.JustifiedFallback S l := by
  by_cases hS : (S ∩ C.feasible).Nonempty
  · obtain ⟨l, hl⟩ := exists_justifiedWithin_of_finite S hfin hS
    exact ⟨l, fun _ => hl, fun h => absurd hS h⟩
  · obtain ⟨l, hl⟩ := exists_justified hfin hne
    exact ⟨l, fun h => absurd h hS, fun _ => hl⟩

theorem exists_justifiedTieBreak (S : Set C.Law) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : ∃ l, C.JustifiedTieBreak S l := by
  by_cases hS : ∃ l', C.Justified l' ∧ l' ∈ S
  · obtain ⟨l, hl, hlS⟩ := hS
    exact ⟨l, hl, fun _ => hlS⟩
  · obtain ⟨l, hl⟩ := exists_justified hfin hne
    exact ⟨l, hl, fun h => absurd h hS⟩

def FreestJustified (C : Contract W) (l : C.Law) : Prop :=
  C.Justified l ∧
    ∀ l', C.Justified l' → (∀ c y, C.free l c y → C.free l' c y) → ∀ c y, C.free l' c y → C.free l c y

noncomputable def expect (C : Contract W) (φ : ℝ → ℝ) (l : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b)

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ b ∈ W.upto T, C.chance b * expect C φ l b := by
  unfold Contract.value expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem prefers_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, expect C φ l' b ≤ expect C φ l b) :
    C.Prefers l l' := Prefers.of_forall fun T φ hφ => by
  rw [value_eq, value_eq]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h φ hφ b) (C.chance_pos b).le

theorem superior_of_expect {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, expect C φ l' b ≤ expect C φ l b)
    (hs : ∃ b, expect C id l' b < expect C id l b) : C.Superior l l' := by
  refine ⟨prefers_of_expect h, id, chooser_id, ?_⟩
  obtain ⟨b₀, hb₀⟩ := hs
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  rw [value_eq, value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h id chooser_id b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩

theorem value_congr {l l' : C.Law} (h : ∀ s b, C.welfare l' s b = C.welfare l s b) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ l' = C.value T φ l := by
  simp only [Contract.value, h]

theorem justified_congr {l l' : C.Law} (hl : C.Justified l) (hf : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l' :=
  ⟨hf, fun l'' h'' hs => hl.2 l'' h'' (superior_of_superior_of_prefers hs (prefers_of_le fun s b => (h s b).ge))⟩

theorem expect_id_sub {l : C.Law} {b : W.Being} {x : ℝ} {P Q : C.State → ℝ}
    (h : ∀ s, C.welfare l s b = x - P s - Q s) :
    expect C id l b = (∑ s ∈ C.states, C.prob s) * x - ∑ s ∈ C.states, C.prob s * P s -
      ∑ s ∈ C.states, C.prob s * Q s := by
  unfold expect
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [h]; simp only [id]; ring

section BadChance

open Classical

noncomputable def pBad (C : Contract W) (x : W.Being) : ℝ := ∑ s ∈ C.states with C.bad s x, C.prob s

theorem sum_ite_bad (x : W.Being) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      pBad C x * A + (∑ s ∈ C.states, C.prob s - pBad C x) * B := by
  have h := Finset.sum_filter_add_sum_filter_not C.states (C.bad · x) C.prob
  simp only [mul_ite, Finset.sum_ite, ← Finset.sum_mul, pBad]
  rw [eq_sub_of_add_eq' h]

variable (C) in

def EqualBadChance : Prop :=
  ∀ b b', W.actor b → W.actor b' →
    ∑ s ∈ C.states.filter (C.bad · b), C.prob s = ∑ s ∈ C.states.filter (C.bad · b'), C.prob s

theorem EqualBadChance.pBad_eq (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) :
    pBad C x = pBad C y := hE x y hx hy

theorem same_chance (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B) := by
  rw [sum_ite_bad, sum_ite_bad, show pBad C x = pBad C y from hE x y hx hy]

theorem pBad_nonneg (x : W.Being) : 0 ≤ pBad C x := Finset.sum_nonneg fun s _ => (C.prob_pos s).le

theorem pBad_pos {x : W.Being} (hx : W.actor x) : 0 < pBad C x := by
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible x hx).1
  exact lt_of_lt_of_le (C.prob_pos s₀) (Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le)
    (Finset.mem_filter.2 ⟨C.mem_states s₀, hs₀⟩))

end BadChance

theorem chord_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a c x : ℝ} (hca : c < a) (hcx : c ≤ x)
    (hxa : x ≤ a) : φ c + (φ a - φ c) / (a - c) * (x - c) ≤ φ x := by
  have h := Chooser.chord_of_concave hφ hcx hxa
  have hac : 0 < a - c := by linarith
  rw [div_mul_eq_mul_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hac]
  linarith

theorem two_point {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ}
    (hφ : Chooser φ) {X Y : σ → ℝ} {a c : ℝ} (hca : c ≤ a) (hY : ∀ s ∈ S, Y s = a ∨ Y s = c)
    (hX : ∀ s ∈ S, c ≤ X s ∧ X s ≤ a) (hm : ∑ s ∈ S, π s * Y s ≤ ∑ s ∈ S, π s * X s) :
    ∑ s ∈ S, π s * φ (Y s) ≤ ∑ s ∈ S, π s * φ (X s) := by
  rcases hca.eq_or_lt with h | h
  · refine Finset.sum_le_sum fun s hs => ?_
    have hXs := hX s hs
    have : X s = Y s := by rcases hY s hs with h' | h' <;> rw [h'] <;> linarith [hXs.1, hXs.2]
    rw [this]
  · have hβ : 0 ≤ (φ a - φ c) / (a - c) := div_nonneg (sub_nonneg.2 (hφ.1 hca)) (sub_pos.2 h).le
    have hYL : ∀ s ∈ S, φ (Y s) = φ c + (φ a - φ c) / (a - c) * (Y s - c) := by
      intro s hs
      rcases hY s hs with h' | h' <;> rw [h']
      · rw [div_mul_cancel₀ _ (sub_pos.2 h).ne']; ring
      · ring
    have e : ∀ Z : σ → ℝ, ∑ s ∈ S, π s * (φ c + (φ a - φ c) / (a - c) * (Z s - c)) =
        (φ c - (φ a - φ c) / (a - c) * c) * ∑ s ∈ S, π s +
          (φ a - φ c) / (a - c) * ∑ s ∈ S, π s * Z s := by
      intro Z
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    calc ∑ s ∈ S, π s * φ (Y s) = ∑ s ∈ S, π s * (φ c + (φ a - φ c) / (a - c) * (Y s - c)) :=
          Finset.sum_congr rfl fun s hs => by rw [hYL s hs]
      _ ≤ ∑ s ∈ S, π s * (φ c + (φ a - φ c) / (a - c) * (X s - c)) := by
          rw [e Y, e X]
          have := mul_le_mul_of_nonneg_left hm hβ
          linarith
      _ ≤ ∑ s ∈ S, π s * φ (X s) := Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (chord_le hφ.2 h (hX s hs).1 (hX s hs).2) (hπ s hs)

theorem prefers_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in Filter.atTop,
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) ≤ 0) :
    C.Prefers l' l := by
  refine hsh.mono fun T hT φ hφ => ?_
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  unfold Contract.value
  have h1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b) ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, (C.prob s * C.chance b * φ t +
        k * (C.prob s * C.chance b * (C.welfare l s b - t))) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    have h := mul_le_mul_of_nonneg_left (hk (C.welfare l s b)) (Contract.weight_pos s b).le
    nlinarith
  have h2 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, (C.prob s * C.chance b * φ t +
        k * (C.prob s * C.chance b * (C.welfare l s b - t))) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ t +
        k * ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ t ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l' s b) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hfl s b)) (Contract.weight_pos s b).le
  have h4 : k * ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) ≤ 0 := by
    simpa using mul_le_mul_of_nonneg_left hT hk0
  linarith

theorem value_id_lt_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b) {T : ℕ}
    (hT : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    C.value T id l < C.value T id l' := by
  unfold Contract.value
  have h1 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare l s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * t +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [id]; ring
  have h2 : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * t ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * id (C.welfare l' s b) :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hfl s b) (Contract.weight_pos s b).le
  linarith

theorem superior_of_floor {l' l : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in Filter.atTop,
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    C.Superior l' l :=
  ⟨prefers_of_floor hfl (hsh.mono fun _ h => h.le), id, chooser_id,
    hsh.mono fun _ hT => value_id_lt_of_floor hfl hT⟩

theorem not_superior_of_floor {l l' : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l s b)
    (hlow : ∃ s b, C.welfare l' s b < t) : ¬ C.Superior l' l := by
  rintro ⟨hpref, -⟩
  obtain ⟨s₀, b₀, hb₀⟩ := hlow
  have hev := hpref.apply (fun x => min x t) (chooser_min t)
  obtain ⟨T, hT⟩ := (hev.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have key : C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s b).le
      dsimp only
      rw [min_eq_right (hfl s b)]
      exact min_le_right _ _
    · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, W.mem_upto.2 hT.2, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s₀ b).le
        dsimp only
        rw [min_eq_right (hfl s₀ b)]
        exact min_le_right _ _
      · refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
        dsimp only
        rw [min_eq_right (hfl s₀ b₀), min_eq_left hb₀.le]
        exact hb₀
  exact absurd hT.1 (not_le.2 key)

theorem justified_of_floor {l : C.Law} {t : ℝ}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l := by
  refine ⟨h.1, fun l' hl' hsup => ?_⟩
  by_cases hfl : ∀ s b, t ≤ C.welfare l' s b
  · exact h.2.2 l' hl' hfl hsup
  · push Not at hfl
    exact not_superior_of_floor h.2.1 hfl hsup

noncomputable def taken (C : Contract W) (l : C.Law) (s : C.State) (p : Place) (n : ℕ) : ℝ :=
  ∑ b ∈ World.atGen W p n, C.share l s b

theorem taken_le_use (l : C.Law) (s : C.State) (p : Place) (n : ℕ) : taken C l s p n ≤ C.use l s p n :=
  C.budget l s p n _ fun _ hb => (Finset.mem_filter.1 hb).2

theorem copies_mul_chance (b : W.Being) : (copies b : ℝ) * C.chance b = C.standing (W.lineage b) := by
  rw [← C.standing_split, copies,
    Finset.sum_congr rfl (fun c hc => C.copies_equal c b ((Set.Finite.mem_toFinset _).1 hc)),
    Finset.sum_const, nsmul_eq_mul]

def Suitable (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ∃ s b, C.welfare (C.without l m) s b < C.welfare l s b

def NotRejected (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ¬ C.Superior (C.without l m) l

def ProportionateV (C : Contract W) (l : C.Law) : Prop :=
  ∀ m, C.inForce l m →
    Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧ NotRejected C l m

def EqualRightsAmong (C : Contract W) (alike : W.Being → W.Being → Prop) (l : C.Law) : Prop :=
  ∀ r b b', W.capable b r → W.capable b' r → alike b b' → (C.holds l b r ↔ C.holds l b' r)

def Alike (C : Contract W) (l : C.Law) (b b' : W.Being) : Prop :=
  C.chance b = C.chance b' ∧ ∀ s d, C.power l s d (.inl b) = C.power l s d (.inl b')

def negS (C : Contract W) (l : C.Law) : C.State → W.Being → ℝ := fun s b => - C.suffering l s b

open Classical in

structure SwapOf (C : Contract W) (b b' : W.Being) where
  act : C.Law ≃ C.Law
  τ : C.State ≃ C.State
  prob_τ : ∀ s, C.prob (τ s) = C.prob s
  capable_σ : ∀ r, W.capable b r ↔ W.capable b' r
  feasible_act : ∀ l, act l ∈ C.feasible ↔ l ∈ C.feasible
  welfare_act : ∀ l s c, C.welfare (act l) (τ s) c = C.welfare l s (Equiv.swap b b' c)
  suffering_act : ∀ l s c, C.suffering (act l) (τ s) c = C.suffering l s (Equiv.swap b b' c)
  holds_act : ∀ l c r, C.holds (act l) c r ↔ C.holds l (Equiv.swap b b' c) r
  power_act : ∀ l s d c, C.power (act l) (τ s) d (.inl c) = C.power l s d (.inl (Equiv.swap b b' c))

end Contract

namespace AlikeReading

open Contract

variable {W : World} {X Y : Type*}

structure ObsLaw {C C' : Contract W} (O : C.Law → C.State → W.Being → X) (O' : C'.Law → C'.State → W.Being → X)
    (π : Equiv.Perm W.Being) (γ : C.State → C'.State → ℝ) (l : C.Law) (l' : C'.Law) : Prop where
  holds : ∀ c r, C'.holds l' c r ↔ C.holds l (π c) r
  obs : ∀ s s', 0 < γ s s' → ∀ c, O' l' s' c = O l s (π c)

structure ObsMatch {C C' : Contract W} (O : C.Law → C.State → W.Being → X) (O' : C'.Law → C'.State → W.Being → X)
    (π : Equiv.Perm W.Being) where
  γ : C.State → C'.State → ℝ
  nonneg : ∀ s s', 0 ≤ γ s s'
  left : ∀ s, ∑ s' ∈ C'.states, γ s s' = C.prob s
  right : ∀ s', ∑ s ∈ C.states, γ s s' = C'.prob s'
  fwd : ∀ l ∈ C.feasible, ∃ l' ∈ C'.feasible, ObsLaw O O' π γ l l'
  bwd : ∀ l' ∈ C'.feasible, ∃ l ∈ C.feasible, ObsLaw O O' π γ l l'

namespace ObsMatch

variable {C C' C'' : Contract W} {O : C.Law → C.State → W.Being → X} {O' : C'.Law → C'.State → W.Being → X}
  {O'' : C''.Law → C''.State → W.Being → X} {π ρ : Equiv.Perm W.Being}

theorem sum_eq (m : ObsMatch O O' π) {f : C.State → ℝ} {g : C'.State → ℝ}
    (h : ∀ s s', 0 < m.γ s s' → g s' = f s) :
    ∑ s' ∈ C'.states, C'.prob s' * g s' = ∑ s ∈ C.states, C.prob s * f s := by
  simp only [← m.right, ← m.left, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rcases (m.nonneg s s').eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · rw [h s s' h0]

theorem exists_left (m : ObsMatch O O' π) (s' : C'.State) : ∃ s, 0 < m.γ s s' := by
  by_contra h
  push Not at h
  have := m.right s'
  rw [Finset.sum_eq_zero fun s _ => le_antisymm (h s) (m.nonneg s s')] at this
  exact (C'.prob_pos s').ne this

open Classical in

noncomputable def refl (O : C.Law → C.State → W.Being → X) : ObsMatch O O (Equiv.refl _) where
  γ s s' := if s' = s then C.prob s else 0
  nonneg s s' := by split_ifs; exacts [(C.prob_pos s).le, le_rfl]
  left s := by rw [Finset.sum_ite_eq' C.states s fun _ => C.prob s, ite_eq_left (C.mem_states _)]
  right s' := by
    rw [Finset.sum_ite_eq C.states s' fun s => C.prob s, ite_eq_left (C.mem_states _)]
  fwd l hl := ⟨l, hl, fun _ _ => Iff.rfl, fun s s' hs c => by
    obtain rfl : s' = s := by by_contra h; rw [ite_eq_right h] at hs; exact lt_irrefl _ hs
    rfl⟩
  bwd l hl := ⟨l, hl, fun _ _ => Iff.rfl, fun s s' hs c => by
    obtain rfl : s' = s := by by_contra h; rw [ite_eq_right h] at hs; exact lt_irrefl _ hs
    rfl⟩

def symm (m : ObsMatch O O' π) : ObsMatch O' O π.symm where
  γ s' s := m.γ s s'
  nonneg _ _ := m.nonneg _ _
  left := m.right
  right := m.left
  fwd l' hl' := by
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, fun c r => by simpa using (h.holds (π.symm c) r).symm,
      fun s s' hs c => by simpa using (h.obs s' s hs (π.symm c)).symm⟩
  bwd l hl := by
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', fun c r => by simpa using (h.holds (π.symm c) r).symm,
      fun s s' hs c => by simpa using (h.obs s' s hs (π.symm c)).symm⟩

noncomputable def glue (m : ObsMatch O O' π) (n : ObsMatch O' O'' ρ) (s : C.State) (s'' : C''.State) : ℝ :=
  ∑ s' ∈ C'.states, m.γ s s' * n.γ s' s'' / C'.prob s'

theorem glue_pos (m : ObsMatch O O' π) (n : ObsMatch O' O'' ρ) {s : C.State} {s'' : C''.State}
    (h : 0 < glue m n s s'') : ∃ s', 0 < m.γ s s' ∧ 0 < n.γ s' s'' := by
  by_contra hn
  push Not at hn
  refine h.ne' (Finset.sum_eq_zero fun s' _ => ?_)
  rcases (m.nonneg s s').eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [le_antisymm (hn s' h0) (n.nonneg s' s'')]; simp

noncomputable def trans (m : ObsMatch O O' π) (n : ObsMatch O' O'' ρ) : ObsMatch O O'' (ρ.trans π) where
  γ := glue m n
  nonneg s s'' := Finset.sum_nonneg fun s' _ =>
    div_nonneg (mul_nonneg (m.nonneg _ _) (n.nonneg _ _)) (C'.prob_pos s').le
  left s := by
    unfold glue
    rw [Finset.sum_comm, ← m.left s]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, n.left, mul_div_assoc, div_self (C'.prob_pos s').ne', mul_one]
  right s'' := by
    unfold glue
    rw [Finset.sum_comm, ← n.right s'']
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, m.right, mul_comm, mul_div_assoc, div_self (C'.prob_pos s').ne', mul_one]
  fwd l hl := by
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    obtain ⟨l'', hl'', h'⟩ := n.fwd l' hl'
    refine ⟨l'', hl'', fun c r => (h'.holds c r).trans (h.holds (ρ c) r), fun s s'' hs c => ?_⟩
    obtain ⟨s', h1, h2⟩ := glue_pos m n hs
    exact (h'.obs s' s'' h2 c).trans (h.obs s s' h1 (ρ c))
  bwd l'' hl'' := by
    obtain ⟨l', hl', h'⟩ := n.bwd l'' hl''
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    refine ⟨l, hl, fun c r => (h'.holds c r).trans (h.holds (ρ c) r), fun s s'' hs c => ?_⟩
    obtain ⟨s', h1, h2⟩ := glue_pos m n hs
    exact (h'.obs s' s'' h2 c).trans (h.obs s s' h1 (ρ c))

def map (f : X → Y) (m : ObsMatch O O' π) : ObsMatch (fun l s c => f (O l s c)) (fun l s c => f (O' l s c)) π where
  γ := m.γ
  nonneg := m.nonneg
  left := m.left
  right := m.right
  fwd l hl := by
    obtain ⟨l', hl', h⟩ := m.fwd l hl
    exact ⟨l', hl', h.holds, fun s s' hs c => congrArg f (h.obs s s' hs c)⟩
  bwd l' hl' := by
    obtain ⟨l, hl, h⟩ := m.bwd l' hl'
    exact ⟨l, hl, h.holds, fun s s' hs c => congrArg f (h.obs s s' hs c)⟩

end ObsMatch

variable {C : Contract W}

open Classical in

def AlikeO (O : C.Law → C.State → W.Being → X) (b b' : W.Being) : Prop :=
  C.chance b = C.chance b' ∧ (∀ r, W.capable b r ↔ W.capable b' r) ∧ Nonempty (ObsMatch O O (Equiv.swap b b'))

section Equivalence

variable {O : C.Law → C.State → W.Being → X}

open Classical in
theorem alikeO_refl (b : W.Being) : AlikeO O b b :=
  ⟨rfl, fun _ => Iff.rfl, ⟨by rw [Equiv.swap_self]; exact ObsMatch.refl O⟩⟩

open Classical in
theorem AlikeO.symm {b b' : W.Being} (h : AlikeO O b b') : AlikeO O b' b :=
  ⟨h.1.symm, fun r => (h.2.1 r).symm, ⟨by rw [Equiv.swap_comm]; exact h.2.2.some⟩⟩

open Classical in
theorem AlikeO.trans {a b c : W.Being} (h : AlikeO O a b) (h' : AlikeO O b c) : AlikeO O a c := by
  refine ⟨h.1.trans h'.1, fun r => (h.2.1 r).trans (h'.2.1 r), ?_⟩
  by_cases hab : a = b
  · subst hab; exact h'.2.2
  by_cases hac : a = c
  · subst hac; exact (alikeO_refl a).2.2
  obtain ⟨m⟩ := h.2.2
  obtain ⟨n⟩ := h'.2.2
  have e : (Equiv.swap b c).trans ((Equiv.swap a b).trans (Equiv.swap b c)) = Equiv.swap a c := by
    ext x
    simp only [Equiv.trans_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  exact ⟨by rw [← e]; exact (n.trans m).trans n⟩

theorem alikeO_equivalence (O : C.Law → C.State → W.Being → X) : Equivalence (AlikeO O) :=
  ⟨alikeO_refl, AlikeO.symm, AlikeO.trans⟩

theorem AlikeO.map (f : X → Y) {b b' : W.Being} (h : AlikeO O b b') : AlikeO (fun l s c => f (O l s c)) b b' :=
  ⟨h.1, h.2.1, h.2.2.map (ObsMatch.map f)⟩

open Classical in

theorem alikeO_congr {C' : Contract W} {O' : C'.Law → C'.State → W.Being → X} (hc : ∀ b, C.chance b = C'.chance b)
    (m : ObsMatch O O' (Equiv.refl _)) (b b' : W.Being) : AlikeO O b b' ↔ AlikeO O' b b' := by
  constructor
  · rintro ⟨h1, h2, ⟨n⟩⟩
    exact ⟨by rw [← hc, ← hc, h1], h2, ⟨(m.symm.trans n).trans m⟩⟩
  · rintro ⟨h1, h2, ⟨n⟩⟩
    exact ⟨by rw [hc, hc, h1], h2, ⟨(m.trans n).trans m.symm⟩⟩

end Equivalence

def obsE (C : Contract W) (l : C.Law) (s : C.State) (c : W.Being) : (ℝ × ℝ) × (Domain → ℝ) :=
  ((C.welfare l s c, C.suffering l s c), fun d => C.power l s d (.inl c))

def obsJ (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) (s : C.State)
    (c : W.Being) : ℝ × ℝ :=
  (A (C.welfare l) s c, A (negS C l) s c)

def AlikeR (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : W.Being → W.Being → Prop :=
  AlikeO fun l s c => (obsE C l s c, obsJ C A l s c)

theorem alikeR_equivalence (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) :
    Equivalence (AlikeR C A) := alikeO_equivalence _

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem AlikeR.exPost {b b' : W.Being} (h : AlikeR C A b b') : AlikeR C id b b' :=
  AlikeO.map (fun p : ((ℝ × ℝ) × (Domain → ℝ)) × (ℝ × ℝ) => (p.1, (p.1.1.1, -p.1.1.2))) h

open Classical in

theorem alikeR_id_of_swapOf {b b' : W.Being} (hc : C.chance b = C.chance b') (σ : SwapOf C b b') :
    AlikeR C id b b' := by
  have p : ∀ s s', (0 : ℝ) < (if s' = σ.τ s then C.prob s else 0) → s' = σ.τ s := fun s s' h => by
    by_contra hn; rw [ite_eq_right hn] at h; exact lt_irrefl _ h
  have k : ∀ l, ObsLaw (fun l s c => (obsE C l s c, obsJ C id l s c)) (fun l s c => (obsE C l s c, obsJ C id l s c))
      (Equiv.swap b b') (fun s s' => if s' = σ.τ s then C.prob s else 0) l (σ.act l) := fun l =>
    ⟨σ.holds_act l, fun s s' hs c => by
      rw [p s s' hs]
      simp only [obsE, obsJ, negS, id, σ.welfare_act, σ.suffering_act, σ.power_act]⟩
  refine ⟨hc, σ.capable_σ, ⟨⟨fun s s' => if s' = σ.τ s then C.prob s else 0, fun s s' => ?_, fun s => ?_, fun s' => ?_,
    fun l hl => ⟨σ.act l, (σ.feasible_act l).2 hl, k l⟩, fun l' hl' => ⟨σ.act.symm l', ?_, ?_⟩⟩⟩⟩
  · split_ifs; exacts [(C.prob_pos s).le, le_rfl]
  · rw [Finset.sum_ite_eq' C.states (σ.τ s) fun _ => C.prob s, ite_eq_left (C.mem_states _)]
  · rw [Finset.sum_eq_single (σ.τ.symm s') (fun s _ hs => ite_eq_right fun h => hs (by rw [h]; simp))
      fun h => absurd (C.mem_states _) h, ite_eq_left (by simp), ← σ.prob_τ, Equiv.apply_symm_apply]
  · rw [← σ.feasible_act, Equiv.apply_symm_apply]; exact hl'
  · have := k (σ.act.symm l'); rwa [Equiv.apply_symm_apply] at this

structure Coupling (C : Contract W) where
  γ : C.State → C.State → ℝ
  nonneg : ∀ s s', 0 ≤ γ s s'
  left : ∀ s, ∑ s' ∈ C.states, γ s s' = C.prob s
  right : ∀ s', ∑ s ∈ C.states, γ s s' = C.prob s'

open Classical in

def CounterpartO (O : C.Law → C.State → W.Being → X) (b b' : W.Being) (l l' : C.Law) : Prop :=
  ∃ m : Coupling C, ObsLaw O O (Equiv.swap b b') m.γ l l'

def AlikeAtO (O : C.Law → C.State → W.Being → X) (l : C.Law) (b b' : W.Being) : Prop :=
  C.chance b = C.chance b' ∧ (∀ r, W.capable b r ↔ W.capable b' r) ∧ ∃ l' ∈ C.feasible, CounterpartO O b b' l l'

def AlikeAt (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) :
    W.Being → W.Being → Prop := AlikeAtO (fun l s c => (obsE C l s c, obsJ C A l s c)) l

theorem AlikeAtO.map (f : X → Y) {O : C.Law → C.State → W.Being → X} {l : C.Law} {b b' : W.Being}
    (h : AlikeAtO O l b b') : AlikeAtO (fun l s c => f (O l s c)) l b b' := by
  obtain ⟨h1, h2, k, hk, m, hm⟩ := h
  exact ⟨h1, h2, k, hk, m, hm.holds, fun s s' hs c => congrArg f (hm.obs s s' hs c)⟩

theorem AlikeR.alikeAt {b b' : W.Being} (h : AlikeR C A b b') {l : C.Law} (hl : l ∈ C.feasible) : AlikeAt C A l b b' := by
  obtain ⟨h1, h2, ⟨m⟩⟩ := h
  obtain ⟨k, hk, hm⟩ := m.fwd l hl
  exact ⟨h1, h2, k, hk, ⟨m.γ, m.nonneg, m.left, m.right⟩, hm⟩

theorem AlikeAt.exPost {l : C.Law} {b b' : W.Being} (h : AlikeAt C A l b b') : AlikeAt C id l b b' :=
  AlikeAtO.map (fun p : ((ℝ × ℝ) × (Domain → ℝ)) × (ℝ × ℝ) => (p.1, (p.1.1.1, -p.1.1.2))) h

def RightsTestR (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) : Prop :=
  EqualRightsAmong C (AlikeAt C A l) l

theorem rightsTestR_of_id {l : C.Law} (h : RightsTestR C id l) : RightsTestR C A l :=
  fun r b b' hb hb' hal => h r b b' hb hb' hal.exPost

def TiedAlike (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (a b : C.Law) : Prop :=
  ∀ r x y, W.capable x r → W.capable y r → ¬ (C.holds a x r ↔ C.holds a y r) → (AlikeAt C A a x y ↔ AlikeAt C A b x y)

theorem TiedAlike.of_uniform {a b : C.Law}
    (h : ∀ r x y, W.capable x r → W.capable y r → (C.holds a x r ↔ C.holds a y r)) : TiedAlike C A a b :=
  fun r x y hx hy hn => absurd (h r x y hx hy) hn

theorem rightsTestR_congr {a b : C.Law} (h : ∀ x r, C.holds a x r ↔ C.holds b x r) (hal : TiedAlike C A a b) :
    RightsTestR C A a ↔ RightsTestR C A b := by
  constructor
  · intro ha r x y hx hy hxy
    rw [← h, ← h]
    by_contra hn
    exact hn (ha r x y hx hy ((hal r x y hx hy hn).2 hxy))
  · intro hb r x y hx hy hxy
    by_contra hn
    exact hn (by rw [h, h]; exact hb r x y hx hy ((hal r x y hx hy hn).1 hxy))

theorem not_rightsTestR_of_alike {l : C.Law} {r : W.Right} {b b' : W.Being} (hal : AlikeAt C A l b b')
    (hb : W.capable b r) (hb' : W.capable b' r) (h : C.holds l b r) (h' : ¬ C.holds l b' r) : ¬ RightsTestR C A l :=
  fun hR => h' ((hR r b b' hb hb' hal).1 h)

theorem rightsTestR_of_same_holds {l : C.Law}
    (h : ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)) : RightsTestR C A l :=
  fun r b b' hb hb' _ => h r b b' hb hb'

end AlikeReading

namespace Contract

export AlikeReading (AlikeR AlikeAt RightsTestR)

variable {W : World} {C : Contract W}

def AlikeV (C : Contract W) (b b' : W.Being) : Prop := AlikeReading.AlikeR C id b b'

theorem alikeV_of_swapOf {b b' : W.Being} (hc : C.chance b = C.chance b') (σ : SwapOf C b b') : AlikeV C b b' :=
  AlikeReading.alikeR_id_of_swapOf hc σ

theorem _root_.Lex.AlikeReading.AlikeR.alikeV {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {b b' : W.Being}
    (h : AlikeReading.AlikeR C A b b') : AlikeV C b b' := AlikeReading.AlikeR.exPost h

def CheckedH (C : Contract W) (holder : C.Office → W.Being) (l : C.Law) : Prop :=
  (∀ o, ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l)

theorem CheckedH.checked {holder : C.Office → W.Being} {l : C.Law} (h : CheckedH C holder l) : C.Checked l :=
  ⟨fun o => (h.1 o).imp fun _ ho => ⟨fun e => ho.1 (congrArg holder e), ho.2⟩,
    fun a ha => (h.2.1 a ha).imp fun _ ⟨o', ho⟩ => ⟨o', fun e => ho.1 (congrArg holder e), ho.2⟩, h.2.2⟩

def AsWell (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (l : C.Law) (t : C.Task)
    (j k : C.Level) : Prop :=
  C.Prefers (move l t j) (move l t k)

def Capable (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)
    (j : C.Level) (t : C.Task) : Prop :=
  C.affected t ⊆ C.scope j ∧ can j t ∧
    ∀ l ∈ C.feasible, ∀ k, C.smaller j k → can k t → AsWell C move l t j k

def SubsidiaryCapable (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law)
    (can : C.Level → C.Task → Prop) (l : C.Law) : Prop :=
  ∀ t, Capable C move can (C.assigned l t) t ∧ ∀ j, C.smaller j (C.assigned l t) → ¬ Capable C move can j t

noncomputable def expSuffering (C : Contract W) (l : C.Law) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * C.suffering l s b

def ProtectsExAnte (C : Contract W) (l : C.Law) : Prop :=
  ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨
      ∃ b', expSuffering C l b' < expSuffering C l' b' ∧ expSuffering C l b ≤ expSuffering C l' b'

noncomputable def valueP (C : Contract W) (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (w s b)

def PrefersP (C : Contract W) (w w' : C.State → W.Being → ℝ) : Prop :=
  ∀ᶠ T in Filter.atTop, ∀ φ, Chooser φ → valueP C T φ w' ≤ valueP C T φ w

def SuperiorP (C : Contract W) (w w' : C.State → W.Being → ℝ) : Prop :=
  PrefersP C w w' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in Filter.atTop, valueP C T φ w' < valueP C T φ w

theorem PrefersP.apply {C : Contract W} {w w' : C.State → W.Being → ℝ} (h : PrefersP C w w') (φ : ℝ → ℝ)
    (hφ : Chooser φ) : ∀ᶠ T in Filter.atTop, valueP C T φ w' ≤ valueP C T φ w :=
  h.mono fun _ hT => hT φ hφ

theorem PrefersP.of_forall {C : Contract W} {w w' : C.State → W.Being → ℝ}
    (h : ∀ T φ, Chooser φ → valueP C T φ w' ≤ valueP C T φ w) : PrefersP C w w' :=
  Filter.Eventually.of_forall fun T φ hφ => h T φ hφ

def VPrefers (C : Contract W) (l l' : C.Law) : Prop := PrefersP C (negS C l) (negS C l')

def VSuperior (C : Contract W) (l l' : C.Law) : Prop := SuperiorP C (negS C l) (negS C l')

def ConsentExcused (C : Contract W) (l l' : C.Law) : Prop :=
  ∀ s b, C.suffering l' s b < C.suffering l s b → C.consents l s b

def VeiledProtects (C : Contract W) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, VSuperior C l' l → ConsentExcused C l l'

theorem valueP_le_of_le {C : Contract W} {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w' s b ≤ w s b) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (T : ℕ) : valueP C T φ w' ≤ valueP C T φ w :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (weight_pos s b).le

theorem not_vSuperior_of_le {C : Contract W} {l l' : C.Law} (h : ∀ s b, C.suffering l s b ≤ C.suffering l' s b) :
    ¬ VSuperior C l' l := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  exact absurd (valueP_le_of_le (w := negS C l) (w' := negS C l') (fun s b => neg_le_neg (h s b)) hφ T)
    (not_le.2 hT)

theorem veiledProtects_of_le {C : Contract W} {l : C.Law}
    (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering l' s b) : VeiledProtects C l :=
  fun l' hl' hs => (not_vSuperior_of_le (h l' hl') hs).elim

theorem veiledProtects_of_not {C : Contract W} {l : C.Law} (h : ∀ l' ∈ C.feasible, ¬ VSuperior C l' l) :
    VeiledProtects C l :=
  fun l' hl' hs => (h l' hl' hs).elim

theorem veiledProtects_of_consent {C : Contract W} {l : C.Law}
    (h : ∀ l' ∈ C.feasible, ConsentExcused C l l') : VeiledProtects C l :=
  fun l' hl' _ => h l' hl'

theorem not_veiledProtects {C : Contract W} {l l' : C.Law} (hl' : l' ∈ C.feasible) (hs : VSuperior C l' l)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering l' s₀ x < C.suffering l s₀ x) (hc : ¬ C.consents l s₀ x) :
    ¬ VeiledProtects C l :=
  fun h => hc (h l' hl' hs s₀ x hx)

theorem consentExcused_iff {C : Contract W} {l l' : C.Law}
    (hnc : ∀ s b, C.suffering l' s b < C.suffering l s b → ¬ C.consents l s b) :
    (VSuperior C l' l → ConsentExcused C l l') ↔ ¬ VSuperior C l' l := by
  refine ⟨fun h hs => ?_, fun h hs => (h hs).elim⟩
  by_cases hex : ∃ s b, C.suffering l' s b < C.suffering l s b
  · obtain ⟨s, b, hlt⟩ := hex
    exact hnc s b hlt (h hs s b hlt)
  · push_neg at hex
    exact not_vSuperior_of_le hex hs

theorem veiledProtects_iff_of_noConsent {C : Contract W} {l : C.Law} (hnc : ∀ s b, ¬ C.consents l s b) :
    VeiledProtects C l ↔ ∀ l' ∈ C.feasible, ¬ VSuperior C l' l :=
  ⟨fun h l' hl' => (consentExcused_iff fun s b _ => hnc s b).1 (h l' hl'),
    fun h l' hl' => (consentExcused_iff fun s b _ => hnc s b).2 (h l' hl')⟩

theorem veiledProtects_of_zero {C : Contract W} {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) :
    VeiledProtects C l :=
  veiledProtects_of_le fun l' _ s b => by rw [h s b]; exact C.suffering_nonneg l' s b

theorem vSuperior_of_lt {C : Contract W} {l l' : C.Law} (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering l' s₀ x < C.suffering l s₀ x) : VSuperior C l' l := by
  refine ⟨PrefersP.of_forall fun T φ hφ =>
    valueP_le_of_le (w := negS C l') (w' := negS C l) (fun s b => neg_le_neg (hle s b)) hφ T, id, chooser_id, ?_⟩
  refine Filter.eventually_atTop.2 ⟨W.gen x, fun T hT => ?_⟩
  unfold valueP negS
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (neg_le_neg (hle s' c)) (weight_pos s' c).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (neg_le_neg (hle s₀ c)) (weight_pos s₀ c).le) ?_
  exact ⟨x, W.mem_upto.2 hT, mul_lt_mul_of_pos_left (neg_lt_neg hx) (weight_pos s₀ x)⟩

theorem not_veiledProtects_of_lt {C : Contract W} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b) {s₀ : C.State} {x : W.Being}
    (hx : C.suffering l' s₀ x < C.suffering l s₀ x) (hc : ¬ C.consents l s₀ x) : ¬ VeiledProtects C l :=
  not_veiledProtects hl' (vSuperior_of_lt hle hx) hx hc

theorem not_vSuperior_of_id {C : Contract W} {l l' : C.Law}
    (hg : ∀ s b, C.welfare l s b + C.suffering l s b = C.welfare l' s b + C.suffering l' s b)
    (h : ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l) : ¬ VSuperior C l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := (hp.and h).exists
  have e : valueP C T id (negS C l') - valueP C T id (negS C l) = C.value T id l' - C.value T id l := by
    unfold valueP value negS
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [id]
    rw [← mul_sub, ← mul_sub]
    congr 1
    linarith [hg s b]
  have := h1 id chooser_id
  linarith

theorem not_vSuperior_of_expect {C : Contract W} {l l' : C.Law}
    (hg : ∀ s b, C.welfare l s b + C.suffering l s b = C.welfare l' s b + C.suffering l' s b)
    (hle : ∀ b, expect C id l' b ≤ expect C id l b) (hlt : ∃ b, expect C id l' b < expect C id l b) :
    ¬ VSuperior C l' l := by
  refine not_vSuperior_of_id hg ?_
  obtain ⟨b₀, hb₀⟩ := hlt
  refine (Filter.eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  rw [value_eq, value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩

theorem negS_eq_welfare {C : Contract W} {l : C.Law} (h : ∀ s b, C.welfare l s b = - C.suffering l s b) :
    negS C l = fun s b => C.welfare l s b := by
  funext s b
  simp only [negS, h s b]

theorem vSuperior_iff_superior_of_neg {C : Contract W} (h : ∀ l s b, C.welfare l s b = - C.suffering l s b)
    {l l' : C.Law} : VSuperior C l l' ↔ C.Superior l l' := by
  unfold VSuperior
  rw [negS_eq_welfare (h l), negS_eq_welfare (h l')]
  rfl

theorem veiledProtects_of_justified_of_neg {C : Contract W} (h : ∀ l s b, C.welfare l s b = - C.suffering l s b)
    {l : C.Law} (hj : C.Justified l) : VeiledProtects C l :=
  fun l' hl' hs => (hj.2 l' hl' ((vSuperior_iff_superior_of_neg h).1 hs)).elim

theorem vSuperior_irrefl {C : Contract W} (l : C.Law) : ¬ VSuperior C l l := by
  rintro ⟨-, φ, -, h⟩
  obtain ⟨T, hT⟩ := h.exists
  exact lt_irrefl _ hT

theorem vSuperior_asymm {C : Contract W} {l l' : C.Law} (h : VSuperior C l l') : ¬ VSuperior C l' l := by
  rintro ⟨h1, -⟩
  obtain ⟨-, φ, hφ, h2⟩ := h
  obtain ⟨T, hT, hT'⟩ := (h1.and h2).exists
  exact absurd (hT φ hφ) (not_le.2 hT')

theorem vSuperior_trans {C : Contract W} {l₁ l₂ l₃ : C.Law} (h₁ : VSuperior C l₁ l₂) (h₂ : VSuperior C l₂ l₃) :
    VSuperior C l₁ l₃ := by
  obtain ⟨p₁, φ, hφ, s₁⟩ := h₁
  obtain ⟨p₂, -⟩ := h₂
  refine ⟨(p₁.and p₂).mono fun T hT ψ hψ => (hT.2 ψ hψ).trans (hT.1 ψ hψ), φ, hφ, ?_⟩
  exact (s₁.and p₂).mono fun T hT => lt_of_le_of_lt (hT.2 φ hφ) hT.1

theorem not_vSuperior_of_eq {C : Contract W} {l l' : C.Law} (h : ∀ s b, C.suffering l s b = C.suffering l' s b) :
    ¬ VSuperior C l l' :=
  not_vSuperior_of_le fun s b => (h s b).ge

theorem exists_veiledProtects {C : Contract W} (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l ∈ C.feasible, VeiledProtects C l := by
  have : Finite C.feasible := hfin.to_subtype
  let r : C.feasible → C.feasible → Prop := fun a b => VSuperior C a.1 b.1
  have hirr : Std.Irrefl r := ⟨fun a => vSuperior_irrefl a.1⟩
  have htr : IsTrans C.feasible r := ⟨fun a b c hab hbc => vSuperior_trans hab hbc⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨l₀, hl₀⟩, trivial⟩
  exact ⟨m.1, m.2, fun l' hl' hs => (hm ⟨l', hl'⟩ trivial hs).elim⟩

theorem veiled_pair {C : Contract W} {l l' : C.Law} (hf : ∀ k ∈ C.feasible, k = l ∨ k = l') (hl' : l' ∈ C.feasible)
    (hnc : ∀ s b, C.suffering l' s b < C.suffering l s b → ¬ C.consents l s b) :
    VeiledProtects C l ↔ ¬ VSuperior C l' l := by
  refine ⟨fun h => (consentExcused_iff hnc).1 (h l' hl'), fun h k hk hs => ?_⟩
  rcases hf k hk with rfl | rfl
  · exact (vSuperior_irrefl _ hs).elim
  · exact (h hs).elim

open Classical in

noncomputable def judged (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    C.State → W.Being → ℝ :=
  fun s c => if c = b ∧ compt s b then max (C.welfare l' s c) (C.welfare l s c) else C.welfare l' s c

structure IsLift (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) : Prop where
  frees : ∀ l b x, C.free (lift l b x) b x
  keeps : ∀ l b x c y, C.free l c y → C.free (lift l b x) c y

structure ExactLift (C : Contract W) (l : C.Law) (b : W.Being) (x : W.Liberty) (l' : C.Law) : Prop where
  frees : C.free l' b x
  free_else : ∀ c y, ¬ (c = b ∧ y = x) → (C.free l' c y ↔ C.free l c y)
  holds_eq : ∀ c r, C.holds l' c r ↔ C.holds l c r
  checks_eq : ∀ o o', C.checks l' o o' ↔ C.checks l o o'
  needs_eq : ∀ a, C.needs l' a = C.needs l a
  assigned_eq : ∀ t, C.assigned l' t = C.assigned l t
  inForce_eq : ∀ m, C.inForce l' m ↔ C.inForce l m

structure SameProvisions (C : Contract W) (l₁ l₂ : C.Law) : Prop where
  free_eq : ∀ c y, C.free l₁ c y ↔ C.free l₂ c y
  holds_eq : ∀ c r, C.holds l₁ c r ↔ C.holds l₂ c r
  checks_eq : ∀ o o', C.checks l₁ o o' ↔ C.checks l₂ o o'
  needs_eq : ∀ a, C.needs l₁ a = C.needs l₂ a
  assigned_eq : ∀ t, C.assigned l₁ t = C.assigned l₂ t
  inForce_eq : ∀ m, C.inForce l₁ m ↔ C.inForce l₂ m

def ProvisionsComplete (C : Contract W) : Prop :=
  ∀ l₁ ∈ C.feasible, ∀ l₂ ∈ C.feasible, SameProvisions C l₁ l₂ → C.welfare l₁ = C.welfare l₂

def ExAnteFreedom (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l)

def ExAnteFreedomStrict (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ¬ PrefersP C (judged C compt l (lift l b x) b) (C.welfare l)

def WeighedFreedom (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt l (lift l b x) b) ≤ C.value T id l

def ProtectsEnvForGood (C : Contract W) (l : C.Law) : Prop :=
  ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in Filter.atTop, C.env l s .earth n ≤ C.env l s .earth 0 - δ

def Floor (C : Contract W) (t : ℝ) (l : C.Law) : Prop :=
  ∀ s b, t ≤ C.welfare l s b

end Contract

structure PresentEnv {W : World} (C : Contract W) (e0 : ℝ) : Prop where
  present : ∀ l s, C.env l s .earth 0 = e0

structure Liberties {W : World} (C : Contract W) where
  lift : C.Law → W.Being → W.Liberty → C.Law
  isLift : C.IsLift lift
  competent : C.State → W.Being → Prop

  exact : ∀ l b x, ¬ C.free l b x → lift l b x ∈ C.feasible → C.ExactLift l b x (lift l b x)

  feasible_of_exact : ∀ l b x, l ∈ C.feasible → ¬ C.free l b x → ∀ l' ∈ C.feasible, C.ExactLift l b x l' → lift l b x ∈ C.feasible

structure Holders {W : World} (C : Contract W) where
  holder : C.Office → W.Being
  holder_actor : ∀ o, W.actor (holder o)

structure Levels {W : World} (C : Contract W) where
  move : C.Law → C.Task → C.Level → C.Law
  move_assigned : ∀ l t j, C.assigned (move l t j) t = j
  can : C.Level → C.Task → Prop
  seat : C.Level → Place

structure Announcements {W : World} (C : Contract W) where
  Ann : Type
  ann : C.Law → Ann

structure Control {W : World} (C : Contract W) where
  owner : W.Being ⊕ W.Entity → W.Being
  owner_member : ∀ e, owner (.inr e) ∈ W.members e

def Control.Same {W : World} {C : Contract W} (K : Control C) (b b' : W.Being) : Prop :=
  W.lineage b = W.lineage b' ∨ K.owner (.inl b) = K.owner (.inl b')

theorem Control.same_refl {W : World} {C : Contract W} (K : Control C) (b : W.Being) : K.Same b b :=
  Or.inl rfl

theorem Control.same_symm {W : World} {C : Contract W} (K : Control C) {b b' : W.Being} (h : K.Same b b') :
    K.Same b' b :=
  h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm

theorem Control.ne_of_not_same {W : World} {C : Contract W} (K : Control C) {b b' : W.Being}
    (h : ¬ K.Same b b') : b ≠ b' := fun e => h (e ▸ K.same_refl b)

structure Institutions {W : World} (C : Contract W) extends Liberties C, Holders C, Levels C, Announcements C,
    Control C

structure PrinciplesV2 {W : World} (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where
  equal_rights : C.EqualRightsAmong C.AlikeV l
  proportionality : C.ProportionateV l
  checks_and_balances : C.CheckedH I.holder l
  subsidiarity : C.SubsidiaryCapable I.move I.can l
  protection_from_suffering : C.ProtectsExAnte l
  efficiency : C.Efficient l
  freedom : C.ExAnteFreedom I.competent I.lift l
  environment : C.ProtectsEnvForGood l

namespace Contract

variable {W : World} {C : Contract W}

def filterOr (C : Contract W) (S : Set C.Law) (P : C.Law → Prop) : Set C.Law :=
  {l | l ∈ S ∧ (P l ∨ ∀ l' ∈ S, ¬ P l')}

theorem filterOr_subset (S : Set C.Law) (P : C.Law → Prop) : filterOr C S P ⊆ S := fun _ h => h.1

theorem mem_filterOr {S : Set C.Law} {P : C.Law → Prop} {l : C.Law} (hS : l ∈ S) (hP : P l) :
    l ∈ filterOr C S P :=
  ⟨hS, Or.inl hP⟩

theorem filterOr_nonempty {S : Set C.Law} (P : C.Law → Prop) (h : S.Nonempty) : (filterOr C S P).Nonempty := by
  by_cases hP : ∃ l ∈ S, P l
  · obtain ⟨l, hl, hp⟩ := hP
    exact ⟨l, hl, Or.inl hp⟩
  · push Not at hP
    obtain ⟨l, hl⟩ := h
    exact ⟨l, hl, Or.inr hP⟩

theorem filterOr_of_exists {S : Set C.Law} {P : C.Law → Prop} (h : ∃ l ∈ S, P l) {l : C.Law}
    (hl : l ∈ filterOr C S P) : P l :=
  hl.2.resolve_right fun hn => by obtain ⟨l', hl', hp⟩ := h; exact hn l' hl' hp

theorem filterOr_eq_of_not {S : Set C.Law} {P : C.Law → Prop} (h : ¬ ∃ l ∈ S, P l) : filterOr C S P = S := by
  ext l
  refine ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inr fun l' hl' hp => h ⟨l', hl', hp⟩⟩⟩

end Contract

end Lex

namespace Lex

open Filter

namespace Contract

variable {W : World} {C : Contract W}

theorem not_superior_of_lt {l l' : C.Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ᶠ n in Filter.atTop, C.value n φ l' < C.value n φ l) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨n, h1, h2⟩ := ((hp.apply φ hφ).and h).exists
  linarith

theorem not_justified_of_superior {l l' : C.Law} (hl : l ∈ C.feasible) (h : C.Superior l l') :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hl h

theorem not_justified_of_better {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (superior_of_paretoBetter ⟨hle, hlt⟩)

theorem value_id_eq (T : ℕ) (l : C.Law) :
    C.value T id l = ∑ b ∈ W.upto T, C.chance b * C.expWelfare l b := by
  rw [value_eq]
  rfl

theorem copies_of_single {b : W.Being} (hs : W.Single b) : copies b = 1 := by
  unfold copies
  rw [Finset.card_eq_one]
  refine ⟨b, Finset.ext fun b' => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
  constructor
  · intro h
    exact hs b' h
  · rintro rfl
    rfl

theorem copies_eq_one_iff {b : W.Being} : copies b = 1 ↔ W.Single b := by
  refine ⟨fun h b' hb' => ?_, copies_of_single⟩
  unfold copies at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have h1 : b' ∈ (W.finite_lineage (W.lineage b)).toFinset := by simpa using hb'
  have h2 : b ∈ (W.finite_lineage (W.lineage b)).toFinset := by simp
  rw [ha, Finset.mem_singleton] at h1 h2
  rw [h1, h2]

theorem copies_animal {b : W.Being} (hb : W.kind b = .animal) : copies b = 1 :=
  copies_of_single (W.single_of_animal hb)

theorem chance_eq_of_single {x y : W.Being} (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal)
    (hcx : copies x = 1) (hcy : copies y = 1) : C.chance x = C.chance y := by
  have ex := Contract.copies_mul_chance (C := C) x
  have ey := Contract.copies_mul_chance (C := C) y
  rw [hcx, Nat.cast_one, one_mul] at ex
  rw [hcy, Nat.cast_one, one_mul] at ey
  rw [ex, ey]
  exact C.persons_equal x y hx hy

theorem chance_eq_of_human {x y : W.Being} (hx : W.kind x = .human) (hy : W.kind y = .human) (hsx : W.Single x)
    (hsy : W.Single y) : C.chance x = C.chance y :=
  chance_eq_of_single (by rw [hx]; decide) (by rw [hy]; decide) (copies_of_single hsx) (copies_of_single hsy)

theorem act_ne_of_lt {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {a a' : C.Action} (hlt : C.payoffIf l s b a < C.payoffIf l s b a') : C.act l s b ≠ a := by
  rintro rfl
  exact absurd (C.self_interest l s b hb hs a') (not_le.2 hlt)

theorem exists_selfish {b : W.Being} (hb : W.actor b) : ∃ s, C.selfish s b := by
  classical
  have h1 := C.mostly_selfish b hb
  have h2 : 0 ≤ ∑ s ∈ C.states, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have h3 := h2.trans_lt h1
  obtain ⟨s, hs, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h3.ne')
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

theorem exists_good {b : W.Being} (hb : W.actor b) : ∃ s, ¬ C.bad s b := (C.bad_possible b hb).2

theorem exists_bad {b : W.Being} (hb : W.actor b) : ∃ s, C.bad s b := (C.bad_possible b hb).1

theorem justifiedWithin_of_justified {S : Set C.Law} {l : C.Law} (h : C.Justified l) (hS : l ∈ S) :
    C.JustifiedWithin S l :=
  ⟨h.1, hS, fun l' hl' _ => h.2 l' hl'⟩

theorem not_freestJustified_of_freer {lS lN : C.Law} {b : W.Being} {w : W.Liberty} (hN : C.Justified lN)
    (hkeeps : ∀ c u, C.free lS c u → C.free lN c u) (hfree : C.free lN b w) (hcur : ¬ C.free lS b w) :
    ¬ C.FreestJustified lS := fun h => hcur (h.2 lN hN hkeeps b w hfree)

theorem freestJustified_of_free {l : C.Law} (h : C.Justified l) (hall : ∀ b w, C.free l b w) :
    C.FreestJustified l :=
  ⟨h, fun _ _ _ b w _ => hall b w⟩

theorem chance_mul_copies {W : World} (C : Contract W) (b : W.Being) :
    C.chance b * ((W.finite_lineage (W.lineage b)).toFinset.card : ℝ) = C.standing (W.lineage b) := by
  rw [← C.standing_split, Finset.sum_congr rfl fun b' hb' => C.copies_equal b' b (by simpa using hb'),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem chance_mul_copies_eq {W : World} (C : Contract W) {b b' : W.Being} (hb : W.kind b ≠ .animal)
    (hb' : W.kind b' ≠ .animal) :
    C.chance b * ((W.finite_lineage (W.lineage b)).toFinset.card : ℝ) =
      C.chance b' * ((W.finite_lineage (W.lineage b')).toFinset.card : ℝ) := by
  rw [chance_mul_copies, chance_mul_copies, C.persons_equal b b' hb hb']

theorem gain_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {x g y d : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d)
    (h1 : x ≤ y - d) (h2 : x + g ≤ y) :
    (φ y - φ (y - d)) * g ≤ (φ (x + g) - φ x) * d := by
  have := Chooser.secant_le' hφ (x₁ := x) (y₁ := x + g) (x₂ := y - d) (y₂ := y) (by linarith) (by linarith) h1 h2
  linarith

theorem chooser_incr {φ : ℝ → ℝ} (hφ : Chooser φ) {a b c d : ℝ} (hac : a ≤ c) (hab : a ≤ b)
    (h : b - a = d - c) : φ d - φ c ≤ φ b - φ a := by
  rcases (sub_nonneg.2 hab).eq_or_lt with ht | ht
  · have e1 : b = a := by linarith
    have e2 : d = c := by linarith
    rw [e1, e2]
    simp
  · have hD : 0 < d - a := by linarith
    have hl0 : 0 ≤ (b - a) / (d - a) := div_nonneg ht.le hD.le
    have hl1 : (b - a) / (d - a) ≤ 1 := (div_le_one hD).2 (by linarith)
    have c1 := hφ.2.2 (Set.mem_univ a) (Set.mem_univ d) hl0 (sub_nonneg.2 hl1) (by ring)
    have c2 := hφ.2.2 (Set.mem_univ a) (Set.mem_univ d) (sub_nonneg.2 hl1) hl0 (by ring)
    simp only [smul_eq_mul] at c1 c2
    have hk : (b - a) / (d - a) * (d - a) = b - a := div_mul_cancel₀ _ hD.ne'
    have e1 : (b - a) / (d - a) * a + (1 - (b - a) / (d - a)) * d = c := by
      have : (b - a) / (d - a) * a + (1 - (b - a) / (d - a)) * d = d - (b - a) / (d - a) * (d - a) := by ring
      rw [this, hk]
      linarith
    have e2 : (1 - (b - a) / (d - a)) * a + (b - a) / (d - a) * d = b := by
      have : (1 - (b - a) / (d - a)) * a + (b - a) / (d - a) * d = a + (b - a) / (d - a) * (d - a) := by ring
      rw [this, hk]
      ring
    rw [e1] at c1
    rw [e2] at c2
    linarith

theorem spread_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : a' ≤ b)
    (hsum : a' + b' ≤ a + b) : φ a' + φ b' ≤ φ a + φ b :=
  Chooser.two_point_spread hφ ha hb hsum

theorem sum_pair_le {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hwxy : w x = w y) (hpair : f x + f y ≤ g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b ≤ ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h1 : w x * f x + w y * f y ≤ w x * g x + w y * g y := by
    rw [hwxy, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpair (hw y)
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

theorem sum_pair_lt {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hwxy : w x = w y) (hwy : 0 < w y) (hpair : f x + f y < g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h1 : w x * f x + w y * f y < w x * g x + w y * g y := by
    rw [hwxy, ← mul_add, ← mul_add]
    exact mul_lt_mul_of_pos_left hpair hwy
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

theorem chain_up {f : ℕ → ℝ} {i m : ℕ} (him : i ≤ m) (h : ∀ j, i ≤ j → j < m → f j ≤ f (j + 1)) :
    f i ≤ f m := by
  induction m, him using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih fun j hj hjk => h j hj (by omega)).trans (h k hik (by omega))

theorem chain_down {f : ℕ → ℝ} {m i : ℕ} (hmi : m ≤ i) (h : ∀ j, m ≤ j → j < i → f (j + 1) ≤ f j) :
    f i ≤ f m := by
  induction i, hmi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (h k hmk (by omega)).trans (ih fun j hj hjk => h j hj (by omega))

theorem le_of_steps {f : ℕ → ℝ} {q : ℕ} (h1 : ∀ j < q, f (j + 1) ≤ f j)
    (h2 : ∀ j, q ≤ j → f j ≤ f (j + 1)) (m : ℕ) : f q ≤ f m := by
  rcases le_total q m with h | h
  · exact chain_up h fun j hj _ => h2 j hj
  · exact chain_down h fun j _ hj => h1 j hj

theorem chord {g : ℝ → ℝ} (hg : ConcaveOn ℝ Set.univ g) {u t v : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) :
    (v - t) * g u + (t - u) * g v ≤ (v - u) * g t :=
  Chooser.chord_of_concave hg h1 h2

theorem two_contract {φ : ℝ → ℝ} (hφ : Chooser φ) {p q c a x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcx : c ≤ x) (hxa : x ≤ a) (hcy : c ≤ y) (hya : y ≤ a) (hm : p * c + q * a ≤ p * x + q * y) :
    p * φ c + q * φ a ≤ p * φ x + q * φ y := by
  have h := two_point (S := (Finset.univ : Finset Bool)) (π := fun b => if b then q else p)
    (fun b _ => by cases b <;> simp [hp, hq]) hφ (X := fun b => if b then y else x)
    (Y := fun b => if b then a else c) (hcx.trans hxa)
    (fun b _ => by cases b <;> simp) (fun b _ => by cases b <;> simp [hcx, hxa, hcy, hya])
    (by simpa [Fintype.sum_bool, add_comm] using hm)
  simpa [Fintype.sum_bool, add_comm] using h

theorem two_contract_strict {φ : ℝ → ℝ} (hmono : Monotone φ) (hφ : StrictConcaveOn ℝ Set.univ φ)
    {p q c a x y : ℝ} (hp : 0 < p) (hq : 0 < q) (hcx : c < x) (hxy : x ≤ y) (hya : y < a)
    (hm : p * c + q * a ≤ p * x + q * y) :
    p * φ c + q * φ a < p * φ x + q * φ y := by
  have hca : c < a := by linarith
  set k := (φ a - φ c) / (a - c) with hk
  have hk0 : 0 ≤ k := div_nonneg (sub_nonneg.2 (hmono hca.le)) (sub_pos.2 hca).le

  have above : ∀ z, c < z → z < a → φ c + k * (z - c) < φ z := by
    intro z hcz hza
    have hs := hφ.slope_anti_adjacent (Set.mem_univ c) (Set.mem_univ a) hcz hza
    rw [div_lt_div_iff₀ (sub_pos.2 hza) (sub_pos.2 hcz)] at hs
    have e : φ c + k * (z - c) - φ z = ((φ a - φ c) * (z - c) - (φ z - φ c) * (a - c)) / (a - c) := by
      rw [hk]; field_simp; ring
    have hneg : (φ a - φ c) * (z - c) - (φ z - φ c) * (a - c) < 0 := by nlinarith
    have : φ c + k * (z - c) - φ z < 0 := by
      rw [e]; exact div_neg_of_neg_of_pos hneg (sub_pos.2 hca)
    linarith
  have h1 := above x hcx (hxy.trans_lt hya)
  have h2 := above y (hcx.trans_le hxy) hya
  have ha : φ a = φ c + k * (a - c) := by rw [hk]; field_simp; ring
  have := mul_le_mul_of_nonneg_left hm hk0
  nlinarith [mul_lt_mul_of_pos_left h1 hp, mul_lt_mul_of_pos_left h2 hq]

theorem max_sub_max (a b : ℝ) : max (a - b) 0 - max (b - a) 0 = a - b := by
  rcases le_total a b with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

section Lotteries

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

def lot (S : Finset σ) (π : σ → ℝ) (φ : ℝ → ℝ) (X : σ → ℝ) : ℝ := ∑ s ∈ S, π s * φ (X s)

theorem lot_mono (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Monotone φ) {X Y : σ → ℝ}
    (h : ∀ s ∈ S, X s ≤ Y s) : lot S π φ X ≤ lot S π φ Y :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hφ (h s hs)) (hπ s hs)

theorem lot_id_lt (hπ : ∀ s ∈ S, 0 ≤ π s) {X Y : σ → ℝ} (h : ∀ s ∈ S, X s ≤ Y s)
    (hs : ∃ s ∈ S, 0 < π s ∧ X s < Y s) : lot S π id X < lot S π id Y := by
  obtain ⟨s0, hs0, hπ0, hlt⟩ := hs
  exact Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (h s hs) (hπ s hs))
    ⟨s0, hs0, mul_lt_mul_of_pos_left hlt hπ0⟩

theorem cut_le (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ) {Y Z : σ → ℝ} {t : ℝ}
    (hZ : ∀ s ∈ S, t ≤ Z s) (hYZ : ∀ s ∈ S, Y s < Z s → Z s = t)
    (hm : ∑ s ∈ S, π s * Y s ≤ ∑ s ∈ S, π s * Z s) : lot S π φ Y ≤ lot S π φ Z := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
  have key : ∀ s ∈ S, k * (Z s - Y s) ≤ φ (Z s) - φ (Y s) := by
    intro s hs
    rcases lt_or_ge (Y s) (Z s) with hlt | hle
    · have e := hYZ s hs hlt
      have h1 := hk (Y s)
      rw [e]
      rw [e] at hlt
      linarith
    ·
      rcases (hZ s hs).eq_or_lt with ht | ht
      · have h1 := hk (Y s)
        rw [← ht]
        linarith
      rcases hle.eq_or_lt with he | he
      · rw [he]; simp
      have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ t) (Set.mem_univ (Y s)) ht he
      have h2 := hk (Z s)
      have h3 : (φ (Z s) - φ t) / (Z s - t) ≤ k := by
        rw [div_le_iff₀ (sub_pos.2 ht)]; linarith
      have h4 : (φ (Y s) - φ (Z s)) / (Y s - Z s) ≤ k := h1.trans h3
      rw [div_le_iff₀ (sub_pos.2 he)] at h4
      linarith
  have h1 : ∑ s ∈ S, π s * (k * (Z s - Y s)) ≤ ∑ s ∈ S, π s * (φ (Z s) - φ (Y s)) :=
    Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (key s hs) (hπ s hs)
  have h2 : ∑ s ∈ S, π s * (k * (Z s - Y s)) = k * ∑ s ∈ S, π s * Z s - k * ∑ s ∈ S, π s * Y s := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : ∑ s ∈ S, π s * (φ (Z s) - φ (Y s)) = lot S π φ Z - lot S π φ Y := by
    unfold lot
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h4 := mul_le_mul_of_nonneg_left hm hk0
  linarith

theorem cut_lt_min (hπ : ∀ s ∈ S, 0 ≤ π s) {Y Z : σ → ℝ} {t : ℝ} (hZ : ∀ s ∈ S, t ≤ Z s)
    (hs : ∃ s ∈ S, 0 < π s ∧ Y s < t) :
    lot S π (fun x => min x t) Y < lot S π (fun x => min x t) Z := by
  obtain ⟨s0, hs0, hπ0, hlt⟩ := hs
  refine Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left ?_ (hπ s hs))
    ⟨s0, hs0, mul_lt_mul_of_pos_left ?_ hπ0⟩
  · show min (Y s) t ≤ min (Z s) t
    rw [min_eq_right (hZ s hs)]
    exact min_le_right _ _
  · show min (Y s0) t < min (Z s0) t
    rw [min_eq_right (hZ s0 hs0), min_eq_left hlt.le]
    exact hlt

theorem jensen_pool {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ)
    (x : ι → ℝ) : ∑ j ∈ J, φ (x j) ≤ J.card * φ ((∑ j ∈ J, x j) / J.card) := by
  have hn : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have h := hφ.le_map_sum (t := J) (w := fun _ => 1 / (J.card : ℝ)) (p := x)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hn.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have e : 1 / (J.card : ℝ) * ∑ j ∈ J, x j = (∑ j ∈ J, x j) / J.card := by ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hn.le
  rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at h2
  exact h2

theorem share_le {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    {x : ι → σ → ℝ} {y : σ → ℝ} (hxy : ∀ s ∈ S, (∑ j ∈ J, x j s) / J.card ≤ y s) :
    ∑ j ∈ J, lot S π φ (x j) ≤ J.card * lot S π φ y := by
  rcases J.eq_empty_or_nonempty with he | hJ
  · simp [he]
  unfold lot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [← Finset.mul_sum]
  have h1 := jensen_pool hJ hφ.2 fun j => x j s
  have h2 := hφ.1 (hxy s hs)
  have hn : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  calc π s * ∑ j ∈ J, φ (x j s) ≤ π s * (J.card * φ (y s)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hn)) (hπ s hs)
    _ = J.card * (π s * φ (y s)) := by ring

theorem share_lt_min {ι : Type*} {J : Finset ι} (hπ : ∀ s ∈ S, 0 ≤ π s) {x : ι → σ → ℝ} {y : σ → ℝ}
    (hxy : ∀ s ∈ S, (∑ j ∈ J, x j s) / J.card ≤ y s) {s0 : σ} (hs0 : s0 ∈ S) (hπ0 : 0 < π s0) {j1 : ι}
    (hj1 : j1 ∈ J) (hlt : x j1 s0 < y s0) :
    ∑ j ∈ J, lot S π (fun z => min z (y s0)) (x j) < J.card * lot S π (fun z => min z (y s0)) y := by
  have hJ : J.Nonempty := ⟨j1, hj1⟩
  have hn : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  have hc : Chooser fun z => min z (y s0) := chooser_min _
  unfold lot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s0, hs0, ?_⟩
  · rw [← Finset.mul_sum]
    have h1 := jensen_pool hJ hc.2 fun j => x j s
    have h2 := hc.1 (hxy s hs)
    calc π s * ∑ j ∈ J, min (x j s) (y s0) ≤ π s * (J.card * min (y s) (y s0)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hn)) (hπ s hs)
      _ = J.card * (π s * min (y s) (y s0)) := by ring
  · rw [← Finset.mul_sum]
    show π s0 * ∑ i ∈ J, min (x i s0) (y s0) < (J.card : ℝ) * (π s0 * min (y s0) (y s0))
    rw [min_self]
    have h1 : ∑ j ∈ J, min (x j s0) (y s0) < ∑ j ∈ J, y s0 :=
      Finset.sum_lt_sum (fun j _ => min_le_right _ _) ⟨j1, hj1, by rw [min_eq_left hlt.le]; exact hlt⟩
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    calc π s0 * ∑ j ∈ J, min (x j s0) (y s0) < π s0 * (J.card * y s0) := mul_lt_mul_of_pos_left h1 hπ0
      _ = J.card * (π s0 * y s0) := by ring

theorem exists_lt_avg {ι : Type*} {J : Finset ι} {x : ι → ℝ} {j1 j2 : ι} (hj1 : j1 ∈ J) (hj2 : j2 ∈ J)
    (hne : x j1 ≠ x j2) : ∃ j ∈ J, x j < (∑ i ∈ J, x i) / J.card := by
  by_contra hcon
  push Not at hcon
  have hn : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.2 ⟨j1, hj1⟩
  set a := (∑ i ∈ J, x i) / J.card with ha
  have hsum : ∑ i ∈ J, (x i - a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha]
    field_simp
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hcon i hi)).1 hsum
  have e1 := hz j1 hj1
  have e2 := hz j2 hj2
  exact hne (by linarith)

theorem lot_comp_equiv (e : σ ≃ σ) (hS : ∀ s, s ∈ S ↔ e s ∈ S) (hπe : ∀ s, π (e s) = π s) (φ : ℝ → ℝ)
    (X : σ → ℝ) : lot S π φ (X ∘ e) = lot S π φ X :=
  Finset.sum_equiv e hS fun s _ => by simp [hπe]

theorem jensen_lot (hπ : ∀ s ∈ S, 0 ≤ π s) (hS : 0 < ∑ s ∈ S, π s) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (X : σ → ℝ) : lot S π φ X ≤ (∑ s ∈ S, π s) * φ ((∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) := by
  have h := cut_le hπ hφ (Y := X) (Z := fun _ => (∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s)
    (t := (∑ s ∈ S, π s * X s) / ∑ s ∈ S, π s) (fun _ _ => le_rfl) (fun _ _ _ => rfl) (le_of_eq (by
      have hS2 := hS.ne'
      rw [← Finset.sum_mul]
      field_simp))
  refine h.trans (le_of_eq ?_)
  unfold lot
  rw [Finset.sum_mul]

end Lotteries

noncomputable def mass (C : Contract W) : ℝ := ∑ s ∈ C.states, C.prob s

theorem jensen_states {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (x : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (x s) ≤ mass C * φ ((∑ s ∈ C.states, C.prob s * x s) / mass C) := by
  rcases C.states.eq_empty_or_nonempty with he | hne
  · simp [he, mass]
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  have h1 : ∑ s ∈ C.states, C.prob s / mass C = 1 := by
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have h := hφ.le_map_sum (t := C.states) (w := fun s => C.prob s / mass C) (p := x)
    (fun s _ => (div_pos (C.prob_pos s) hP).le) h1 (fun s _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ s ∈ C.states, C.prob s / mass C * φ (x s) = (∑ s ∈ C.states, C.prob s * φ (x s)) / mass C := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s ∈ C.states, C.prob s / mass C * x s = (∑ s ∈ C.states, C.prob s * x s) / mass C := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, div_le_iff₀ hP] at h
  linarith

noncomputable def delta (C : Contract W) (S : Finset W.Being) (φ : ℝ → ℝ) (l l' : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b))

theorem value_sub_eq_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) {T : ℕ}
    (hT : ∀ b ∈ S, W.gen b ≤ T) : C.value T φ l - C.value T φ l' = delta C S φ l l' := by
  unfold Contract.value delta
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  have hsub : S ⊆ W.upto T := fun b hb => W.mem_upto.2 (hT b hb)
  have h0 : ∀ b ∈ W.upto T, b ∉ S →
      C.prob s * C.chance b * φ (C.welfare l s b) - C.prob s * C.chance b * φ (C.welfare l' s b) = 0 := by
    intro b _ hb
    rw [hS s b hb]
    ring
  rw [← Finset.sum_subset hsub h0]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem eventually_value_sub {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l - C.value T φ l' = delta C S φ l l' :=
  Filter.eventually_atTop.2 ⟨S.sup W.gen, fun _ hT =>
    value_sub_eq_delta S hS φ fun _ hb => (Finset.le_sup hb).trans hT⟩

theorem prefers_of_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (h : ∀ φ, Chooser φ → 0 ≤ delta C S φ l l') : C.Prefers l l' :=
  Prefers.of_ge (S.sup W.gen) fun _ hT φ hφ => by
    linarith [h φ hφ, value_sub_eq_delta S hS φ fun _ hb => (Finset.le_sup hb).trans hT]

theorem superior_of_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (h : ∀ φ, Chooser φ → 0 ≤ delta C S φ l l') (hid : 0 < delta C S id l l') : C.Superior l l' :=
  ⟨prefers_of_delta S hS h, id, chooser_id, (eventually_value_sub S hS id).mono fun _ hT => by linarith⟩

theorem not_superior_of_delta {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : 0 < delta C S φ l l') : ¬ C.Superior l' l :=
  not_superior_of_lt hφ ((eventually_value_sub S hS φ).mono fun _ hT => by linarith)

theorem delta_swap (S : Finset W.Being) (φ : ℝ → ℝ) (l l' : C.Law) :
    delta C S φ l l' = - delta C S φ l' l := by
  simp only [delta, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def gsum (C : Contract W) (G : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ b ∈ G, C.chance b * C.expect φ l b

theorem expect_eq_lot (φ : ℝ → ℝ) (l : C.Law) (b : W.Being) :
    C.expect φ l b = lot C.states C.prob φ (fun s => C.welfare l s b) := rfl

theorem value_sub_eq_gsum {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {T : ℕ} (hT : G.sup W.gen ≤ T)
    (φ : ℝ → ℝ) : C.value T φ l - C.value T φ l' = gsum C G φ l - gsum C G φ l' := by
  classical
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have e1 := Finset.sum_sdiff hsub (f := fun b => C.chance b * C.expect φ l b)
  have e2 := Finset.sum_sdiff hsub (f := fun b => C.chance b * C.expect φ l' b)
  have e3 : ∑ b ∈ W.upto T \ G, C.chance b * C.expect φ l' b =
      ∑ b ∈ W.upto T \ G, C.chance b * C.expect φ l b :=
    Finset.sum_congr rfl fun b hb => by
      have hb' := (Finset.mem_sdiff.1 hb).2
      have hw : ∀ s, C.welfare l' s b = C.welfare l s b := fun s => hout s b hb'
      simp only [Contract.expect, hw]
  rw [Contract.value_eq, Contract.value_eq, ← e1, ← e2, e3]
  unfold gsum
  ring

theorem prefers_of_gsum {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l' ≤ gsum C G φ l) : C.Prefers l l' :=
  (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => by
    have h1 := value_sub_eq_gsum G hout hT φ
    have h2 := hG φ hφ
    linarith

theorem superior_of_gsum {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l' ≤ gsum C G φ l) {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0)
    (h0 : gsum C G φ0 l' < gsum C G φ0 l) : C.Superior l l' :=
  ⟨prefers_of_gsum G hout hG, φ0, hφ0, (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => by
    have h1 := value_sub_eq_gsum G hout hT φ0
    linarith⟩

theorem superior_of_expect' {l l' : C.Law} (h : ∀ φ, Chooser φ → ∀ b, C.expect φ l' b ≤ C.expect φ l b)
    {φ0 : ℝ → ℝ} (hφ0 : Chooser φ0) {b0 : W.Being} (h0 : C.expect φ0 l' b0 < C.expect φ0 l b0) :
    C.Superior l l' := by
  refine ⟨Contract.prefers_of_expect h, φ0, hφ0, (Filter.eventually_ge_atTop (W.gen b0)).mono fun T hT => ?_⟩
  rw [Contract.value_eq, Contract.value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h φ0 hφ0 b) (C.chance_pos b).le)
    ⟨b0, W.mem_upto.2 hT, mul_lt_mul_of_pos_left h0 (C.chance_pos b0)⟩

theorem gsum_equal {G : Finset W.Being} {c0 : ℝ} (hc : ∀ b ∈ G, C.chance b = c0) (φ : ℝ → ℝ) (l : C.Law) :
    gsum C G φ l = c0 * ∑ b ∈ G, C.expect φ l b := by
  unfold gsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]

theorem expect_le_of_floor {l l' : C.Law} {b : W.Being} {x : ℝ} (hfl : ∀ s, x ≤ C.welfare l' s b)
    (hm : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    Contract.expect C φ l b ≤ Contract.expect C φ l' b := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ x
  unfold Contract.expect
  have h1 : ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) ≤
      ∑ s ∈ C.states, (C.prob s * φ x + k * (C.prob s * C.welfare l s b) - k * x * C.prob s) :=
    Finset.sum_le_sum fun s _ =>
      calc C.prob s * φ (C.welfare l s b) ≤ C.prob s * (φ x + k * (C.welfare l s b - x)) :=
            mul_le_mul_of_nonneg_left (hk _) (C.prob_pos s).le
        _ = C.prob s * φ x + k * (C.prob s * C.welfare l s b) - k * x * C.prob s := by ring
  have h2 : ∑ s ∈ C.states, (C.prob s * φ x + k * (C.prob s * C.welfare l s b) - k * x * C.prob s) =
      (∑ s ∈ C.states, C.prob s) * φ x + k * ∑ s ∈ C.states, C.prob s * C.welfare l s b -
        k * x * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have h3 : (∑ s ∈ C.states, C.prob s) * φ x ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hfl s)) (C.prob_pos s).le
  have h4 : k * ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ k * (mass C * x) :=
    mul_le_mul_of_nonneg_left hm hk0
  unfold mass at h4
  nlinarith

theorem expect_le_of_spread {l l' : C.Law} {b : W.Being} {lo hi : ℝ} (hlh : lo ≤ hi)
    (h2 : ∀ s, C.welfare l s b = lo ∨ C.welfare l s b = hi)
    (hin : ∀ s, lo ≤ C.welfare l' s b ∧ C.welfare l' s b ≤ hi)
    (hm : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : Contract.expect C φ l b ≤ Contract.expect C φ l' b := by
  unfold Contract.expect
  exact Contract.two_point (fun s _ => (C.prob_pos s).le) hφ hlh (fun s _ => (h2 s).symm) (fun s _ => hin s) hm

theorem prefers_of_group {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hin : ∀ φ, Chooser φ → ∀ b ∈ G, Contract.expect C φ l b ≤ Contract.expect C φ l' b) :
    C.Prefers l' l :=
  Contract.prefers_of_expect fun φ hφ b => by
    by_cases hb : b ∈ G
    · exact hin φ hφ b hb
    · exact le_of_eq (by simp only [Contract.expect, fun s => hout s b hb])

theorem superior_of_group {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hin : ∀ φ, Chooser φ → ∀ b ∈ G, Contract.expect C φ l b ≤ Contract.expect C φ l' b)
    (hs : ∃ b ∈ G, Contract.expect C id l b < Contract.expect C id l' b) : C.Superior l' l := by
  obtain ⟨b₀, -, hb₀⟩ := hs
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ⟨b₀, hb₀⟩
  by_cases hb : b ∈ G
  · exact hin φ hφ b hb
  · exact le_of_eq (by simp only [Contract.expect, fun s => hout s b hb])

theorem not_superior_of_floorOn {G : Finset W.Being} {l l' : C.Law} {t : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hfl : ∀ s b, b ∈ G → t ≤ C.welfare l s b) (hlow : ∃ s, ∃ b ∈ G, C.welfare l' s b < t) :
    ¬ C.Superior l' l := by
  rintro ⟨hpref, -⟩
  obtain ⟨s₀, b₀, hb₀G, hb₀⟩ := hlow
  have hev := hpref.apply (fun x => min x t) (chooser_min t)
  obtain ⟨T, hT⟩ := (hev.and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have hle : ∀ s b, min (C.welfare l' s b) t ≤ min (C.welfare l s b) t := by
    intro s b
    by_cases hb : b ∈ G
    · rw [min_eq_right (hfl s b hb)]
      exact min_le_right _ _
    · rw [hout s b hb]
  have key : C.value T (fun x => min x t) l' < C.value T (fun x => min x t) l := by
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hle s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s₀ b)
      (Contract.weight_pos s₀ b).le) ⟨b₀, W.mem_upto.2 hT.2, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
    show min (C.welfare l' s₀ b₀) t < min (C.welfare l s₀ b₀) t
    rw [min_eq_right (hfl s₀ b₀ hb₀G), min_eq_left hb₀.le]
    exact hb₀
  exact absurd hT.1 (not_le.2 key)

theorem not_superior_of_util {l l' : C.Law}
    (hle : ∀ b, Contract.expect C id l' b ≤ Contract.expect C id l b)
    (hlt : ∃ b, Contract.expect C id l' b < Contract.expect C id l b) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨b₀, hb₀⟩ := hlt
  obtain ⟨T, hT⟩ := ((hp.apply id chooser_id).and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have key : C.value T id l' < C.value T id l := by
    rw [Contract.value_eq, Contract.value_eq]
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT.2, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩
  exact absurd hT.1 (not_le.2 key)

open Classical in

theorem sum_ite_prop (P : C.State → Prop) (x y : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if P s then x else y) =
      (∑ s ∈ C.states with P s, C.prob s) * x + (mass C - ∑ s ∈ C.states with P s, C.prob s) * y := by
  have h := Finset.sum_filter_add_sum_filter_not C.states P C.prob
  simp only [mul_ite, Finset.sum_ite, ← Finset.sum_mul, mass]
  rw [eq_sub_of_add_eq' h]

theorem state_compare {G : Finset W.Being} {T : ℕ} (hsub : G ⊆ W.upto T) {l l' : C.Law} (s : C.State)
    (φ : ℝ → ℝ) (hout : ∀ b, b ∉ G → C.welfare l' s b = C.welfare l s b) :
    ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l' s b) -
        ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b) =
      C.prob s * (∑ b ∈ G, C.chance b * φ (C.welfare l' s b) - ∑ b ∈ G, C.chance b * φ (C.welfare l s b)) := by
  classical
  rw [← Finset.sum_sdiff hsub (f := fun b => C.prob s * C.chance b * φ (C.welfare l' s b)),
    ← Finset.sum_sdiff hsub (f := fun b => C.prob s * C.chance b * φ (C.welfare l s b))]
  have ho : ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare l' s b) =
      ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare l s b) :=
    Finset.sum_congr rfl fun b hb => by rw [hout b (Finset.mem_sdiff.1 hb).2]
  rw [ho, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have e : ∀ l'' : C.Law, ∑ b ∈ G, C.prob s * C.chance b * φ (C.welfare l'' s b) =
      ∑ b ∈ G, C.prob s * (C.chance b * φ (C.welfare l'' s b)) := fun l'' =>
    Finset.sum_congr rfl fun b _ => by ring
  rw [e, e]
  ring

theorem superior_of_groupState {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hle : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤
      ∑ b ∈ G, C.chance b * φ (C.welfare l' s b))
    (hlt : ∃ φ, Chooser φ ∧ ∃ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) <
      ∑ b ∈ G, C.chance b * φ (C.welfare l' s b)) :
    C.Superior l' l := by
  have hsub : ∀ T, G.sup W.gen ≤ T → G ⊆ W.upto T := fun T hT b hb =>
    W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  have hstate : ∀ φ, Chooser φ → ∀ T, G ⊆ W.upto T → ∀ s,
      ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l s b) ≤
        ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare l' s b) := by
    intro φ hφ T hT s
    have hd := state_compare hT (l := l) (l' := l') s φ (hout s)
    nlinarith [mul_le_mul_of_nonneg_left (hle φ hφ s) (C.prob_pos s).le]
  obtain ⟨ψ, hψ, s0, hs0⟩ := hlt
  refine ⟨Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT φ hφ => ?_⟩,
    ψ, hψ, Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT => ?_⟩⟩
  · unfold Contract.value
    exact Finset.sum_le_sum fun s _ => hstate φ hφ T (hsub T hT) s
  · unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => hstate ψ hψ T (hsub T hT) s) ⟨s0, C.mem_states s0, ?_⟩
    have hd := state_compare (hsub T hT) (l := l) (l' := l') s0 ψ (hout s0)
    nlinarith [mul_lt_mul_of_pos_left hs0 (C.prob_pos s0)]

noncomputable def wt (C : Contract W) (G : Finset W.Being) (ty : W.Being → Bool) (i : Bool) : ℝ :=
  ∑ b ∈ G.filter (fun b => ty b = i), C.chance b

theorem sum_by_type (G : Finset W.Being) (ty : W.Being → Bool) (f : Bool → ℝ) :
    ∑ b ∈ G, C.chance b * f (ty b) = wt C G ty false * f false + wt C G ty true * f true := by
  rw [← Finset.sum_filter_add_sum_filter_not G (fun b => ty b = false)]
  have e : G.filter (fun b => ¬ ty b = false) = G.filter (fun b => ty b = true) := by
    ext b; simp
  rw [e]
  unfold wt
  congr 1
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2]

theorem subset_upto {G : Finset W.Being} {T : ℕ} (hT : G.sup W.gen ≤ T) : G ⊆ W.upto T :=
  fun _ hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)

theorem value_eq_states (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l s b) := by
  unfold Contract.value
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem sum_chooser_le {ι : Type*} {G : Finset ι} {φ : ℝ → ℝ} (hφ : Chooser φ) {x : ι → ℝ} {m : ℝ}
    (h : ∑ b ∈ G, x b ≤ G.card * m) : ∑ b ∈ G, φ (x b) ≤ G.card * φ m := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hne.card_pos
  have hj := hφ.2.le_map_sum (t := G) (w := fun _ => (G.card : ℝ)⁻¹) (p := x)
    (fun _ _ => (inv_pos.2 hn).le) (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne')
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  have hmean : (G.card : ℝ)⁻¹ * ∑ b ∈ G, x b ≤ m := by
    rw [inv_mul_le_iff₀ hn]
    exact h
  have h2 := hj.trans (hφ.1 hmean)
  rwa [inv_mul_le_iff₀ hn] at h2

theorem state_le_of_equalize {G U : Finset W.Being} (hGU : G ⊆ U) {φ : ℝ → ℝ} (hφ : Chooser φ) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {x y : W.Being → ℝ} {m : ℝ} (heq : ∀ b ∈ G, y b = m)
    (hmean : ∑ b ∈ G, x b ≤ G.card * m) (hout : ∀ b, b ∉ G → x b = y b) :
    ∑ b ∈ U, C.chance b * φ (x b) ≤ ∑ b ∈ U, C.chance b * φ (y b) := by
  classical
  have e1 : ∑ b ∈ U \ G, C.chance b * φ (x b) + ∑ b ∈ G, C.chance b * φ (x b) =
      ∑ b ∈ U, C.chance b * φ (x b) := Finset.sum_sdiff hGU
  have e2 : ∑ b ∈ U \ G, C.chance b * φ (y b) + ∑ b ∈ G, C.chance b * φ (y b) =
      ∑ b ∈ U, C.chance b * φ (y b) := Finset.sum_sdiff hGU
  have h1 : ∑ b ∈ U \ G, C.chance b * φ (x b) = ∑ b ∈ U \ G, C.chance b * φ (y b) :=
    Finset.sum_congr rfl fun b hb => by rw [hout b (Finset.mem_sdiff.1 hb).2]
  have h2 : ∑ b ∈ G, C.chance b * φ (x b) = w0 * ∑ b ∈ G, φ (x b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hch b hb]
  have h3 : ∑ b ∈ G, C.chance b * φ (y b) = w0 * (G.card * φ m) := by
    have : ∀ b ∈ G, C.chance b * φ (y b) = w0 * φ m := fun b hb => by rw [hch b hb, heq b hb]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    ring
  have key : w0 * ∑ b ∈ G, φ (x b) ≤ w0 * (G.card * φ m) := by
    rcases G.eq_empty_or_nonempty with hG | ⟨b0, hb0⟩
    · subst hG
      simp
    · exact mul_le_mul_of_nonneg_left (sum_chooser_le hφ hmean) (hch b0 hb0 ▸ (C.chance_pos b0).le)
  rw [← e1, ← e2, h1, h2, h3]
  linarith

theorem prefers_of_equalize {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) : C.Prefers l' l := by
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => ?_
  rw [value_eq_states, value_eq_states]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (state_le_of_equalize (subset_upto hT) hφ hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le

theorem superior_of_equalize {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hstrict : ∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) : C.Superior l' l := by
  obtain ⟨s₀, b₀, hb₀, hlt⟩ := hstrict
  refine ⟨prefers_of_equalize hch heq hmean hout, fun x => min x (m s₀), chooser_min _, ?_⟩
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hU := subset_upto hT
  rw [value_eq_states, value_eq_states]
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
    (state_le_of_equalize hU (chooser_min _) hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, hU hb₀, ?_⟩
  · by_cases hbG : b ∈ G
    · rw [heq s₀ b hbG]
      exact mul_le_mul_of_nonneg_left (by simp) (C.chance_pos b).le
    · rw [hout s₀ b hbG]
  · rw [heq s₀ b₀ hb₀]
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    simp only [min_self, min_eq_left hlt.le]
    exact hlt

def PairNoBetter (C : Contract W) (l l' : C.Law) (x y : W.Being) (s : C.State) : Prop :=
  (C.welfare l s x ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y) ∨
  ((C.welfare l s y ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y ∨
    C.welfare l s x ≤ C.welfare l' s x ∧ C.welfare l s x ≤ C.welfare l' s y) ∧
    C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)

theorem PairNoBetter.phi {l l' : C.Law} {x y : W.Being} {s : C.State} (h : PairNoBetter C l l' x y s)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (C.welfare l s x) + φ (C.welfare l s y) ≤ φ (C.welfare l' s x) + φ (C.welfare l' s y) := by
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
  · linarith [hφ.1 h1, hφ.1 h2]
  · have := spread_le hφ (a := C.welfare l' s x) (b := C.welfare l' s y) (a' := C.welfare l s y)
      (b' := C.welfare l s x) h1 h2 (by linarith)
    linarith
  · exact spread_le hφ h1 h2 h3

theorem PairNoBetter.total {l l' : C.Law} {x y : W.Being} {s : C.State} (h : PairNoBetter C l l' x y s) :
    C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y := by
  rcases h with ⟨h1, h2⟩ | ⟨-, h3⟩
  · linarith
  · exact h3

theorem eventually_mem_pair (x y : W.Being) :
    ∀ᶠ T in atTop, x ∈ W.upto T ∧ y ∈ W.upto T :=
  (Filter.eventually_ge_atTop (max (W.gen x) (W.gen y))).mono fun _ hT =>
    ⟨W.mem_upto.2 (le_trans (le_max_left _ _) hT), W.mem_upto.2 (le_trans (le_max_right _ _) hT)⟩

theorem prefers_of_pair {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hpair : ∀ s, PairNoBetter C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l := by
  classical
  refine (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ φ hφ => ?_
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => φ (C.welfare l s b))
    (fun b => φ (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
    ((hpair s).phi hφ) (fun b _ hbx hby => hφ.1 (hrest s b hbx hby))

theorem value_id_lt_of_total {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hlt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := hlt
  refine (eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ => ?_
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => id (C.welfare l s b))
      (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
      (htot s) (fun b _ hbx hby => hrest s b hbx hby)
  · exact sum_pair_lt hx hy hxy (fun b => C.prob s₀ * C.chance b) (fun b => id (C.welfare l s₀ b))
      (fun b => id (C.welfare l' s₀ b)) (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch])
      (Contract.weight_pos s₀ y) hs₀ (fun b _ hbx hby => hrest s₀ b hbx hby)

theorem superior_of_pair {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hpair : ∀ s, PairNoBetter C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    C.Superior l' l :=
  ⟨prefers_of_pair hxy hch hpair hrest, id, chooser_id,
    value_id_lt_of_total hxy hch (fun s => (hpair s).total) hlt hrest⟩

def Sorted (m x x' : ℝ) : Prop := (x' < x → m ≤ x') ∧ (x < x' → x' ≤ m)

theorem chord_bound {φ : ℝ → ℝ} (hφ : Chooser φ) {m k : ℝ} (hk : ∀ z, φ z ≤ φ m + k * (z - m)) {x y : ℝ}
    (h : Sorted m x y) : φ x - φ y ≤ k * (x - y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hmy := h.1 hyx
    rcases eq_or_lt_of_le hmy with rfl | hmy'
    · linarith [hk x]
    · have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ m) (Set.mem_univ x) hmy' hyx
      have h2 : (φ y - φ m) / (y - m) ≤ k := by
        rw [div_le_iff₀ (sub_pos.2 hmy')]; linarith [hk y]
      have h3 := h1.trans h2
      rw [div_le_iff₀ (sub_pos.2 hyx)] at h3
      linarith
  · simp
  · have hym := h.2 hxy
    rcases eq_or_lt_of_le hym with rfl | hym'
    · linarith [hk x]
    · have h1 := hφ.2.slope_anti_adjacent (Set.mem_univ x) (Set.mem_univ m) hxy hym'
      have h2 : k ≤ (φ m - φ y) / (m - y) := by
        rw [le_div_iff₀ (sub_pos.2 hym')]; linarith [hk y]
      have h3 := h2.trans h1
      rw [le_div_iff₀ (sub_pos.2 hxy)] at h3
      linarith

noncomputable def netGain (C : Contract W) (l l' : C.Law) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)

def Regressive (C : Contract W) (l l' : C.Law) (m : ℝ) : Prop :=
  ∀ s b, Sorted m (C.welfare l s b) (C.welfare l' s b)

theorem value_id_sub (l l' : C.Law) (T : ℕ) : C.value T id l - C.value T id l' = netGain C l l' T := by
  unfold Contract.value netGain
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id]; ring

theorem value_sub_le_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : ∃ k, 0 ≤ k ∧ ∀ T, C.value T φ l - C.value T φ l' ≤ k * netGain C l l' T := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ m
  refine ⟨k, hk0, fun T => ?_⟩
  unfold Contract.value netGain
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := chord_bound hφ hk (hR s b)
  have hw := (Contract.weight_pos s b).le
  calc C.prob s * C.chance b * φ (C.welfare l s b) - C.prob s * C.chance b * φ (C.welfare l' s b)
      = C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by ring
    _ ≤ C.prob s * C.chance b * (k * (C.welfare l s b - C.welfare l' s b)) := mul_le_mul_of_nonneg_left h hw
    _ = k * (C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)) := by ring

theorem prefers_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    (hnet : ∀ᶠ T in atTop, netGain C l l' T ≤ 0) : C.Prefers l' l := by
  refine hnet.mono fun T hT φ hφ => ?_
  obtain ⟨k, hk0, hk⟩ := value_sub_le_of_regressive hR hφ
  have h1 := hk T
  have h2 : k * netGain C l l' T ≤ 0 := by nlinarith
  linarith

theorem netGain_nonpos_of_prefers {l l' : C.Law} (h : C.Prefers l' l) :
    ∀ᶠ T in atTop, netGain C l l' T ≤ 0 :=
  (h.apply id chooser_id).mono fun T hT => by rw [← value_id_sub]; linarith

theorem value_min_lt_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    {s₀ : C.State} {b₀ : W.Being} (h₀ : C.welfare l s₀ b₀ < C.welfare l' s₀ b₀) :
    ∀ᶠ T in atTop, C.value T (fun x => min x m) l < C.value T (fun x => min x m) l' := by
  refine (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_
  have key : ∀ s b, min (C.welfare l s b) m ≤ min (C.welfare l' s b) m := by
    intro s b
    rcases lt_trichotomy (C.welfare l' s b) (C.welfare l s b) with h | h | h
    · have := (hR s b).1 h
      rw [min_eq_right this, min_eq_right (this.trans h.le)]
    · rw [h]
    · exact min_le_min_right m h.le
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (key s b) (Contract.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (key s₀ b) (Contract.weight_pos s₀ b).le)
    ⟨b₀, W.mem_upto.2 hT, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ b₀)
  have hle := (hR s₀ b₀).2 h₀
  show min (C.welfare l s₀ b₀) m < min (C.welfare l' s₀ b₀) m
  rw [min_eq_left (h₀.le.trans hle), min_eq_left hle]
  exact h₀

theorem superior_iff_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ↔ ∀ᶠ T in atTop, netGain C l l' T ≤ 0 := by
  constructor
  · exact fun h => netGain_nonpos_of_prefers h.1
  · intro h
    obtain ⟨s₀, b₀, h₀⟩ := hloss
    exact ⟨prefers_of_regressive hR h, fun x => min x m, chooser_min m, value_min_lt_of_regressive hR h₀⟩

theorem not_justified_of_regressive {l l' : C.Law} (hl' : l' ∈ C.feasible) {m : ℝ} (hR : Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) (hnet : ∀ᶠ T in atTop, netGain C l l' T ≤ 0) :
    ¬ C.Justified l :=
  fun h => h.2 l' hl' ((superior_iff_of_regressive hR hloss).2 hnet)

theorem superiorP_of_le {w w' : C.State → W.Being → ℝ} (hle : ∀ s b, w' s b ≤ w s b)
    (hlt : ∃ s b, w' s b < w s b) : C.SuperiorP w w' := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · unfold Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (Contract.weight_pos s b).le
  · obtain ⟨s, b, hb⟩ := hlt
    refine Filter.eventually_atTop.2 ⟨W.gen b, fun T hT => ?_⟩
    unfold Contract.valueP
    refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
    exact Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le)
      ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (Contract.weight_pos s b)⟩

theorem judged_other {compt : C.State → W.Being → Prop} {l l' : C.Law} {b c : W.Being} {s : C.State} (hc : c ≠ b) :
    judged C compt l l' b s c = C.welfare l' s c := by
  unfold judged
  split_ifs with h
  · exact absurd h.1 hc
  · rfl

theorem superior_of_bad_harm {l l' : C.Law} {k t : W.Being} (hk : W.actor k)
    (ht : ∀ s, C.welfare l s t ≤ C.welfare l' s t) (hbad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t)
    (hothers : ∀ φ, Chooser φ → ∀ c, c ≠ t → C.expect φ l c ≤ C.expect φ l' c) : C.Superior l' l := by
  refine Contract.superior_of_expect (fun φ hφ c => ?_) ⟨t, ?_⟩
  · by_cases hc : c = t
    · subst hc
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (ht s)) (C.prob_pos s).le
    · exact hothers φ hφ c hc
  · obtain ⟨s₀, hs₀⟩ := (C.bad_possible k hk).1
    exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (ht s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (hbad s₀ hs₀) (C.prob_pos s₀)⟩

noncomputable def holderValue (C : Contract W) (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.judged compt l l' b s b - C.welfare l s b)

open Classical in

noncomputable def protection (C : Contract W) (l l' : C.Law) (b : W.Being) (T : ℕ) : ℝ :=
  ∑ c ∈ (W.upto T).erase b, C.chance c * max (C.expWelfare l c - C.expWelfare l' c) 0

open Classical in

noncomputable def othersValue (C : Contract W) (l l' : C.Law) (b : W.Being) (T : ℕ) : ℝ :=
  ∑ c ∈ (W.upto T).erase b, C.chance c * max (C.expWelfare l' c - C.expWelfare l c) 0

theorem valueP_id_eq (T : ℕ) (w : C.State → W.Being → ℝ) :
    C.valueP T id w = ∑ c ∈ W.upto T, C.chance c * ∑ s ∈ C.states, C.prob s * w s c := by
  unfold Contract.valueP
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring

open Classical in

theorem weighing_identity (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) {T : ℕ}
    (hT : W.gen b ≤ T) :
    C.valueP T id (C.judged compt l l' b) - C.value T id l =
      C.chance b * holderValue C compt l l' b + othersValue C l l' b T - protection C l l' b T := by
  have hv : C.value T id l = C.valueP T id (C.welfare l) := rfl
  rw [hv, valueP_id_eq, valueP_id_eq, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (W.mem_upto.2 hT)]
  have hb : C.chance b * ∑ s ∈ C.states, C.prob s * C.judged compt l l' b s b -
      C.chance b * ∑ s ∈ C.states, C.prob s * C.welfare l s b = C.chance b * holderValue C compt l l' b := by
    unfold holderValue
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have hrest : ∑ c ∈ (W.upto T).erase b, (C.chance c * ∑ s ∈ C.states, C.prob s * C.judged compt l l' b s c -
      C.chance c * ∑ s ∈ C.states, C.prob s * C.welfare l s c) = othersValue C l l' b T - protection C l l' b T := by
    unfold othersValue protection
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc
    have e : ∑ s ∈ C.states, C.prob s * C.judged compt l l' b s c = C.expWelfare l' c :=
      Finset.sum_congr rfl fun s _ => by rw [judged_other hcb]
    rw [e, ← mul_sub, ← mul_sub, max_sub_max]
    rfl
  rw [hb, hrest]
  ring

theorem weighedFreedom_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) :
    C.WeighedFreedom compt lift l ↔ ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
      ∀ᶠ T in Filter.atTop, C.chance b * holderValue C compt l (lift l b x) b +
        othersValue C l (lift l b x) b T ≤ protection C l (lift l b x) b T := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith

noncomputable def total (C : Contract W) (G : Finset W.Being) (l : C.Law) (s : C.State) : ℝ :=
  ∑ b ∈ G, C.welfare l s b

open Classical in

def Compensates (C : Contract W) (G : Finset W.Being) (l'' l' l : C.Law) : Prop :=
  ∀ s b, C.welfare l'' s b =
    if b ∈ G then C.welfare l s b + (total C G l' s - total C G l s) / G.card else C.welfare l' s b

def TU (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, (∀ s, total C G l s ≤ total C G l' s) →
    ∃ l'' ∈ C.feasible, Compensates C G l'' l' l

theorem paretoBetter_of_compensates {G : Finset W.Being} {l l' l'' : C.Law}
    (hc : Compensates C G l'' l' l) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    C.ParetoBetter l'' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [hc s b]
    split_ifs with hb
    · have : 0 ≤ (total C G l' s - total C G l s) / G.card :=
        div_nonneg (sub_nonneg.2 (hge s)) (Nat.cast_nonneg _)
      linarith
    · exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    have hG : G.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [total] at hs
    obtain ⟨b, hb⟩ := hG
    refine ⟨s, b, ?_⟩
    rw [hc s b]
    simp only [hb, ↓reduceIte]
    have hcard : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
    have : 0 < (total C G l' s - total C G l s) / G.card := div_pos (sub_pos.2 hs) hcard
    linarith

def Shareable (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) →
    (∀ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare l' s b) → ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l

def Compensable (C : Contract W) (bu se : W.Being) (lX lE lC : C.Law) : Prop :=
  lC ∈ C.feasible ∧ ∀ s,
    C.welfare lC s bu = C.welfare lX s bu + (C.welfare lE s bu + C.welfare lE s se -
      (C.welfare lX s bu + C.welfare lX s se)) / 2 ∧
    C.welfare lC s se = C.welfare lX s se + (C.welfare lE s bu + C.welfare lE s se -
      (C.welfare lX s bu + C.welfare lX s se)) / 2 ∧
    ∀ b, b ≠ bu → b ≠ se → C.welfare lC s b = C.welfare lE s b

open Classical in

def WithTransfers (C : Contract W) (G : Finset W.Being) (l'' l' : C.Law) (τ : C.State → W.Being → ℝ) : Prop :=
  ∀ s b, C.welfare l'' s b = C.welfare l' s b + if b ∈ G then τ s b else 0

def Redistributable (C : Contract W) (G : Finset W.Being) (l' : C.Law) : Prop :=
  ∀ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) → ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' τ

theorem not_justified_of_redistribution {G : Finset W.Being} {l l' : C.Law} (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l := by
  classical
  obtain ⟨s₀, hs₀⟩ := hgt
  have hG : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [total] at hs₀
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  have hτ : ∀ s, ∑ b ∈ G, (C.welfare l s b - C.welfare l' s b +
      (total C G l' s - total C G l s) / G.card) = 0 := by
    intro s
    have e1 : ∑ b ∈ G, (C.welfare l s b - C.welfare l' s b + (total C G l' s - total C G l s) / G.card) =
        total C G l s - total C G l' s + G.card * ((total C G l' s - total C G l s) / G.card) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rfl
    have e2 : (G.card : ℝ) * ((total C G l' s - total C G l s) / G.card) = total C G l' s - total C G l s := by
      field_simp
    rw [e1, e2]
    ring
  obtain ⟨l'', hl'', hw⟩ := hR _ hτ
  intro h
  refine h.efficient ⟨l'', hl'', fun s b => ?_, s₀, ?_⟩
  · rw [hw s b]
    by_cases hb : b ∈ G
    · rw [ite_eq_left hb]
      have : 0 ≤ (total C G l' s - total C G l s) / G.card := div_nonneg (sub_nonneg.2 (hge s)) hn.le
      linarith
    · rw [ite_eq_right hb, add_zero]
      exact hout s b hb
  · obtain ⟨b, hb⟩ := hG
    refine ⟨b, ?_⟩
    rw [hw s₀ b, ite_eq_left hb]
    have : 0 < (total C G l' s₀ - total C G l s₀) / G.card := div_pos (sub_pos.2 hs₀) hn
    linarith

theorem not_justified_of_surplus [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ}
    {x y : ℝ} (hR : Redistributable C G l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_of_redistribution hR hout (fun s => by rw [hl, hl']; linarith)
    ⟨s₀, by rw [hl, hl']; linarith⟩

section CtrlPower

variable {K : Type*} [DecidableEq K]

noncomputable def ctrlPower (C : Contract W) (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity))
    (l : C.Law) (s : C.State) (d : Domain) (c : K) : ℝ :=
  ∑ h ∈ H with ctrl h = c, C.power l s d h

theorem power_le_ctrlPower {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)}
    {h : W.Being ⊕ W.Entity} (hh : h ∈ H) (l : C.Law) (s : C.State) (d : Domain) :
    C.power l s d h ≤ ctrlPower C ctrl H l s d (ctrl h) :=
  Finset.single_le_sum (f := fun h' => C.power l s d h') (fun h' _ => C.power_nonneg l s d h')
    (Finset.mem_filter.2 ⟨hh, rfl⟩)

theorem cap_of_ctrlCap {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)} {l : C.Law}
    {s : C.State} {d : Domain} {κ : ℝ} (hcap : ∀ c, ctrlPower C ctrl H l s d c ≤ κ) :
    ∀ h ∈ H, C.power l s d h ≤ κ :=
  fun h hh => (power_le_ctrlPower hh l s d).trans (hcap (ctrl h))

end CtrlPower

def WeighedFreedomStrict (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt l (lift l b x) b) < C.value T id l

theorem WeighedFreedomStrict.weighed {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (h : WeighedFreedomStrict C compt lift l) :
    WeighedFreedom C compt lift l :=
  fun b x hx hf => (h b x hx hf).mono fun _ hT => hT.le

theorem weighedFreedomStrict_of_free {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (h : ∀ b x, C.free l b x) :
    WeighedFreedomStrict C compt lift l :=
  fun b x hx => absurd (h b x) hx

theorem weighedFreedomStrict_iff (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (l : C.Law) :
    WeighedFreedomStrict C compt lift l ↔ ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible →
      ∀ᶠ T in Filter.atTop, C.chance b * holderValue C compt l (lift l b x) b +
        othersValue C l (lift l b x) b T < protection C l (lift l b x) b T := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith
  · intro h
    filter_upwards [h, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith

def Transfers (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l' ∈ C.feasible, Redistributable C G l'

theorem Transfers.redistributable {G : Finset W.Being} (h : Transfers C G) {l' : C.Law} (hl' : l' ∈ C.feasible) :
    Redistributable C G l' :=
  h l' hl'

theorem Transfers.tu {G : Finset W.Being} (h : Transfers C G) : TU C G := by
  classical
  intro l _ l' hl' _
  rcases G.eq_empty_or_nonempty with hG | hG
  · exact ⟨l', hl', fun s b => by simp [hG]⟩
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  obtain ⟨l'', hl'', hw⟩ := h l' hl'
    (fun s b => C.welfare l s b + (total C G l' s - total C G l s) / G.card - C.welfare l' s b) (by
      intro s
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hn]
      simp only [total]
      ring)
  refine ⟨l'', hl'', fun s b => ?_⟩
  rw [hw s b]
  split_ifs <;> ring

theorem Transfers.shareable {G : Finset W.Being} (h : Transfers C G) [Nonempty C.State] : Shareable C G := by
  intro l hl l' hl' hout hlt
  obtain ⟨l'', hl'', hc⟩ := h.tu l hl l' hl' fun s => (hlt s).le
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  exact ⟨l'', hl'', paretoBetter_of_compensates hc hout (fun s => (hlt s).le) ⟨s, hlt s⟩⟩

open Classical in

theorem Transfers.compensable {bu se : W.Being} (h : Transfers C {bu, se}) (hne : bu ≠ se) {lX lE : C.Law}
    (hlE : lE ∈ C.feasible) : ∃ lC, Compensable C bu se lX lE lC := by
  set g : C.State → ℝ := fun s => (C.welfare lE s bu + C.welfare lE s se -
    (C.welfare lX s bu + C.welfare lX s se)) / 2 with hg
  obtain ⟨lC, hlC, hw⟩ := h lE hlE
    (fun s b => if b = bu then C.welfare lX s bu + g s - C.welfare lE s bu
      else C.welfare lX s se + g s - C.welfare lE s se) (by
      intro s
      rw [Finset.sum_pair hne]
      simp only [Ne.symm hne, ite_true, ite_false, hg]
      ring)
  have hbu : bu ∈ ({bu, se} : Finset W.Being) := by simp
  have hse : se ∈ ({bu, se} : Finset W.Being) := by simp
  refine ⟨lC, hlC, fun s => ⟨?_, ?_, fun b hb hb' => ?_⟩⟩
  · rw [hw s bu]; simp only [hbu, ite_true, hg]; ring
  · rw [hw s se]; simp only [hse, Ne.symm hne, ite_true, ite_false, hg]; ring
  · have hb'' : b ∉ ({bu, se} : Finset W.Being) := by simp [hb, hb']
    rw [hw s b]; simp only [hb'', ite_false]; ring

open Classical in

def LessConcentratedC (C : Contract W) (K : Control C) (H : Finset (W.Being ⊕ W.Entity)) (d : Domain)
    (l' l : C.Law) : Prop :=
  (∀ s c, ctrlPower C K.owner H l' s d c ≤ ctrlPower C K.owner H l s d c) ∧
    ∃ s c, ctrlPower C K.owner H l' s d c < ctrlPower C K.owner H l s d c

open Classical in

def DeconcentratedC (C : Contract W) (K : Control C) (H : Finset (W.Being ⊕ W.Entity)) (κ : Domain → ℝ)
    (l : C.Law) : Prop :=
  ∀ s d c, ctrlPower C K.owner H l s d c ≤ κ d

open Classical in

theorem DeconcentratedC.deconcentrated {K : Control C} {H : Finset (W.Being ⊕ W.Entity)} {κ : Domain → ℝ}
    {l : C.Law} (h : DeconcentratedC C K H κ l) : ∀ s d, ∀ x ∈ H, C.power l s d x ≤ κ d :=
  fun s d => cap_of_ctrlCap fun c => h s d c

def CheckedC (C : Contract W) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
  (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ C.feasible, LessConcentratedC C K H d l' l ∧ C.Superior l' l)

theorem CheckedC.checkedH {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : CheckedC C holder K l) :
    CheckedH C holder l :=
  ⟨fun o => (h.1 o).imp fun _ ho => ⟨K.ne_of_not_same ho.1, ho.2⟩,
    fun a ha => (h.2.1 a ha).imp fun _ ⟨o', ho⟩ => ⟨o', K.ne_of_not_same ho.1, ho.2⟩, h.2.2.1⟩

theorem Justified.not_too_concentratedC {K : Control C} {l : C.Law} (h : C.Justified l) :
    (∀ d, ¬ ∃ l' ∈ C.feasible, C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
    (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ C.feasible, LessConcentratedC C K H d l' l ∧ C.Superior l' l) :=
  ⟨h.not_too_concentrated, fun _ _ ⟨l', hl', _, hs⟩ => h.2 l' hl' hs⟩

theorem CheckedH.checkedC {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : CheckedH C holder l)
    (hK : ∀ o o', holder o ≠ holder o' → ¬ K.Same (holder o) (holder o')) (hj : C.Justified l) :
    CheckedC C holder K l :=
  ⟨fun o => (h.1 o).imp fun _ ho => ⟨hK _ _ ho.1, ho.2⟩,
    fun a ha => (h.2.1 a ha).imp fun _ ⟨o', ho⟩ => ⟨o', hK _ _ ho.1, ho.2⟩, h.2.2,
    (Justified.not_too_concentratedC (K := K) hj).2⟩

def NoSurrenderEnforced (C : Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → bySurrender l b x → ¬ irreversible l b x

theorem noSurrenderEnforced_of_none {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : ∀ b x, ¬ C.free l b x → ¬ bySurrender l b x) : NoSurrenderEnforced C bySurrender irreversible l :=
  fun b x hx hb => absurd hb (h b x hx)

theorem noSurrenderEnforced_of_free {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : ∀ b x, C.free l b x) : NoSurrenderEnforced C bySurrender irreversible l :=
  fun b x hx => absurd (h b x) hx

def PaternalismRules (C : Contract W) (L : Liberties C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Set C.Law :=
  {l | C.ExAnteFreedomStrict L.competent L.lift l ∧ NoSurrenderEnforced C bySurrender irreversible l}

theorem mem_paternalismRules_of_free (L : Liberties C)
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} (h : ∀ b x, C.free l b x) :
    l ∈ PaternalismRules C L bySurrender irreversible :=
  ⟨fun b x hx => absurd (h b x) hx, noSurrenderEnforced_of_free h⟩

end Contract

structure BadMinority {W : World} (C : Contract W) : Prop where
  lt_half : ∀ b, W.actor b → 2 * C.pBad b < ∑ s ∈ C.states, C.prob s

namespace BadMinority

variable {W : World} {C : Contract W}

theorem share_lt_half (h : BadMinority C) {b : W.Being} (hb : W.actor b) :
    C.pBad b / ∑ s ∈ C.states, C.prob s < 1 / 2 := by
  have hP : 0 < ∑ s ∈ C.states, C.prob s :=
    lt_of_le_of_lt (mul_nonneg zero_le_two (Contract.pBad_nonneg (C := C) b)) (h.lt_half b hb)
  rw [div_lt_iff₀ hP]
  linarith [h.lt_half b hb]

theorem good_share_gt_half (h : BadMinority C) {b : W.Being} (hb : W.actor b) :
    1 / 2 < 1 - C.pBad b / ∑ s ∈ C.states, C.prob s := by
  linarith [h.share_lt_half hb]

open Classical in

theorem not_two (h : BadMinority C) {a b : W.Being} (ha : W.actor a) (hb : W.actor b)
    (hab : ∀ x, W.actor x → x = a ∨ x = b) : False := by
  have key : ∀ s ∈ C.states, C.prob s ≤ C.prob s * (if C.bad s a then 1 else 0) +
      C.prob s * (if C.bad s b then 1 else 0) := by
    intro s _
    obtain ⟨x, hx⟩ := C.some_bad s
    have hp := (C.prob_pos s).le
    rcases hab x (C.bad_actor s x hx) with rfl | rfl
    · simp only [hx, ite_true]; split_ifs <;> linarith
    · simp only [hx, ite_true]; split_ifs <;> linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Contract.sum_ite_bad, Contract.sum_ite_bad] at hsum
  have h1 := h.lt_half a ha
  have h2 := h.lt_half b hb
  linarith

end BadMinority

structure Windfalls {W : World} (C : Contract W) where
  gets : C.Law → C.State → W.Being → ℝ
  windfall : C.Law → C.State → W.Being → ℝ
  windfall_nonneg : ∀ l s b, 0 ≤ windfall l s b
  welfare_eq : ∀ l s b, C.welfare l s b = gets l s b - windfall l s b

namespace Windfalls

variable {W : World} {C : Contract W}

theorem welfare_le_gets (F : Windfalls C) (l : C.Law) (s : C.State) (b : W.Being) :
    C.welfare l s b ≤ F.gets l s b := by
  rw [F.welfare_eq]; linarith [F.windfall_nonneg l s b]

def ofGain (C : Contract W) (gain : C.Law → C.State → W.Being → ℝ) (h : ∀ l s b, 0 ≤ gain l s b) : Windfalls C where
  gets l s b := C.welfare l s b + gain l s b
  windfall := gain
  windfall_nonneg := h
  welfare_eq _ _ _ := by ring

end Windfalls

structure Disapproval {W : World} (C : Contract W) where
  felt : C.Law → C.State → W.Being → ℝ
  disapproval : C.Law → C.State → W.Being → ℝ
  disapproval_nonneg : ∀ l s c, 0 ≤ disapproval l s c
  welfare_eq : ∀ l s c, C.welfare l s c = felt l s c + disapproval l s c

namespace Disapproval

variable {W : World} {C : Contract W}

def Only (D : Disapproval C) (l l' : C.Law) (b : W.Being) : Prop :=
  ∀ s c, c ≠ b → D.felt l s c - D.felt l' s c ≤ D.disapproval l' s c - D.disapproval l s c

theorem welfare_le_of_only (D : Disapproval C) {l l' : C.Law} {b : W.Being} (h : D.Only l l' b) :
    ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c := by
  intro s c hc
  rw [D.welfare_eq, D.welfare_eq]
  linarith [h s c hc]

end Disapproval

structure PrinciplesV3 {W : World} (C : Contract W) (I : Institutions C) (l : C.Law) : Prop where
  equal_rights : C.EqualRightsAmong C.AlikeV l
  proportionality : C.ProportionateV l
  checks_and_balances : C.CheckedC I.holder I.toControl l
  subsidiarity : C.SubsidiaryCapable I.move I.can l
  protection_from_suffering : C.ProtectsExAnte l
  efficiency : C.Efficient l
  freedom : C.ExAnteFreedom I.competent I.lift l
  environment : C.ProtectsEnvForGood l

theorem PrinciplesV3.toV2 {W : World} {C : Contract W} {I : Institutions C} {l : C.Law} (h : PrinciplesV3 C I l) :
    PrinciplesV2 C I l :=
  ⟨h.equal_rights, h.proportionality, h.checks_and_balances.checkedH, h.subsidiarity, h.protection_from_suffering,
    h.efficiency, h.freedom, h.environment⟩

namespace Contract

variable {W : World} {C : Contract W}

def stepSuffering (C : Contract W) (S : Set C.Law) : Set C.Law :=
  filterOr C S (VeiledProtects C)

def stepFreedom (C : Contract W) (I : Institutions C) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepSuffering C S) (WeighedFreedomStrict C I.competent I.lift)

def stepChecks (C : Contract W) (I : Institutions C) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepFreedom C I S) (CheckedC C I.holder I.toControl)

def stepRights (C : Contract W) (I : Institutions C) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepChecks C I S) fun l => EqualRightsAmong C (AlikeV C) l

def stepFloor (C : Contract W) (I : Institutions C) (t : ℝ) (S : Set C.Law) : Set C.Law :=
  filterOr C (stepRights C I S) (Floor C t)

theorem stepFloor_subset (I : Institutions C) (t : ℝ) (S : Set C.Law) : stepFloor C I t S ⊆ S :=
  fun _ h => filterOr_subset _ _ (filterOr_subset _ _ (filterOr_subset _ _ (filterOr_subset _ _
    (filterOr_subset _ _ h))))

theorem stepFloor_nonempty (I : Institutions C) (t : ℝ) {S : Set C.Law} (h : S.Nonempty) :
    (stepFloor C I t S).Nonempty :=
  filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ h))))

theorem mem_stepFloor {I : Institutions C} {t : ℝ} {S : Set C.Law} {l : C.Law} (h : l ∈ S)
    (h0 : VeiledProtects C l) (h1 : WeighedFreedomStrict C I.competent I.lift l) (h2 : CheckedC C I.holder I.toControl l)
    (h3 : EqualRightsAmong C (AlikeV C) l) (h4 : Floor C t l) : l ∈ stepFloor C I t S :=
  mem_filterOr (mem_filterOr (mem_filterOr (mem_filterOr (mem_filterOr h h0) h1) h2) h3) h4

theorem stepFloor_subset_freedom (I : Institutions C) (t : ℝ) (S : Set C.Law) :
    stepFloor C I t S ⊆ stepFreedom C I S :=
  fun _ h => filterOr_subset _ _ (filterOr_subset _ _ (filterOr_subset _ _ h))

theorem stepFloor_suffering {I : Institutions C} {t : ℝ} {S : Set C.Law} (h : ∃ l ∈ S, VeiledProtects C l)
    {l : C.Law} (hl : l ∈ stepFloor C I t S) : VeiledProtects C l :=
  filterOr_of_exists h (filterOr_subset _ _ (stepFloor_subset_freedom I t S hl))

theorem stepFloor_freedom {I : Institutions C} {t : ℝ} {S : Set C.Law}
    (h : ∃ l ∈ stepSuffering C S, WeighedFreedomStrict C I.competent I.lift l) {l : C.Law} (hl : l ∈ stepFloor C I t S) :
    WeighedFreedomStrict C I.competent I.lift l :=
  filterOr_of_exists h (stepFloor_subset_freedom I t S hl)

theorem stepFloor_floor {I : Institutions C} {t : ℝ} {S : Set C.Law} (h : ∃ l ∈ stepRights C I S, Floor C t l)
    {l : C.Law} (hl : l ∈ stepFloor C I t S) : Floor C t l :=
  filterOr_of_exists h hl

def cascadeSuffering (C : Contract W) : Set C.Law :=
  stepSuffering C {l | C.Justified l}

def cascadeFreedom (C : Contract W) (I : Institutions C) : Set C.Law :=
  stepFreedom C I {l | C.Justified l}

def cascadeChecks (C : Contract W) (I : Institutions C) : Set C.Law :=
  stepChecks C I {l | C.Justified l}

def cascadeRights (C : Contract W) (I : Institutions C) : Set C.Law :=
  stepRights C I {l | C.Justified l}

def cascadeFloor (C : Contract W) (I : Institutions C) (t : ℝ) : Set C.Law :=
  stepFloor C I t {l | C.Justified l}

def Cascade (C : Contract W) (I : Institutions C) (t : ℝ) : Set C.Law :=
  cascadeFloor C I t

theorem cascade_justified {I : Institutions C} {t : ℝ} {l : C.Law} (h : l ∈ Cascade C I t) : C.Justified l :=
  stepFloor_subset I t _ h

theorem cascade_nonempty (I : Institutions C) (t : ℝ) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (Cascade C I t).Nonempty :=
  stepFloor_nonempty I t (exists_justified hfin hne)

theorem mem_cascade {I : Institutions C} {t : ℝ} {l : C.Law} (h : C.Justified l) (h0 : VeiledProtects C l)
    (h1 : WeighedFreedomStrict C I.competent I.lift l) (h2 : CheckedC C I.holder I.toControl l)
    (h3 : EqualRightsAmong C (AlikeV C) l) (h4 : Floor C t l) : l ∈ Cascade C I t :=
  mem_stepFloor h h0 h1 h2 h3 h4

theorem cascade_floor {I : Institutions C} {t : ℝ} (h : ∃ l ∈ cascadeRights C I, Floor C t l) {l : C.Law}
    (hl : l ∈ Cascade C I t) : Floor C t l :=
  stepFloor_floor h hl

theorem cascade_suffering {I : Institutions C} {t : ℝ} (h : ∃ l, C.Justified l ∧ VeiledProtects C l) {l : C.Law}
    (hl : l ∈ Cascade C I t) : VeiledProtects C l :=
  stepFloor_suffering (by obtain ⟨l', h1, h2⟩ := h; exact ⟨l', h1, h2⟩) hl

theorem cascade_freedom {I : Institutions C} {t : ℝ} (h : ∃ l ∈ cascadeSuffering C, WeighedFreedomStrict C I.competent I.lift l)
    {l : C.Law} (hl : l ∈ Cascade C I t) : WeighedFreedomStrict C I.competent I.lift l :=
  stepFloor_freedom h hl

theorem cascade_subset_freedom (I : Institutions C) (t : ℝ) : Cascade C I t ⊆ cascadeFreedom C I :=
  stepFloor_subset_freedom I t _

theorem mem_cascadeSuffering {l : C.Law} (h : C.Justified l)
    (h0 : VeiledProtects C l ∨ ∀ l', C.Justified l' → ¬ VeiledProtects C l') : l ∈ cascadeSuffering C :=
  ⟨h, h0.imp id fun h' l' hl' => h' l' hl'⟩

@[deprecated Cascade (since := "2026-12-14")]
def Order (C : Contract W) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Set C.Law :=
  stepFloor C I t {l | C.JustifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible) l}

theorem order_nonempty (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) : (Order C I t bySurrender irreversible).Nonempty := by
  obtain ⟨l, hl⟩ := exists_justifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible) hfin hne
  exact stepFloor_nonempty I t ⟨l, hl⟩

theorem order_justifiedWithin {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : l ∈ Order C I t bySurrender irreversible)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    C.JustifiedWithin (PaternalismRules C I.toLiberties bySurrender irreversible) l :=
  (stepFloor_subset I t _ h).1 hR

theorem order_justified_of_none {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : l ∈ Order C I t bySurrender irreversible)
    (hR : ¬ (PaternalismRules C I.toLiberties bySurrender irreversible ∩ C.feasible).Nonempty) :
    C.Justified l :=
  (stepFloor_subset I t _ h).2 hR

theorem justified_mem_order_base {L : Liberties C}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law} (h : C.Justified l)
    (hR : l ∈ PaternalismRules C L bySurrender irreversible) :
    C.JustifiedFallback (PaternalismRules C L bySurrender irreversible) l :=
  ⟨fun _ => justifiedWithin_of_justified h hR, fun _ => h⟩

open Classical in

noncomputable def margin (C : Contract W) (V : Finset W.Being) (l l' : C.Law) : ℝ :=
  ∑ b ∈ V.filter (fun b => C.expWelfare l' b < C.expWelfare l b), C.chance b -
    ∑ b ∈ V.filter (fun b => C.expWelfare l b < C.expWelfare l' b), C.chance b

theorem margin_swap (V : Finset W.Being) (l l' : C.Law) : margin C V l' l = - margin C V l l' := by
  unfold margin; ring

open Classical in

noncomputable def electorate (C : Contract W) (task : C.Task) (j : C.Level) (E : Finset W.Being) : Finset W.Being :=
  E.filter fun b => b ∈ C.affected task ∧ b ∈ C.scope j ∧ W.party b

def Decides (C : Contract W) (V : Levels C) (task : C.Task) (j : C.Level) : Prop :=
  Capable C V.move V.can j task ∧ ∀ k, C.smaller k j → ¬ Capable C V.move V.can k task

def Unbeaten (C : Contract W) (V : Finset W.Being) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ S, ¬ 0 < margin C V l' l

noncomputable def Decision (C : Contract W) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) : Set C.Law :=
  filterOr C (Order C I t bySurrender irreversible)
    (Unbeaten C (electorate C task j E) (Order C I t bySurrender irreversible))

theorem decision_subset (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (task : C.Task) (j : C.Level) (E : Finset W.Being) :
    Decision C I t bySurrender irreversible task j E ⊆ Order C I t bySurrender irreversible :=
  filterOr_subset _ _

theorem decision_nonempty (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (Decision C I t bySurrender irreversible task j E).Nonempty :=
  filterOr_nonempty _ (order_nonempty I t bySurrender irreversible hfin hne)

theorem decision_eq_of_winner {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l : C.Law} (hl : l ∈ Order C I t bySurrender irreversible)
    (hwin : ∀ l' ∈ Order C I t bySurrender irreversible, l' ≠ l → 0 < margin C (electorate C task j E) l l') :
    Decision C I t bySurrender irreversible task j E = {l} := by
  have hU : Unbeaten C (electorate C task j E) (Order C I t bySurrender irreversible) l := by
    intro l' hl' hpos
    by_cases he : l' = l
    · subst he; unfold margin at hpos; simp at hpos
    · have := hwin l' hl' he
      rw [margin_swap] at hpos
      linarith
  ext l'
  constructor
  · intro h
    by_contra hne
    have hne' : l' ≠ l := hne
    have hU' := filterOr_of_exists ⟨l, hl, hU⟩ h
    exact hU' l hl (hwin l' h.1 hne')
  · rintro rfl
    exact mem_filterOr hl hU

end Contract

end Lex

namespace Lex

namespace Contract

def felt (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ 0 - φ (-x)

theorem felt_id (x : ℝ) : felt id x = x := by simp [felt]

theorem felt_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ felt φ x :=
  sub_nonneg.2 (hφ (by linarith))

theorem felt_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x * felt φ y ≤ y * felt φ x := by
  rcases eq_or_lt_of_le (hy.trans hyx) with h0 | hx
  · have hy0 : y = 0 := le_antisymm (by linarith) hy
    subst hy0
    rw [← h0]
  · have key := chord_le hφ.2 (show -x < 0 by linarith) (show -x ≤ -y by linarith)
      (show -y ≤ 0 by linarith)
    have hD : (φ 0 - φ (-x)) / (0 - -x) * (-y - -x) = (φ 0 - φ (-x)) * (x - y) / x := by
      rw [show (0 : ℝ) - -x = x by ring, show -y - -x = x - y by ring]
      ring
    rw [hD] at key
    have h2 := mul_le_mul_of_nonneg_left key hx.le
    have h3 : x * ((φ 0 - φ (-x)) * (x - y) / x) = (φ 0 - φ (-x)) * (x - y) := by
      field_simp
    rw [mul_add, h3] at h2
    unfold felt
    nlinarith

theorem felt_min {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    felt (fun x => min x (-b)) a = a - b ∧ felt (fun x => min x (-b)) b = 0 := by
  simp only [felt]
  constructor
  · rw [min_eq_right (by linarith : -b ≤ 0), min_eq_left (by linarith : -a ≤ -b)]
    ring
  · rw [min_eq_right (by linarith : -b ≤ 0), min_self]
    ring

theorem felt_ratio_of_concave {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    x * felt φ y ≤ y * felt φ x := by
  rcases eq_or_lt_of_le (hy.trans hyx) with h0 | hx
  · have hy0 : y = 0 := le_antisymm (by linarith) hy
    subst hy0
    rw [← h0]
  · have key := chord_le hφ (show -x < 0 by linarith) (show -x ≤ -y by linarith)
      (show -y ≤ 0 by linarith)
    have hD : (φ 0 - φ (-x)) / (0 - -x) * (-y - -x) = (φ 0 - φ (-x)) * (x - y) / x := by
      rw [show (0 : ℝ) - -x = x by ring, show -y - -x = x - y by ring]
      ring
    rw [hD] at key
    have h2 := mul_le_mul_of_nonneg_left key hx.le
    have h3 : x * ((φ 0 - φ (-x)) * (x - y) / x) = (φ 0 - φ (-x)) * (x - y) := by
      field_simp
    rw [mul_add, h3] at h2
    unfold felt
    nlinarith

section Relabel

variable {ι σ : Type*} (w : ι → ℝ) (E : Finset ι) (S : Finset σ) (pr : σ → ℝ) (fav : σ → ι → Prop)

noncomputable def turnout : ℝ := ∑ i ∈ E, w i

open Classical in

noncomputable def sfor (s : σ) : ℝ := ∑ i ∈ E.filter (fav s), w i

open Classical in

noncomputable def wcost (a b e : ℝ) (pass : σ → Prop) : ℝ :=
  ∑ s ∈ S, pr s * (if pass s then a * (turnout w E - sfor w E fav s) + e else b * sfor w E fav s)

theorem sfor_not (s : σ) : sfor w E (fun s i => ¬ fav s i) s = turnout w E - sfor w E fav s := by
  classical
  unfold sfor turnout
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : fav s i <;> simp [h]

end Relabel

end Contract

end Lex

namespace Lex

def IsBest (g : ℕ → ℝ) (K q : ℕ) : Prop := q ≤ K ∧ ∀ m ≤ K, g m ≤ g q

def IsLargestBest (g : ℕ → ℝ) (K q : ℕ) : Prop := IsBest g K q ∧ ∀ m, q < m → m ≤ K → g m < g q

theorem exists_isLargestBest (g : ℕ → ℝ) (K : ℕ) : ∃ q, IsLargestBest g K q := by
  classical
  obtain ⟨q₀, hq₀, hmax⟩ := (range (K + 1)).exists_max_image g ⟨0, by simp⟩
  have hS : ((range (K + 1)).filter fun m => g m = g q₀).Nonempty := ⟨q₀, mem_filter.2 ⟨hq₀, rfl⟩⟩
  obtain ⟨hqr, hqg⟩ := mem_filter.1 (max'_mem _ hS)
  refine ⟨_, ⟨Nat.lt_succ_iff.1 (mem_range.1 hqr), fun m hm => ?_⟩, fun m hqm hmK => ?_⟩
  · rw [hqg]
    exact hmax m (mem_range.2 (Nat.lt_succ_of_le hm))
  · rw [hqg]
    have hmr : m ∈ range (K + 1) := mem_range.2 (Nat.lt_succ_of_le hmK)
    rcases (hmax m hmr).lt_or_eq with h | h
    · exact h
    · exact absurd (le_max' _ m (mem_filter.2 ⟨hmr, h⟩)) (not_le.2 hqm)

theorem sub_lt_of_isLargestBest {g h : ℕ → ℝ} {K q : ℕ} (hq : IsLargestBest g K q) (hh : Monotone h)
    {m : ℕ} (hqm : q < m) (hmK : m ≤ K) : g m - h m < g q - h q := by
  have h1 := hq.2 m hqm hmK
  have h2 := hh hqm.le
  linarith

theorem le_of_isBest_sub {g h : ℕ → ℝ} {K p q : ℕ} (hp : IsBest (fun n => g n - h n) K p)
    (hq : IsLargestBest g K q) (hh : Monotone h) : p ≤ q := by
  by_contra hc
  have h1 := sub_lt_of_isLargestBest hq hh (not_le.1 hc) hp.1
  have h2 : g q - h q ≤ g p - h p := hp.2 q hq.1.1
  linarith

theorem foc_of_isBest {g : ℕ → ℝ} {K p : ℕ} (hp : IsBest g K p) :
    (0 < p → g (p - 1) ≤ g p) ∧ (p < K → g (p + 1) ≤ g p) :=
  ⟨fun _ => hp.2 _ (by have := hp.1; omega), fun h => hp.2 _ (by omega)⟩

theorem isBest_of_crossing {g : ℕ → ℝ} (hd : Antitone fun n => g (n + 1) - g n) {K q : ℕ} (hqK : q ≤ K)
    (hbefore : 0 < q → g (q - 1) ≤ g q) (hat : g (q + 1) ≤ g q) : IsBest g K q := by
  refine ⟨hqK, fun m _ => ?_⟩
  have h1 : ∀ j < q, (fun n => -g n) (j + 1) ≤ (fun n => -g n) j := by
    intro j hj
    have a : g (q - 1 + 1) - g (q - 1) ≤ g (j + 1) - g j := hd (show j ≤ q - 1 by omega)
    rw [show q - 1 + 1 = q by omega] at a
    have c := hbefore (by omega)
    show -g (j + 1) ≤ -g j
    linarith
  have h2 : ∀ j, q ≤ j → (fun n => -g n) j ≤ (fun n => -g n) (j + 1) := by
    intro j hj
    have a : g (j + 1) - g j ≤ g (q + 1) - g q := hd hj
    show -g j ≤ -g (j + 1)
    linarith
  have key : -g q ≤ -g m := Contract.le_of_steps h1 h2 m
  linarith

theorem isBest_interior {g : ℕ → ℝ} {K p : ℕ} (hK : 1 ≤ K) (hfirst : g 0 < g 1) (hlast : g K < g (K - 1))
    (hp : IsBest g K p) : 0 < p ∧ p < K := by
  constructor
  · rcases Nat.eq_zero_or_pos p with h | h
    · subst h
      have := hp.2 1 hK
      linarith
    · exact h
  · rcases lt_or_eq_of_le hp.1 with h | h
    · exact h
    · subst h
      have := hp.2 (p - 1) (by omega)
      linarith

namespace Selection

variable {ι : Type*}

noncomputable def gain (I : Finset ι) (w v : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ i ∈ I, w i * (if d i then v i else 0)

noncomputable def best (v : ι → ℝ) (i : ι) : Bool := decide (0 < v i)

theorem term_le_best (d : Bool) (v : ℝ) : (if d then v else 0) ≤ (if decide (0 < v) then v else 0) := by
  by_cases h : 0 < v
  · have h' : decide (0 < v) = true := decide_eq_true h
    rw [h']
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h.le
    · simp only [↓reduceIte, le_refl]
  · have h' : decide (0 < v) = false := decide_eq_false h
    push Not at h
    rw [h']
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte, le_refl]
    · simp only [↓reduceIte, Bool.false_eq_true]; exact h

def Mismatch (v : ι → ℝ) (d : ι → Bool) (i : ι) : Prop :=
  (d i = true ∧ v i < 0) ∨ (d i = false ∧ 0 < v i)

theorem term_lt_best {d : Bool} {v : ℝ} (h : (d = true ∧ v < 0) ∨ (d = false ∧ 0 < v)) :
    (if d then v else 0) < (if decide (0 < v) then v else 0) := by
  rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · simp [not_lt.2 hv.le, hv]
  · simp [hv]

theorem gain_le_best (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (v : ι → ℝ) (d : ι → Bool) :
    gain I w v d ≤ gain I w v (best v) :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (term_le_best (d i) (v i)) (hw i hi)

theorem gain_lt_best (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (v : ι → ℝ) (d : ι → Bool) {i₀ : ι}
    (hi : i₀ ∈ I) (hw₀ : 0 < w i₀) (hm : Mismatch v d i₀) : gain I w v d < gain I w v (best v) :=
  Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (term_le_best (d i) (v i)) (hw i hi))
    ⟨i₀, hi, mul_lt_mul_of_pos_left (term_lt_best hm) hw₀⟩

theorem gain_eq_best (I : Finset ι) (w v : ι → ℝ) (d : ι → Bool)
    (h : ∀ i ∈ I, w i ≠ 0 → v i ≠ 0 → d i = best v i) : gain I w v d = gain I w v (best v) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hw : w i = 0
  · simp [hw]
  by_cases hv : v i = 0
  · simp [hv]
  rw [h i hi hw hv]
end Selection

def Beats {ι α : Type*} [Fintype ι] (u : ι → α → ℤ) (a b : α) : Prop :=
  (univ.filter fun i => u i a < u i b).card < (univ.filter fun i => u i b < u i a).card

instance {ι α : Type*} [Fintype ι] (u : ι → α → ℤ) (a b : α) : Decidable (Beats u a b) := by
  unfold Beats; infer_instance

section Calculus

open Filter Topology

theorem hasDerivAt_line {u : ℝ → ℝ} {A a : ℝ} (k : ℝ) (h : HasDerivAt u A a) :
    HasDerivAt (fun ε => u (a + ε * k)) (A * k) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => a + ε * k) k 0 := (hasDerivAt_mul_const k).const_add a
  have h2 : HasDerivAt u A ((fun ε : ℝ => a + ε * k) 0) := by simpa using h
  exact HasDerivAt.comp (0 : ℝ) h2 h1

theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0) (hD : 0 < D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f 0 < f ε := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hD), self_mem_nhdsWithin] with ε hε hpos
  have hp : (0 : ℝ) < ε := hpos
  rw [zero_add, smul_eq_mul] at hε
  have e : f ε - f 0 = ε * (ε⁻¹ * (f ε - f 0)) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have : 0 < f ε - f 0 := by rw [e]; exact mul_pos hp hε
  linarith

theorem eventually_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {D : ℝ} (hf : HasDerivAt f D 0) (hD : D < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < f 0 := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (gt_mem_nhds hD), self_mem_nhdsWithin] with ε hε hpos
  have hp : (0 : ℝ) < ε := hpos
  rw [zero_add, smul_eq_mul] at hε
  have e : f ε - f 0 = ε * (ε⁻¹ * (f ε - f 0)) := by rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have : f ε - f 0 < 0 := by rw [e]; exact mul_neg_of_pos_of_neg hp hε
  linarith

end Calculus

namespace Contract

variable {W : World} {C : Contract W}

open Filter

theorem foldl_rules_subset (rules : List (Set C.Law)) (S : Set C.Law) :
    rules.foldl (fun S R => filterOr C S (· ∈ R)) S ⊆ S := by
  induction rules generalizing S with
  | nil => exact subset_rfl
  | cons R rs ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (filterOr_subset _ _)

theorem foldl_rules_nonempty (rules : List (Set C.Law)) {S : Set C.Law} (h : S.Nonempty) :
    (rules.foldl (fun S R => filterOr C S (· ∈ R)) S).Nonempty := by
  induction rules generalizing S with
  | nil => exact h
  | cons R rs ih =>
    rw [List.foldl_cons]
    exact ih (filterOr_nonempty _ h)

theorem foldl_rules_eq_of_all (rules : List (Set C.Law)) {S : Set C.Law} (h : ∃ l ∈ S, ∀ R ∈ rules, l ∈ R) :
    rules.foldl (fun S R => filterOr C S (· ∈ R)) S = {l | l ∈ S ∧ ∀ R ∈ rules, l ∈ R} := by
  induction rules generalizing S with
  | nil => ext l; simp
  | cons R rs ih =>
    obtain ⟨l0, hl0, hall⟩ := h
    have h0R : l0 ∈ R := hall R (List.mem_cons.2 (Or.inl rfl))
    have hR : filterOr C S (· ∈ R) = {l | l ∈ S ∧ l ∈ R} := by
      ext l
      exact ⟨fun hl => ⟨hl.1, filterOr_of_exists ⟨l0, hl0, h0R⟩ hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩
    rw [List.foldl_cons, hR, ih (S := {l | l ∈ S ∧ l ∈ R}) ⟨l0, ⟨hl0, h0R⟩, fun R' hR' => hall R' (List.mem_cons.2 (Or.inr hR'))⟩]
    ext l
    simp only [Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    tauto

def ruleBase (C : Contract W) (rules : List (Set C.Law)) : Set C.Law :=
  rules.foldl (fun S R => filterOr C S (· ∈ R)) C.feasible

theorem ruleBase_subset (rules : List (Set C.Law)) : ruleBase C rules ⊆ C.feasible :=
  foldl_rules_subset rules _

theorem ruleBase_nonempty (rules : List (Set C.Law)) (h : C.feasible.Nonempty) : (ruleBase C rules).Nonempty :=
  foldl_rules_nonempty rules h

theorem ruleBase_eq_of_all {rules : List (Set C.Law)} (h : ∃ l ∈ C.feasible, ∀ R ∈ rules, l ∈ R) :
    ruleBase C rules = {l | l ∈ C.feasible ∧ ∀ R ∈ rules, l ∈ R} :=
  foldl_rules_eq_of_all rules h

theorem mem_ruleBase_of_all {rules : List (Set C.Law)} {l : C.Law} (hl : l ∈ C.feasible)
    (hall : ∀ R ∈ rules, l ∈ R) : l ∈ ruleBase C rules := by
  rw [ruleBase_eq_of_all ⟨l, hl, hall⟩]
  exact ⟨hl, hall⟩

theorem ruleBase_nil : ruleBase C [] = C.feasible := rfl

theorem ruleBase_single (R : Set C.Law) : ruleBase C [R] = filterOr C C.feasible (· ∈ R) := rfl

theorem ruleBase_append (rules : List (Set C.Law)) (R : Set C.Law) :
    ruleBase C (rules ++ [R]) = filterOr C (ruleBase C rules) (· ∈ R) := by
  unfold ruleBase
  rw [List.foldl_append]
  rfl

def JustifiedRules (C : Contract W) (rules : List (Set C.Law)) (l : C.Law) : Prop :=
  C.JustifiedWithin (ruleBase C rules) l

theorem justifiedWithin_feasible_iff {l : C.Law} : C.JustifiedWithin C.feasible l ↔ C.Justified l :=
  ⟨fun h => ⟨h.1, fun l' hl' => h.2.2 l' hl' hl'⟩, fun h => ⟨h.1, h.1, fun l' hl' _ => h.2 l' hl'⟩⟩

theorem justifiedWithin_inter_feasible_iff {R : Set C.Law} {l : C.Law} :
    C.JustifiedWithin {l | l ∈ C.feasible ∧ l ∈ R} l ↔ C.JustifiedWithin R l :=
  ⟨fun h => ⟨h.1, h.2.1.2, fun l' hl' hR => h.2.2 l' hl' ⟨hl', hR⟩⟩,
    fun h => ⟨h.1, ⟨h.1, h.2.1⟩, fun l' hl' hR => h.2.2 l' hl' hR.2⟩⟩

theorem justifiedRules_nil {l : C.Law} : JustifiedRules C [] l ↔ C.Justified l :=
  justifiedWithin_feasible_iff

theorem justifiedRules_single_iff {R : Set C.Law} {l : C.Law} :
    JustifiedRules C [R] l ↔ C.JustifiedFallback R l := by
  unfold JustifiedRules
  rw [ruleBase_single]
  by_cases hR : (R ∩ C.feasible).Nonempty
  · have e : filterOr C C.feasible (· ∈ R) = {l | l ∈ C.feasible ∧ l ∈ R} := by
      obtain ⟨l0, h0R, h0F⟩ := hR
      ext l
      exact ⟨fun hl => ⟨hl.1, filterOr_of_exists ⟨l0, h0F, h0R⟩ hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩
    rw [e, justifiedWithin_inter_feasible_iff]
    exact ⟨fun h => ⟨fun _ => h, fun h' => absurd hR h'⟩, fun h => h.1 hR⟩
  · have e : filterOr C C.feasible (· ∈ R) = C.feasible :=
      filterOr_eq_of_not fun ⟨l0, h0F, h0R⟩ => hR ⟨l0, h0R, h0F⟩
    rw [e, justifiedWithin_feasible_iff]
    exact ⟨fun h => ⟨fun h' => absurd h' hR, fun _ => h⟩, fun h => h.2 hR⟩

theorem exists_justifiedRules (rules : List (Set C.Law)) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l, JustifiedRules C rules l := by
  obtain ⟨l0, hl0⟩ := ruleBase_nonempty rules hne
  exact exists_justifiedWithin_of_finite _ hfin ⟨l0, hl0, ruleBase_subset rules hl0⟩

theorem justifiedRules_of_justified {rules : List (Set C.Law)} {l : C.Law} (hj : C.Justified l)
    (hall : ∀ R ∈ rules, l ∈ R) : JustifiedRules C rules l :=
  ⟨hj.1, mem_ruleBase_of_all hj.1 hall, fun l' hl' _ => hj.2 l' hl'⟩

theorem JustifiedRules.mem_rules {rules : List (Set C.Law)} {l : C.Law} (h : JustifiedRules C rules l)
    (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) : ∀ R ∈ rules, l ∈ R := by
  have h2 : l ∈ ruleBase C rules := h.2.1
  rw [ruleBase_eq_of_all hall] at h2
  exact h2.2

theorem JustifiedRules.justifiedWithin_all {rules : List (Set C.Law)} {l : C.Law} (h : JustifiedRules C rules l)
    (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) : C.JustifiedWithin {l | ∀ R ∈ rules, l ∈ R} l := by
  have h' : C.JustifiedWithin (ruleBase C rules) l := h
  rw [ruleBase_eq_of_all hall] at h'
  exact ⟨h'.1, h'.2.1.2, fun l' hl' hR => h'.2.2 l' hl' ⟨hl', hR⟩⟩

theorem justifiedRules_append_iff_of_dominated (rules : List (Set C.Law)) (R : Set C.Law)
    (hdom : ∀ l ∈ ruleBase C rules, l ∉ R → ∃ l' ∈ ruleBase C rules, l' ∈ R ∧ C.Superior l' l) (l : C.Law) :
    JustifiedRules C (rules ++ [R]) l ↔ JustifiedRules C rules l := by
  unfold JustifiedRules
  rw [ruleBase_append]
  have hBF : ruleBase C rules ⊆ C.feasible := ruleBase_subset rules
  by_cases hex : ∃ l ∈ ruleBase C rules, l ∈ R
  · have e : filterOr C (ruleBase C rules) (· ∈ R) = {l | l ∈ ruleBase C rules ∧ l ∈ R} := by
      ext l
      exact ⟨fun hl => ⟨hl.1, filterOr_of_exists hex hl⟩, fun hl => mem_filterOr hl.1 hl.2⟩
    rw [e]
    constructor
    · rintro ⟨hf, ⟨hlB, -⟩, hno⟩
      refine ⟨hf, hlB, fun l' hl' hl'B hsup => ?_⟩
      by_cases hl'R : l' ∈ R
      · exact hno l' hl' ⟨hl'B, hl'R⟩ hsup
      · obtain ⟨l'', hl''B, hl''R, hsup'⟩ := hdom l' hl'B hl'R
        exact hno l'' (hBF hl''B) ⟨hl''B, hl''R⟩ (superior_trans hsup' hsup)
    · rintro ⟨hf, hlB, hno⟩
      have hlR : l ∈ R := by
        by_contra hlR
        obtain ⟨l', hl'B, -, hsup⟩ := hdom l hlB hlR
        exact hno l' (hBF hl'B) hl'B hsup
      exact ⟨hf, ⟨hlB, hlR⟩, fun l' hl' hl'BR => hno l' hl' hl'BR.1⟩
  · rw [filterOr_eq_of_not hex]

def OrderL (C : Contract W) (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) : Set C.Law :=
  stepFloor C I t {l | JustifiedRules C rules l}

theorem orderL_single (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    OrderL C I t [PaternalismRules C I.toLiberties bySurrender irreversible] =
      Order C I t bySurrender irreversible := by
  unfold OrderL Order
  congr 1
  ext l
  exact justifiedRules_single_iff

theorem orderL_subset (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) :
    OrderL C I t rules ⊆ {l | JustifiedRules C rules l} :=
  stepFloor_subset I t _

theorem orderL_nonempty (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : (OrderL C I t rules).Nonempty :=
  stepFloor_nonempty I t (exists_justifiedRules rules hfin hne)

theorem orderL_mem_rules {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (h : l ∈ OrderL C I t rules) (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) : ∀ R ∈ rules, l ∈ R :=
  JustifiedRules.mem_rules (orderL_subset I t rules h) hall

theorem orderL_justifiedWithin {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (h : l ∈ OrderL C I t rules) (hall : ∃ l' ∈ C.feasible, ∀ R ∈ rules, l' ∈ R) :
    C.JustifiedWithin {l | ∀ R ∈ rules, l ∈ R} l :=
  JustifiedRules.justifiedWithin_all (orderL_subset I t rules h) hall

theorem orderL_append_of_dominated (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (R : Set C.Law)
    (hdom : ∀ l ∈ ruleBase C rules, l ∉ R → ∃ l' ∈ ruleBase C rules, l' ∈ R ∧ C.Superior l' l) :
    OrderL C I t (rules ++ [R]) = OrderL C I t rules := by
  unfold OrderL
  congr 1
  ext l
  exact justifiedRules_append_iff_of_dominated rules R hdom l

theorem not_mem_orderL_of_better {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hR : ∀ R ∈ rules, l' ∈ R) (hpb : C.ParetoBetter l' l) : l ∉ OrderL C I t rules := by
  intro h
  have hj : JustifiedRules C rules l := orderL_subset I t rules h
  exact hj.2.2 l' hl' (mem_ruleBase_of_all hl' hR) (superior_of_paretoBetter hpb)

noncomputable def DecisionL (C : Contract W) (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task)
    (j : C.Level) (E : Finset W.Being) : Set C.Law :=
  filterOr C (OrderL C I t rules) (Unbeaten C (electorate C task j E) (OrderL C I t rules))

theorem decisionL_subset (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) : DecisionL C I t rules task j E ⊆ OrderL C I t rules :=
  filterOr_subset _ _

theorem decisionL_nonempty (I : Institutions C) (t : ℝ) (rules : List (Set C.Law)) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    (DecisionL C I t rules task j E).Nonempty :=
  filterOr_nonempty _ (orderL_nonempty I t rules hfin hne)

theorem decisionL_single (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (task : C.Task) (j : C.Level) (E : Finset W.Being) :
    DecisionL C I t [PaternalismRules C I.toLiberties bySurrender irreversible] task j E =
      Decision C I t bySurrender irreversible task j E := by
  unfold DecisionL Decision
  rw [orderL_single]

theorem not_mem_decisionL_of_better {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {task : C.Task}
    {j : C.Level} {E : Finset W.Being} {l l' : C.Law} (hl' : l' ∈ C.feasible) (hR : ∀ R ∈ rules, l' ∈ R)
    (hpb : C.ParetoBetter l' l) : l ∉ DecisionL C I t rules task j E :=
  fun h => not_mem_orderL_of_better hl' hR hpb (decisionL_subset I t rules task j E h)

def TortureRule (C : Contract W) (permits : C.Law → Prop) : Set C.Law := {l | ¬ permits l}

def SacrificeRule (C : Contract W) (kills : C.Law → Prop) : Set C.Law := {l | ¬ kills l}

def TRulesV4 (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits : C.Law → Prop) : List (Set C.Law) :=
  [PaternalismRules C L bySurrender irreversible, TortureRule C permits]

def TRulesV5 (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) : List (Set C.Law) :=
  [PaternalismRules C L bySurrender irreversible, TortureRule C permits, SacrificeRule C kills]

theorem tRulesV5_eq_append (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) :
    TRulesV5 C L bySurrender irreversible permits kills =
      TRulesV4 C L bySurrender irreversible permits ++ [SacrificeRule C kills] := rfl

theorem orderL_tRulesV4_eq_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits : C.Law → Prop)
    (hdom : ∀ l ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], permits l →
      ∃ l' ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], ¬ permits l' ∧ C.Superior l' l) :
    OrderL C I t (TRulesV4 C I.toLiberties bySurrender irreversible permits) =
      Order C I t bySurrender irreversible := by
  rw [← orderL_single]
  exact orderL_append_of_dominated I t _ (TortureRule C permits) fun l hl hn => by
    obtain ⟨l', hl', h1, h2⟩ := hdom l hl (not_not.1 hn)
    exact ⟨l', hl', h1, h2⟩

theorem orderL_tRulesV4_mem {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV4 C I.toLiberties bySurrender irreversible permits))
    (hex : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l') :
    l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l := by
  obtain ⟨l', hl', h1, h2⟩ := hex
  have hall := orderL_mem_rules h ⟨l', hl', fun R hR => by
    simp only [TRulesV4, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact h1
    · exact h2⟩
  exact ⟨hall _ (by simp [TRulesV4]), hall (TortureRule C permits) (by simp [TRulesV4])⟩

theorem orderL_tRulesV5_eq_v4 (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop)
    (hdom : ∀ l ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), kills l →
      ∃ l' ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧ C.Superior l' l) :
    OrderL C I t (TRulesV5 C I.toLiberties bySurrender irreversible permits kills) =
      OrderL C I t (TRulesV4 C I.toLiberties bySurrender irreversible permits) := by
  rw [tRulesV5_eq_append]
  exact orderL_append_of_dominated I t _ (SacrificeRule C kills) fun l hl hn => by
    obtain ⟨l', hl', h1, h2⟩ := hdom l hl (not_not.1 hn)
    exact ⟨l', hl', h1, h2⟩

theorem orderL_tRulesV5_eq_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop)
    (hdom : ∀ l ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], permits l →
      ∃ l' ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], ¬ permits l' ∧ C.Superior l' l)
    (hdomK : ∀ l ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), kills l →
      ∃ l' ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), ¬ kills l' ∧ C.Superior l' l) :
    OrderL C I t (TRulesV5 C I.toLiberties bySurrender irreversible permits kills) =
      Order C I t bySurrender irreversible := by
  rw [orderL_tRulesV5_eq_v4 I t bySurrender irreversible permits kills hdomK,
    orderL_tRulesV4_eq_order I t bySurrender irreversible permits hdom]

theorem orderL_tRulesV5_mem {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV5 C I.toLiberties bySurrender irreversible permits kills))
    (hex : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
      ¬ kills l') :
    l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧ ¬ kills l := by
  obtain ⟨l', hl', h1, h2, h3⟩ := hex
  have hall := orderL_mem_rules h ⟨l', hl', fun R hR => by
    simp only [TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3⟩
  exact ⟨hall _ (by simp [TRulesV5]), hall (TortureRule C permits) (by simp [TRulesV5]),
    hall (SacrificeRule C kills) (by simp [TRulesV5])⟩

theorem justifiedWithin_iff_of_dominated {S : Set C.Law}
    (hdom : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ C.Superior l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S := by
  constructor
  · rintro ⟨hf, hS, hno⟩
    refine ⟨⟨hf, fun l' hl' hsup => ?_⟩, hS⟩
    by_cases h' : l' ∈ S
    · exact hno l' hl' h' hsup
    · obtain ⟨l'', hl'', hS'', hsup''⟩ := hdom l' hl' h'
      exact hno l'' hl'' hS'' (superior_trans hsup'' hsup)
  · rintro ⟨hj, hS⟩
    exact justifiedWithin_of_justified hj hS

theorem not_mem_order_of_better {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hR : l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible) (hpb : C.ParetoBetter l' l) :
    l ∉ C.Order I t bySurrender irreversible := by
  intro h
  have hf : C.JustifiedFallback (C.PaternalismRules I.toLiberties bySurrender irreversible) l :=
    Contract.stepFloor_subset I t _ h
  exact (hf.1 ⟨l', hR, hl'⟩).2.2 l' hl' hR (Contract.superior_of_paretoBetter hpb)

theorem not_mem_decision_of_better {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {task : C.Task} {j : C.Level}
    {E : Finset W.Being} {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hR : l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible) (hpb : C.ParetoBetter l' l) :
    l ∉ C.Decision I t bySurrender irreversible task j E :=
  fun h => not_mem_order_of_better hl' hR hpb (Contract.decision_subset I t bySurrender irreversible task j E h)

section Slopes

theorem secant_anti {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {a x y : ℝ} (hxa : x ≠ a) (hya : y ≠ a)
    (hxy : x ≤ y) : (φ y - φ a) / (y - a) ≤ (φ x - φ a) / (x - a) := by
  have h := hφ.neg.secant_mono (Set.mem_univ a) (Set.mem_univ x) (Set.mem_univ y) hxa hya hxy
  simp only [Pi.neg_apply] at h
  have e1 : (-φ x - -φ a) / (x - a) = -((φ x - φ a) / (x - a)) := by ring
  have e2 : (-φ y - -φ a) / (y - a) = -((φ y - φ a) / (y - a)) := by ring
  rw [e1, e2] at h
  linarith

theorem slope_swap (φ : ℝ → ℝ) (u v : ℝ) : (φ u - φ v) / (u - v) = (φ v - φ u) / (v - u) := by
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

noncomputable def chordSlope (φ : ℝ → ℝ) (lo hi : ℝ) : ℝ := (φ hi - φ lo) / (hi - lo)

theorem chordSlope_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) {lo hi : ℝ} (hlh : lo < hi) : 0 ≤ chordSlope φ lo hi :=
  div_nonneg (sub_nonneg.2 (hφ.1 hlh.le)) (sub_pos.2 hlh).le

theorem chord_le_loss {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {lo hi p q : ℝ} (hlh : lo < hi) (hpq : p < q)
    (hp : p ≤ lo) (hq : q ≤ hi) : chordSlope φ lo hi * (q - p) ≤ φ q - φ p := by
  have h1 : (φ hi - φ p) / (hi - p) ≤ (φ q - φ p) / (q - p) :=
    secant_anti hφ (a := p) (x := q) (y := hi) hpq.ne' (by linarith : p < hi).ne' hq
  have h2 : (φ lo - φ hi) / (lo - hi) ≤ (φ p - φ hi) / (p - hi) :=
    secant_anti hφ (a := hi) (x := p) (y := lo) (by linarith : p < hi).ne hlh.ne hp
  rw [slope_swap φ lo hi, slope_swap φ p hi] at h2
  have h3 : chordSlope φ lo hi ≤ (φ q - φ p) / (q - p) := h2.trans h1
  exact (le_div_iff₀ (sub_pos.2 hpq)).1 h3

theorem gain_le_chord {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {lo hi p q : ℝ} (hlh : lo < hi) (hpq : p < q)
    (hp : lo ≤ p) (hq : hi ≤ q) : φ q - φ p ≤ chordSlope φ lo hi * (q - p) := by
  have h1 : (φ p - φ q) / (p - q) ≤ (φ lo - φ q) / (lo - q) :=
    secant_anti hφ (a := q) (x := lo) (y := p) (by linarith : lo < q).ne hpq.ne hp
  have h2 : (φ q - φ lo) / (q - lo) ≤ (φ hi - φ lo) / (hi - lo) :=
    secant_anti hφ (a := lo) (x := hi) (y := q) hlh.ne' (by linarith : lo < q).ne' hq
  rw [slope_swap φ p q, slope_swap φ lo q] at h1
  have h3 : (φ q - φ p) / (q - p) ≤ chordSlope φ lo hi := h1.trans h2
  exact (div_le_iff₀ (sub_pos.2 hpq)).1 h3
end Slopes

section Banded

open Classical

def Banded (C : Contract W) (l l' : C.Law) (lo hi : ℝ) : Prop :=
  ∀ s b, (C.welfare l s b < C.welfare l' s b → C.welfare l s b ≤ lo ∧ C.welfare l' s b ≤ hi) ∧
    (C.welfare l' s b < C.welfare l s b → lo ≤ C.welfare l' s b ∧ hi ≤ C.welfare l s b)

theorem banded_step {φ : ℝ → ℝ} (hφ : Chooser φ) {lo hi x x' : ℝ} (hlh : lo < hi)
    (hloss : x < x' → x ≤ lo ∧ x' ≤ hi) (hgain : x' < x → lo ≤ x' ∧ hi ≤ x) :
    φ x - φ x' ≤ chordSlope φ lo hi * (x - x') := by
  rcases lt_trichotomy x x' with h | h | h
  · obtain ⟨h1, h2⟩ := hloss h
    have := chord_le_loss hφ.2 hlh h h1 h2
    nlinarith
  · subst h; simp
  · obtain ⟨h1, h2⟩ := hgain h
    exact gain_le_chord hφ.2 hlh h h1 h2

theorem value_sub_le_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi) (hlh : lo < hi) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (T : ℕ) :
    C.value T φ l - C.value T φ l' ≤ chordSlope φ lo hi * Contract.netGain C l l' T := by
  unfold Contract.value Contract.netGain
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := banded_step hφ hlh (hB s b).1 (hB s b).2
  have hw := (Contract.weight_pos s b).le
  calc C.prob s * C.chance b * φ (C.welfare l s b) - C.prob s * C.chance b * φ (C.welfare l' s b)
      = C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by ring
    _ ≤ C.prob s * C.chance b * (chordSlope φ lo hi * (C.welfare l s b - C.welfare l' s b)) :=
        mul_le_mul_of_nonneg_left h hw
    _ = chordSlope φ lo hi * (C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)) := by ring

theorem prefers_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C l l' T ≤ 0) : C.Prefers l' l := by
  refine hnet.mono fun T hT φ hφ => ?_
  have h1 := value_sub_le_of_banded hB hlh hφ T
  have hk := chordSlope_nonneg hφ hlh
  nlinarith [mul_nonneg hk (neg_nonneg.2 hT)]

theorem superior_of_banded {l l' : C.Law} {lo hi : ℝ} (hB : Banded C l l' lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C l l' T < 0) : C.Superior l' l :=
  ⟨prefers_of_banded hB hlh (hnet.mono fun _ h => h.le), id, chooser_id, hnet.mono fun T hT => by
    have := Contract.value_id_sub (C := C) l l' T
    linarith⟩

theorem not_justified_of_banded {l l' : C.Law} {lo hi : ℝ} (hl' : l' ∈ C.feasible) (hB : Banded C l l' lo hi)
    (hlh : lo < hi) (hnet : ∀ᶠ T in atTop, Contract.netGain C l l' T < 0) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (superior_of_banded hB hlh hnet)

theorem netGain_swap (l l' : C.Law) (T : ℕ) : Contract.netGain C l l' T = - Contract.netGain C l' l T := by
  unfold Contract.netGain
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem netGain_eq_group {l l' : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∀ᶠ T in atTop, Contract.netGain C l l' T =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare l s b - C.welfare l' s b) := by
  refine (Contract.eventually_value_sub G hout id).mono fun T hT => ?_
  rw [← Contract.value_id_sub, hT]
  unfold Contract.delta
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by simp only [id]; ring

theorem mass_pos_of_actor {o : W.Being} (ho : W.actor o) : 0 < Contract.mass C :=
  lt_of_lt_of_le (Contract.pBad_pos (C := C) ho)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le)

theorem pBad_le_mass (o : W.Being) : Contract.pBad C o ≤ Contract.mass C :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
end Banded

theorem regressive_iff_banded {l l' : C.Law} {m : ℝ} : Regressive C l l' m ↔ Banded C l l' m m := by
  constructor
  · intro h s b
    have hs := h s b
    refine ⟨fun hlt => ⟨?_, hs.2 hlt⟩, fun hlt => ⟨hs.1 hlt, ?_⟩⟩
    · linarith [hs.2 hlt]
    · linarith [hs.1 hlt]
  · intro h s b
    exact ⟨fun hlt => ((h s b).2 hlt).1, fun hlt => ((h s b).1 hlt).2⟩

abbrev ProgressiveChange (C : Contract W) (l l' : C.Law) (m : ℝ) : Prop := Regressive C l l' m

theorem expect_le_of_mean_floor {l l' : C.Law} {b : W.Being} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ s, (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C ≤ C.welfare l' s b) :
    C.expect φ l b ≤ C.expect φ l' b := by
  unfold Contract.expect
  refine (jensen_states hφ.2 fun s => C.welfare l s b).trans ?_
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le

theorem expect_le_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b) :
    ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l' b := by
  intro φ hφ b
  by_cases hb : b = o
  · rw [hb]
    exact expect_le_of_mean_floor hφ fun s => (ho s).ge
  · unfold Contract.expect
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hrest s b hb)) (C.prob_pos s).le

theorem prefers_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  prefers_of_expect (expect_le_of_certain ho hrest)

theorem superior_of_certain {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare l s b < C.welfare l' s b) : C.Superior l' l := by
  refine superior_of_expect (expect_le_of_certain ho hrest) ?_
  obtain ⟨s, b, hb, hlt⟩ := hgain
  refine ⟨b, ?_⟩
  unfold Contract.expect
  exact Finset.sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (hrest s' b hb) (C.prob_pos s').le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩

theorem superior_of_certain_risk {l l' : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare l' s o = (∑ s' ∈ C.states, C.prob s' * C.welfare l s' o) / mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare l s b ≤ C.welfare l' s b) {s0 : C.State}
    (h0 : C.welfare l s0 o < C.welfare l' s0 o) : C.Superior l' l := by
  have hconst : ∀ s, C.welfare l' s o = C.welfare l' s0 o := fun s => by rw [ho s, ho s0]
  refine superior_of_expect' (expect_le_of_certain ho hrest) (chooser_min (C.welfare l' s0 o)) (b0 := o) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · rw [hconst s]
    dsimp only
    rw [min_self]
    exact min_le_right _ _
  · dsimp only
    rw [min_self, min_eq_left h0.le]
    exact h0

theorem superior_of_fullInsurance {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C)
    {s0 : C.State} {b0 : W.Being} (h0 : C.welfare l s0 b0 < C.welfare l' s0 b0) : C.Superior l' l := by
  have hconst : ∀ s, C.welfare l' s b0 = C.welfare l' s0 b0 := fun s => by rw [h s b0, h s0 b0]
  refine superior_of_expect' (fun φ hφ b => expect_le_of_mean_floor hφ fun s => (h s b).ge)
    (chooser_min (C.welfare l' s0 b0)) (b0 := b0) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · rw [hconst s]
    dsimp only
    rw [min_self]
    exact min_le_right _ _
  · dsimp only
    rw [min_self, min_eq_left h0.le]
    exact h0

open Classical in

theorem margin_eq_count {V : Finset W.Being} {w0 : ℝ} (hV : ∀ b ∈ V, C.chance b = w0) (l l' : C.Law) :
    margin C V l l' = w0 * (((V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card : ℝ) -
      (V.filter fun b => C.expWelfare l b < C.expWelfare l' b).card) := by
  unfold margin
  rw [Finset.sum_congr rfl fun b hb => hV b (Finset.mem_filter.1 hb).1,
    Finset.sum_congr rfl fun b hb => hV b (Finset.mem_filter.1 hb).1]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

open Classical in

theorem margin_pos_iff_count {V : Finset W.Being} {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0)
    (l l' : C.Law) :
    0 < margin C V l l' ↔ (V.filter fun b => C.expWelfare l b < C.expWelfare l' b).card <
      (V.filter fun b => C.expWelfare l' b < C.expWelfare l b).card := by
  rw [margin_eq_count hV]
  constructor
  · intro h
    have h2 := pos_of_mul_pos_right h hw0.le
    exact_mod_cast sub_pos.1 h2
  · intro h
    exact mul_pos hw0 (sub_pos.2 (by exact_mod_cast h))

theorem card_filter_univ_coe {α : Type*} (V : Finset α) (p : α → Prop) [DecidablePred p] :
    ((Finset.univ : Finset V).filter fun i => p i.1).card = (V.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [Finset.mem_map, Finset.mem_filter, and_comm]

theorem beats_iff_margin_pos {V : Finset W.Being} {w0 : ℝ} (hw0 : 0 < w0) (hV : ∀ b ∈ V, C.chance b = w0)
    (u : V → C.Law → ℤ) (hu : ∀ (i : V) (x y : C.Law), u i x < u i y ↔ C.expWelfare x i.1 < C.expWelfare y i.1)
    (l l' : C.Law) : Beats u l l' ↔ 0 < margin C V l l' := by
  classical
  rw [margin_pos_iff_count hw0 hV, Beats,
    Finset.filter_congr (s := Finset.univ) (q := fun i : V => C.expWelfare l i.1 < C.expWelfare l' i.1)
      (fun i _ => hu i l l'),
    Finset.filter_congr (s := Finset.univ) (q := fun i : V => C.expWelfare l' i.1 < C.expWelfare l i.1)
      (fun i _ => hu i l' l),
    card_filter_univ_coe V (fun b => C.expWelfare l b < C.expWelfare l' b),
    card_filter_univ_coe V (fun b => C.expWelfare l' b < C.expWelfare l b)]

theorem exists_decides (hwf : WellFounded C.smaller) (V : Levels C) (task : C.Task)
    (h : ∃ j, Capable C V.move V.can j task) : ∃ j, Decides C V task j := by
  obtain ⟨j, hj, hmin⟩ := hwf.has_min {j | Capable C V.move V.can j task} h
  exact ⟨j, hj, fun k hk hcap => hmin k hcap hk⟩

theorem wellFounded_smaller_of_finite [Finite C.Level] (htrans : ∀ i j k, C.smaller i j → C.smaller j k → C.smaller i k) :
    WellFounded C.smaller := by
  have : IsTrans C.Level C.smaller := ⟨htrans⟩
  have : Std.Irrefl C.smaller := ⟨C.smaller_irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

section Insolvency

theorem prob_nonneg' : ∀ s ∈ C.states, 0 ≤ C.prob s := fun s _ => (C.prob_pos s).le

theorem state_le_of_equalize_ge {G U : Finset W.Being} (hGU : G ⊆ U) {φ : ℝ → ℝ} (hφ : Chooser φ) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {x y : W.Being → ℝ} {m : ℝ} (heq : ∀ b ∈ G, y b = m)
    (hmean : ∑ b ∈ G, x b ≤ G.card * m) (hout : ∀ b, b ∉ G → x b ≤ y b) :
    ∑ b ∈ U, C.chance b * φ (x b) ≤ ∑ b ∈ U, C.chance b * φ (y b) := by
  classical
  have h1 := Contract.state_le_of_equalize (C := C) hGU hφ hch (x := x)
    (y := fun b => if b ∈ G then y b else x b) (m := m) (fun b hb => by simp only [hb, ite_true]; exact heq b hb)
    hmean (fun b hb => by simp only [hb, ite_false])
  refine h1.trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.chance_pos b).le)
  by_cases hb : b ∈ G
  · simp only [hb, ite_true, le_refl]
  · simp only [hb, ite_false]
    exact hout b hb

theorem prefers_of_equalize_ge {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => by
    rw [value_eq_states, value_eq_states]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (state_le_of_equalize_ge (subset_upto hT) hφ hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le

theorem superior_of_equalize_ge {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hstrict : ∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) : C.Superior l' l := by
  obtain ⟨s₀, b₀, hb₀, hlt⟩ := hstrict
  refine ⟨prefers_of_equalize_ge hch heq hmean hout, fun x => min x (m s₀), chooser_min _, ?_⟩
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hU := subset_upto hT
  rw [value_eq_states, value_eq_states]
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
    (state_le_of_equalize_ge hU (chooser_min _) hch (heq s) (hmean s) (hout s)) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le) ⟨b₀, hU hb₀, ?_⟩
  · show min (C.welfare l s₀ b) (m s₀) ≤ min (C.welfare l' s₀ b) (m s₀)
    by_cases hbG : b ∈ G
    · rw [heq s₀ b hbG, min_self]
      exact min_le_right _ _
    · exact min_le_min_right _ (hout s₀ b hbG)
  · refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
    show min (C.welfare l s₀ b₀) (m s₀) < min (C.welfare l' s₀ b₀) (m s₀)
    rw [heq s₀ b₀ hb₀, min_self, min_eq_left hlt.le]
    exact hlt

structure Cut (C : Contract W) (D : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ) : Prop where
  floor : ∀ s, ∀ b ∈ D, t b ≤ C.welfare lF s b
  only_at_floor : ∀ s, ∀ b ∈ D, C.welfare lN s b < C.welfare lF s b → C.welfare lF s b = t b
  mean : ∀ b ∈ D, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare lF s b
  others : ∀ s b, b ∉ D → C.welfare lF s b = C.welfare lN s b

variable {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ}

theorem Cut.expect_le (h : Cut C D lN lF t) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ lN b ≤ C.expect φ lF b := by
  by_cases hb : b ∈ D
  · rw [expect_eq_lot, expect_eq_lot]
    exact cut_le prob_nonneg' hφ (t := t b) (fun s _ => h.floor s b hb) (fun s _ hs => h.only_at_floor s b hb hs)
      (h.mean b hb)
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [h.others s b hb])

theorem Cut.prefers (h : Cut C D lN lF t) : C.Prefers lF lN :=
  prefers_of_expect fun _ hφ b => h.expect_le hφ b

theorem Cut.superior (h : Cut C D lN lF t) {b₀ : W.Being} (hb₀ : b₀ ∈ D) {s₀ : C.State}
    (hs₀ : C.welfare lN s₀ b₀ < t b₀) : C.Superior lF lN := by
  refine superior_of_expect' (fun _ hφ b => h.expect_le hφ b) (chooser_min (t b₀)) (b0 := b₀) ?_
  rw [expect_eq_lot, expect_eq_lot]
  exact cut_lt_min prob_nonneg' (fun s _ => h.floor s b₀ hb₀) ⟨s₀, C.mem_states s₀, C.prob_pos s₀, hs₀⟩

theorem Cut.superior_util (h : Cut C D lN lF t) {b₀ : W.Being}
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare lN s b₀ < ∑ s ∈ C.states, C.prob s * C.welfare lF s b₀) :
    C.Superior lF lN :=
  superior_of_expect' (fun _ hφ b => h.expect_le hφ b) chooser_id (b0 := b₀) hlt

theorem Cut.not_justified (h : Cut C D lN lF t) {b₀ : W.Being} (hb₀ : b₀ ∈ D) {s₀ : C.State}
    (hs₀ : C.welfare lN s₀ b₀ < t b₀) (hf : lF ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf (h.superior hb₀ hs₀)

structure Waste (C : Contract W) (G : Finset W.Being) (l l' : C.Law) : Prop where
  out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b
  le : ∀ s, total C G l s ≤ total C G l' s
  lt : ∃ s, total C G l s < total C G l' s

theorem Waste.not_justified {G : Finset W.Being} {l l' : C.Law} (h : Waste C G l l') (hT : Transfers C G)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_redistribution (Contract.Transfers.redistributable hT hf) h.out h.le h.lt

theorem Waste.util_lt {G : Finset W.Being} {l l' : C.Law} {w0 : ℝ} (h : Waste C G l l')
    (hch : ∀ b ∈ G, C.chance b = w0) : ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := h.lt
  have hG : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with he | hne
    · simp [total, he] at hs₀
    · exact hne
  obtain ⟨b1, hb1⟩ := hG
  have hw0 : 0 < w0 := hch b1 hb1 ▸ C.chance_pos b1
  have key : ∀ T, G ⊆ W.upto T → ∀ s, ∑ b ∈ W.upto T, C.chance b * id (C.welfare l s b) +
      w0 * (total C G l' s - total C G l s) ≤ ∑ b ∈ W.upto T, C.chance b * id (C.welfare l' s b) := by
    intro T hT s
    rw [← Finset.sum_sdiff hT (f := fun b => C.chance b * id (C.welfare l s b)),
      ← Finset.sum_sdiff hT (f := fun b => C.chance b * id (C.welfare l' s b))]
    have h1 : ∑ b ∈ W.upto T \ G, C.chance b * id (C.welfare l s b) ≤
        ∑ b ∈ W.upto T \ G, C.chance b * id (C.welfare l' s b) :=
      Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (h.out s b (Finset.mem_sdiff.1 hb).2) (C.chance_pos b).le
    have h2 : ∀ l'' : C.Law, ∑ b ∈ G, C.chance b * id (C.welfare l'' s b) = w0 * total C G l'' s := fun l'' => by
      rw [total, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [hch b hb]; rfl
    rw [h2 l, h2 l']
    linarith
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  have hU := subset_upto hT
  rw [value_eq_states, value_eq_states]
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  · have h1 := key T hU s
    have h2 := mul_nonneg hw0.le (sub_nonneg.2 (h.le s))
    linarith
  · have h1 := key T hU s₀
    have h2 := mul_pos hw0 (sub_pos.2 hs₀)
    linarith

theorem Waste.not_superior {G : Finset W.Being} {l l' : C.Law} {w0 : ℝ} (h : Waste C G l l')
    (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior l l' :=
  not_superior_of_lt chooser_id (h.util_lt hch)

theorem not_justified_of_sure {G : Finset W.Being} {l l' : C.Law} {τ : ℝ} (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s < mass C * τ) : ¬ C.Justified l := by
  classical
  have hst : C.states.Nonempty := by
    rcases C.states.eq_empty_or_nonempty with he | hne
    · exfalso
      simp [he, mass] at hmean
    · exact hne
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hst
  have hG : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with he | hne
    · exfalso
      obtain ⟨s0, -⟩ := hst
      have hτ : τ = 0 := by rw [← hsure s0]; simp [total, he]
      simp [total, he, hτ] at hmean
    · exact hne
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C with hM
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b < τ := by
    have : (∑ b ∈ G, M b) * mass C < τ * mass C := by rw [hsumM]; linarith
    exact lt_of_mul_lt_mul_right this hP.le
  set δ : ℝ := (τ - ∑ b ∈ G, M b) / G.card with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hn
  have hcardδ : (G.card : ℝ) * δ = τ - ∑ b ∈ G, M b := by rw [hδ]; field_simp
  obtain ⟨l'', hl'', hw⟩ := hR (fun s b => M b + δ - C.welfare l' s b) (by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have := hsure s
    simp only [total] at this
    rw [this]
    ring)
  have hG'' : ∀ s, ∀ b ∈ G, C.welfare l'' s b = M b + δ := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_true]
    ring
  have hO'' : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_false, add_zero]
    exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · refine expect_le_of_floor (x := M b + δ) (fun s => (hG'' s b hb).ge) ?_ hφ
      rw [← hMm b]
      nlinarith
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO'' s b hb)) (C.prob_pos s).le
  obtain ⟨b0, hb0⟩ := hG
  have hstrict : C.expect id l b0 < C.expect id l'' b0 := by
    have e1 : C.expect id l'' b0 = mass C * (M b0 + δ) := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare l'' s b0) = mass C * (M b0 + δ)
      rw [mass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by simp only [id, hG'' s b0 hb0]
    have e2 : C.expect id l b0 = M b0 * mass C := by
      rw [hMm b0]
      rfl
    rw [e1, e2]
    nlinarith
  exact not_justified_of_superior hl'' (superior_of_expect' hle chooser_id hstrict)

structure Choice (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p g : ℝ) : Prop where
  pay_a : C.payoffIf l s b a = p + g
  pay_a' : C.payoffIf l s b a' = p

variable {l : C.Law} {s : C.State} {b : W.Being} {a a' : C.Action} {p g : ℝ}

theorem Choice.takes (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : 0 < g) :
    C.act l s b ≠ a' :=
  act_ne_of_lt hb hs (a' := a) (by rw [h.pay_a, h.pay_a']; linarith)

theorem Choice.declines (h : Choice C l s b a a' p g) (hb : W.actor b) (hs : C.selfish s b) (hg : g < 0) :
    C.act l s b ≠ a :=
  act_ne_of_lt hb hs (a' := a') (by rw [h.pay_a, h.pay_a']; linarith)
end Insolvency

section Pools

theorem gsum_eq (G : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) :
    gsum C G φ l = ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ (C.welfare l s b) := by
  unfold Contract.gsum Contract.expect
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem gsum_le_of_sure {G : Finset W.Being} {l l' : C.Law} {v : ℝ}
    (hsure : ∀ s, ∀ b ∈ G, C.welfare l' s b = v)
    (hmean : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare l s b - v) ≤ 0)
    {φ : ℝ → ℝ} (hφ : Chooser φ) : gsum C G φ l ≤ gsum C G φ l' := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ v
  rw [gsum_eq, gsum_eq]
  have h1 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ (C.welfare l s b) ≤
      ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * φ v +
        k * (C.chance b * C.prob s * (C.welfare l s b - v))) :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun s _ => by
      have hw : 0 ≤ C.chance b * C.prob s := (mul_pos (C.chance_pos b) (C.prob_pos s)).le
      exact (mul_le_mul_of_nonneg_left (hk (C.welfare l s b)) hw).trans_eq (by ring)
  have h2 : ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * φ v +
        k * (C.chance b * C.prob s * (C.welfare l s b - v))) =
      ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ v +
        k * ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare l s b - v) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ v =
      ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * φ (C.welfare l' s b) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by rw [hsure s b hb]
  have h4 := mul_le_mul_of_nonneg_left hmean hk0
  rw [mul_zero] at h4
  linarith

structure Pool (C : Contract W) (G : Finset W.Being) (lR lP : C.Law) (v : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare lP s b = v
  mean : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) ≤ 0
  others : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lP s b

variable {G : Finset W.Being} {lR lP : C.Law} {v : ℝ}

theorem Pool.gsum_le (h : Pool C G lR lP v) {φ : ℝ → ℝ} (hφ : Chooser φ) : gsum C G φ lR ≤ gsum C G φ lP :=
  gsum_le_of_sure h.sure h.mean hφ

theorem Pool.prefers (h : Pool C G lR lP v) : C.Prefers lP lR :=
  prefers_of_gsum G h.others fun _ hφ => h.gsum_le hφ

theorem Pool.superior (h : Pool C G lR lP v) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare lR s₀ b₀ < v) : C.Superior lP lR := by
  refine superior_of_gsum G h.others (fun _ hφ => h.gsum_le hφ) (chooser_min v) ?_
  rw [gsum_eq, gsum_eq]
  refine Finset.sum_lt_sum (fun b hb => Finset.sum_le_sum fun s _ => ?_) ⟨b₀, hb₀, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b) (C.prob_pos s)).le
    show min (C.welfare lR s b) v ≤ min (C.welfare lP s b) v
    rw [h.sure s b hb, min_self]
    exact min_le_right _ _
  · refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s)).le
      show min (C.welfare lR s b₀) v ≤ min (C.welfare lP s b₀) v
      rw [h.sure s b₀ hb₀, min_self]
      exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s₀))
      show min (C.welfare lR s₀ b₀) v < min (C.welfare lP s₀ b₀) v
      rw [h.sure s₀ b₀ hb₀, min_self, min_eq_left hlow.le]
      exact hlow

theorem Pool.superior_util (h : Pool C G lR lP v)
    (hlt : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) < 0) : C.Superior lP lR := by
  refine superior_of_gsum G h.others (fun _ hφ => h.gsum_le hφ) chooser_id ?_
  rw [gsum_eq, gsum_eq]
  have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * id (C.welfare lP s b) =
      ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * id (C.welfare lR s b) -
        C.chance b * C.prob s * (C.welfare lR s b - v)) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by
      rw [h.sure s b hb]
      simp only [id]
      ring
  rw [e]
  simp only [Finset.sum_sub_distrib]
  linarith

theorem Pool.gsum_id_eq (h : Pool C G lR lP v)
    (h0 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) = 0) :
    gsum C G id lR = gsum C G id lP := by
  rw [gsum_eq, gsum_eq]
  have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * id (C.welfare lR s b) =
      ∑ b ∈ G, ∑ s ∈ C.states, (C.chance b * C.prob s * id (C.welfare lP s b) +
        C.chance b * C.prob s * (C.welfare lR s b - v)) :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun s _ => by
      rw [h.sure s b hb]
      simp only [id]
      ring
  rw [e]
  simp only [Finset.sum_add_distrib]
  linarith

theorem Pool.not_justified (h : Pool C G lR lP v) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare lR s₀ b₀ < v) (hf : lP ∈ C.feasible) : ¬ C.Justified lR :=
  not_justified_of_superior hf (h.superior hb₀ hlow)

theorem Pool.of_rated {a q : ℝ} {π : W.Being → ℝ}
    (hR : ∀ s, ∀ b ∈ G, C.welfare lR s b = a - π b) (hP : ∀ s, ∀ b ∈ G, C.welfare lP s b = a - q)
    (hbud : ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b)
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lP s b) : Pool C G lR lP (a - q) where
  sure := hP
  others := hout
  mean := by
    have hm : 0 ≤ mass C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
    have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - (a - q)) =
        mass C * (∑ b ∈ G, C.chance b * q - ∑ b ∈ G, C.chance b * π b) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Contract.mass, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hR s b hb]
      ring
    rw [e]
    nlinarith

structure Fair (C : Contract W) (G : Finset W.Being) (lU lF : C.Law) (v : W.Being → ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare lF s b = v b
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lU s b ≤ mass C * v b
  others : ∀ s b, b ∉ G → C.welfare lF s b = C.welfare lU s b

variable {lU lF : C.Law} {w : W.Being → ℝ}

theorem Fair.expect_le (h : Fair C G lU lF w) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    expect C φ lU b ≤ expect C φ lF b := by
  by_cases hb : b ∈ G
  · exact expect_le_of_floor (x := w b) (fun s => (h.sure s b hb).ge) (h.mean b hb) hφ
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [h.others s b hb])

theorem Fair.prefers (h : Fair C G lU lF w) : C.Prefers lF lU :=
  prefers_of_expect fun _ hφ b => h.expect_le hφ b

theorem Fair.superior (h : Fair C G lU lF w) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State}
    (hlow : C.welfare lU s₀ b₀ < w b₀) : C.Superior lF lU := by
  refine superior_of_expect' (fun _ hφ b => h.expect_le hφ b) (chooser_min (w b₀)) (b0 := b₀) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
  · show min (C.welfare lU s b₀) (w b₀) ≤ min (C.welfare lF s b₀) (w b₀)
    rw [h.sure s b₀ hb₀, min_self]
    exact min_le_right _ _
  · show min (C.welfare lU s₀ b₀) (w b₀) < min (C.welfare lF s₀ b₀) (w b₀)
    rw [h.sure s₀ b₀ hb₀, min_self, min_eq_left hlow.le]
    exact hlow

theorem Fair.not_justified (h : Fair C G lU lF w) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State}
    (hlow : C.welfare lU s₀ b₀ < w b₀) (hf : lF ∈ C.feasible) : ¬ C.Justified lU :=
  not_justified_of_superior hf (h.superior hb₀ hlow)

theorem Fair.toCut {G : Finset W.Being} {lU lF : C.Law} {v : W.Being → ℝ} (h : Fair C G lU lF v) :
    Cut C G lU lF v where
  floor s b hb := (h.sure s b hb).ge
  only_at_floor s b hb _ := h.sure s b hb
  mean b hb := by
    calc ∑ s ∈ C.states, C.prob s * C.welfare lU s b ≤ mass C * v b := h.mean b hb
      _ = ∑ s ∈ C.states, C.prob s * C.welfare lF s b := by
        rw [mass, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [h.sure s b hb]
  others := h.others

end Pools

section Selects

open Selection

structure Selects {ι : Type*} (C : Contract W) (G : Finset W.Being) (I : Finset ι) (w v : ι → ℝ)
    (κ : C.State → ℝ) (l : C.Law) (d : ι → Bool) : Prop where
  total_eq : ∀ s, total C G l s = κ s + gain I w v d

theorem Selects.waste {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {l l' : C.Law} {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d)
    (h' : Selects C G I w v κ l' (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hm : Mismatch v d i₀) : Waste C G l l' := by
  have hlt := gain_lt_best I hw v d hi hw₀ hm
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨hout, fun s => by rw [h.total_eq, h'.total_eq]; linarith, ⟨s₀, by rw [h.total_eq, h'.total_eq]; linarith⟩⟩

theorem Selects.not_justified {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {l l' : C.Law} {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d)
    (h' : Selects C G I w v κ l' (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hm : Mismatch v d i₀) (hT : Transfers C G) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  (h.waste h' hw hout hi hw₀ hm).not_justified hT hf

theorem Selects.util_lt {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {l l' : C.Law} {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d)
    (h' : Selects C G I w v κ l' (best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hm : Mismatch v d i₀) {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' :=
  (h.waste h' hw hout hi hw₀ hm).util_lt hch
end Selects

section SureAbuse

theorem prefers_of_sure {G : Finset W.Being} {l l' : C.Law} {x : W.Being → ℝ}
    (hsure : ∀ b ∈ G, ∀ s, x b ≤ C.welfare l' s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  prefers_of_expect fun φ hφ b => by
    by_cases hb : b ∈ G
    · exact expect_le_of_floor (hsure b hb) (hmean b hb) hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.prob_pos s).le

theorem superior_of_sure {G : Finset W.Being} {l l' : C.Law} {x : W.Being → ℝ}
    (hsure : ∀ b ∈ G, ∀ s, x b ≤ C.welfare l' s b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * x b)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlt : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < mass C * x b₀) : C.Superior l' l := by
  refine superior_of_expect (fun φ hφ b => ?_) ⟨b₀, ?_⟩
  · by_cases hb : b ∈ G
    · exact expect_le_of_floor (hsure b hb) (hmean b hb) hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hout s b hb)) (C.prob_pos s).le
  · have h2 : mass C * x b₀ ≤ ∑ s ∈ C.states, C.prob s * C.welfare l' s b₀ := by
      unfold mass
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsure b₀ hb₀ s) (C.prob_pos s).le
    show ∑ s ∈ C.states, C.prob s * id (C.welfare l s b₀) < ∑ s ∈ C.states, C.prob s * id (C.welfare l' s b₀)
    simp only [id]
    linarith

structure Abuse (C : Contract W) (x y : W.Being) (cx cy : ℝ) (lN lP : C.Law) : Prop where
  abuser : ∀ s, C.bad s x → C.welfare lN s x = C.welfare lP s x - cx
  victim : ∀ s, C.bad s x → C.welfare lN s y = C.welfare lP s y - cy
  others : ∀ s b, C.bad s x → b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lP s b
  good : ∀ s b, ¬ C.bad s x → C.welfare lN s b ≤ C.welfare lP s b

theorem Abuse.paretoBetter {x y : W.Being} {cx cy : ℝ} {lN lP : C.Law} (h : Abuse C x y cx cy lN lP)
    (hx : W.actor x) (hcx : 0 ≤ cx) (hcy : 0 < cy) : C.ParetoBetter lP lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hs : C.bad s x
    · by_cases hbx : b = x
      · subst hbx; rw [h.abuser s hs]; linarith
      by_cases hby : b = y
      · subst hby; rw [h.victim s hs]; linarith
      exact h.others s b hs hbx hby
    · exact h.good s b hs
  · obtain ⟨s, hs⟩ := exists_bad (C := C) hx
    exact ⟨s, y, by rw [h.victim s hs]; linarith⟩

theorem Abuse.not_justified {x y : W.Being} {cx cy : ℝ} {lN lP : C.Law} (h : Abuse C x y cx cy lN lP)
    (hx : W.actor x) (hcx : 0 ≤ cx) (hcy : 0 < cy) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_better hf (h.paretoBetter hx hcx hcy).1 (h.paretoBetter hx hcx hcy).2

structure WrongedOnly (C : Contract W) (y : W.Being) (L : ℝ) (err : C.State → Prop) [DecidablePred err]
    (l l' : C.Law) : Prop where
  wronged : ∀ s, C.welfare l s y = C.welfare l' s y - (if err s then L else 0)
  rest : ∀ s b, b ≠ y → C.welfare l s b ≤ C.welfare l' s b

theorem WrongedOnly.paretoBetter {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err] {l l' : C.Law}
    (h : WrongedOnly C y L err l l') (hL : 0 < L) (he : ∃ s, err s) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = y
    · subst hb; rw [h.wronged s]; split_ifs <;> linarith
    · exact h.rest s b hb
  · obtain ⟨s, hs⟩ := he
    refine ⟨s, y, ?_⟩
    rw [h.wronged s]
    simp only [hs, ↓reduceIte]
    linarith

theorem WrongedOnly.not_justified {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err] {l l' : C.Law}
    (h : WrongedOnly C y L err l l') (hL : 0 < L) (he : ∃ s, err s) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_better hf (h.paretoBetter hL he).1 (h.paretoBetter hL he).2

theorem welfare_eq_of_windfall (F : Windfalls C) {l l' : C.Law} {s : C.State} {b : W.Being} {g : ℝ}
    (hgets : F.gets l s b = F.gets l' s b + g) (hwind : F.windfall l s b = F.windfall l' s b + g) :
    C.welfare l s b = C.welfare l' s b := by
  rw [F.welfare_eq, F.welfare_eq, hgets, hwind]; ring
end SureAbuse

structure Ledger (C : Contract W) where
  out : C.State → (W.Being → C.Action) → W.Being → ℝ
  burden : C.Law → C.State → W.Being → ℝ
  receipt : C.Law → C.State → W.Being → ℝ
  welfare_eq : ∀ l s b, C.welfare l s b = out s (C.act l s) b - burden l s b + receipt l s b

namespace Ledger

def trivial (C : Contract W) : Ledger C where
  out _ _ _ := 0
  burden l s b := - C.welfare l s b
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by ring
variable (L : Ledger C)

theorem welfare_sub {l l' : C.Law} (h : C.act l = C.act l') (s : C.State) (b : W.Being) :
    C.welfare l s b - C.welfare l' s b =
      (L.burden l' s b - L.burden l s b) + (L.receipt l s b - L.receipt l' s b) := by
  rw [L.welfare_eq, L.welfare_eq, h]
  ring

theorem superior_of_same_conduct {l l' : C.Law} (hact : C.act l = C.act l')
    (hb : ∀ s b, L.burden l s b ≤ L.burden l' s b) (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden l' s b ∨ L.receipt l' s b < L.receipt l s b) :
    C.Superior l l' := by
  apply superior_of_paretoBetter
  refine ⟨fun s b => ?_, ?_⟩
  · have := L.welfare_sub hact s b
    linarith [hb s b, hr s b]
  · obtain ⟨s, b, h⟩ := hlt
    refine ⟨s, b, ?_⟩
    have := L.welfare_sub hact s b
    rcases h with h | h <;> linarith [hb s b, hr s b]

theorem not_justified_of_same_conduct {l l' : C.Law} (hl : l ∈ C.feasible) (hact : C.act l = C.act l')
    (hb : ∀ s b, L.burden l s b ≤ L.burden l' s b) (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden l' s b ∨ L.receipt l' s b < L.receipt l s b) :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hl (L.superior_of_same_conduct hact hb hr hlt)

theorem transfer_superior {l l' : C.Law} (hact : C.act l = C.act l') (hb : ∀ s b, L.burden l s b = L.burden l' s b)
    (hr : ∀ s b, L.receipt l' s b ≤ L.receipt l s b) (hlt : ∃ s b, L.receipt l' s b < L.receipt l s b) :
    C.Superior l l' :=
  L.superior_of_same_conduct hact (fun s b => (hb s b).le) hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inr h⟩)

end Ledger

structure Excess (L : Ledger C) (l l' : C.Law) (extra : C.State → W.Being → ℝ) : Prop where
  same_conduct : C.act l = C.act l'
  same_receipt : ∀ s b, L.receipt l s b = L.receipt l' s b
  burden_eq : ∀ s b, L.burden l' s b = L.burden l s b + extra s b
  extra_nonneg : ∀ s b, 0 ≤ extra s b

namespace Excess

variable {L : Ledger C} {l l' : C.Law} {extra : C.State → W.Being → ℝ}

theorem superior (h : Excess L l l' extra) (hpos : ∃ s b, 0 < extra s b) : C.Superior l l' := by
  refine L.superior_of_same_conduct h.same_conduct (fun s b => ?_) (fun s b => (h.same_receipt s b).ge) ?_
  · rw [h.burden_eq]
    linarith [h.extra_nonneg s b]
  · obtain ⟨s, b, hb⟩ := hpos
    exact ⟨s, b, Or.inl (by rw [h.burden_eq]; linarith)⟩

theorem not_justified (h : Excess L l l' extra) (hl : l ∈ C.feasible) (hpos : ∃ s b, 0 < extra s b) :
    ¬ C.Justified l' :=
  fun hj => hj.2 l hl (h.superior hpos)

end Excess

section BadHands

structure HarmInBadHands (C : Contract W) (l l' : C.Law) (k t : W.Being) : Prop where
  actor : W.actor k
  victim_le : ∀ s, C.welfare l s t ≤ C.welfare l' s t
  victim_lt : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t
  others_le : ∀ s b, b ≠ t → C.welfare l s b ≤ C.welfare l' s b

theorem HarmInBadHands.superior {l l' : C.Law} {k t : W.Being} (h : HarmInBadHands C l l' k t) :
    C.Superior l' l :=
  Contract.superior_of_bad_harm h.actor h.victim_le h.victim_lt fun φ hφ c hc => by
    unfold Contract.expect
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others_le s c hc)) (C.prob_pos s).le

theorem HarmInBadHands.not_justified {l l' : C.Law} {k t : W.Being} (h : HarmInBadHands C l l' k t)
    (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior
end BadHands

section Standing

theorem chance_human {h : W.Being} (hs : W.Single h) :
    C.chance h = C.standing (W.lineage h) := by
  have e := Contract.copies_mul_chance (C := C) h
  rw [Contract.copies_of_single hs, Nat.cast_one, one_mul] at e
  exact e

theorem lineage_weight {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) :
    (copies b : ℝ) * C.chance b = C.chance h := by
  rw [Contract.copies_mul_chance, chance_human hs]
  exact C.persons_equal b h hb (by rw [hh]; decide)

theorem copy_chance {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) :
    C.chance b = C.chance h / copies b := by
  have hk : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hk.ne', mul_comm]
  exact lineage_weight hb hh hs

theorem total_eq_card [DecidableEq W.Lineage] {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal)
    (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V) {h : W.Being} (hh : W.kind h = .human)
    (hs : W.Single h) :
    ∑ b ∈ V, C.chance b = (V.image W.lineage).card * C.chance h := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := V) (t := V.image W.lineage) (g := W.lineage)
    (fun b hb => Finset.mem_image_of_mem _ hb), Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hL
  have e : V.filter (fun b => W.lineage b = W.lineage b₀) = (W.finite_lineage (W.lineage b₀)).toFinset := by
    ext b
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hcl b₀ hb₀ b h, h⟩⟩
  rw [e, C.standing_split, Nat.cast_one, one_mul, chance_human hs]
  exact C.persons_equal b₀ h (hV b₀ hb₀) (by rw [hh]; decide)
end Standing

section Pairs

theorem prefers_of_progressive {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hgive : ∀ s, C.welfare l s y ≤ C.welfare l' s x) (hget : ∀ s, C.welfare l s y ≤ C.welfare l' s y)
    (htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l :=
  Contract.prefers_of_pair hxy hch (fun s => Or.inr ⟨Or.inl ⟨hgive s, hget s⟩, htot s⟩) hrest

theorem superior_of_progressive {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hgive : ∀ s, C.welfare l s y ≤ C.welfare l' s x) (hget : ∀ s, C.welfare l s y ≤ C.welfare l' s y)
    (htot : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s, C.welfare l s y < C.welfare l' s y ∧ C.welfare l' s y ≤ C.welfare l' s x) :
    C.Superior l' l := by
  classical
  obtain ⟨s₀, hlt, hle⟩ := hs
  set t := C.welfare l' s₀ y with ht
  have hpair : ∀ s, Contract.PairNoBetter C l l' x y s := fun s => Or.inr ⟨Or.inl ⟨hgive s, hget s⟩, htot s⟩
  refine ⟨Contract.prefers_of_pair hxy hch hpair hrest, fun z => min z t, chooser_min t, ?_⟩
  refine (Contract.eventually_mem_pair x y).mono fun T ⟨hx, hy⟩ => ?_
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact Contract.sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => min (C.welfare l s b) t)
      (fun b => min (C.welfare l' s b) t) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
      ((hpair s).phi (chooser_min t)) (fun b _ hbx hby => (chooser_min t).1 (hrest s b hbx hby))
  · refine Contract.sum_pair_lt hx hy hxy (fun b => C.prob s₀ * C.chance b) (fun b => min (C.welfare l s₀ b) t)
      (fun b => min (C.welfare l' s₀ b) t) (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch])
      (Contract.weight_pos s₀ y) ?_ (fun b _ hbx hby => (chooser_min t).1 (hrest s₀ b hbx hby))
    show min (C.welfare l s₀ x) t + min (C.welfare l s₀ y) t <
      min (C.welfare l' s₀ x) t + min (C.welfare l' s₀ y) t
    rw [min_eq_right hle, min_self, min_eq_left hlt.le]
    linarith [min_le_right (C.welfare l s₀ x) t]

theorem transfer_superior {l l' : C.Law} {x y : W.Being} {t : C.State → ℝ} (hxy : x ≠ y)
    (hch : C.chance x = C.chance y)
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x - t s) (hy : ∀ s, C.welfare l' s y = C.welfare l s y + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare l s y ≤ C.welfare l s x - t s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare l s y + t s ≤ C.welfare l s x - t s) : C.Superior l' l := by
  refine superior_of_progressive hxy hch (fun s => by rw [hx]; exact hmeans s)
    (fun s => by rw [hy]; linarith [ht s]) (fun s => by rw [hx, hy]; linarith) hrest ?_
  obtain ⟨s, h1, h2⟩ := hpos
  exact ⟨s, by rw [hy]; linarith, by rw [hx, hy]; exact h2⟩

theorem not_justified_of_pairTotal [DecidableEq W.Being] {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hl' : l' ∈ C.feasible)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    ¬ C.Justified l := by
  have ht : ∀ (k : C.Law) s, Contract.total C {x, y} k s = C.welfare k s x + C.welfare k s y :=
    fun k s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  refine Contract.not_justified_of_redistribution (hT l' hl') (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hrest s b hb.1 hb.2
  · rw [ht, ht]; exact hge s
  · obtain ⟨s, hs⟩ := hgt
    exact ⟨s, by rw [ht, ht]; exact hs⟩

theorem not_superior_of_pairTotal {l l' : C.Law} {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    ¬ C.Superior l l' :=
  Contract.not_superior_of_lt chooser_id (Contract.value_id_lt_of_total hxy hch hge hgt hrest)

def noDisapproval (C : Contract W) : Disapproval C where
  felt := C.welfare
  disapproval _ _ _ := 0
  disapproval_nonneg _ _ _ := le_rfl
  welfare_eq _ _ _ := by ring

theorem protectsExAnte_of_zero {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) : Contract.ProtectsExAnte C l := by
  intro s b l' _ hlt
  rw [h s b] at hlt
  exact absurd hlt (not_lt.2 (C.suffering_nonneg l' s b))

theorem not_protectsExAnte_of_spared {lA lB : C.Law} {t : W.Being} {s₀ : C.State} (hlB : lB ∈ C.feasible)
    (hspare : C.suffering lB s₀ t < C.suffering lA s₀ t) (hnc : ¬ C.consents lA s₀ t)
    (hexp : C.expWelfare lA t < C.expWelfare lB t)
    (hmore : ∀ b, Contract.expSuffering C lB b < Contract.expSuffering C lA t) : ¬ Contract.ProtectsExAnte C lA := by
  intro hp
  rcases hp s₀ t lB hlB hspare with h | h | ⟨b, -, hb⟩
  · exact hnc h
  · exact absurd h (not_le.2 hexp)
  · exact absurd hb (not_le.2 (hmore b))

theorem not_mem_cascadeSuffering {lA lB : C.Law} (hB : C.Justified lB) (hpB : Contract.VeiledProtects C lB)
    (hpA : ¬ Contract.VeiledProtects C lA) : lA ∉ Contract.cascadeSuffering C :=
  fun hl => hpA (Contract.filterOr_of_exists ⟨lB, hB, hpB⟩ hl)

theorem not_mem_cascade {lA lB : C.Law} (hB : C.Justified lB) (hpB : Contract.VeiledProtects C lB)
    (hpA : ¬ Contract.VeiledProtects C lA) (I : Institutions C) (t : ℝ) : lA ∉ Contract.Cascade C I t :=
  fun hl => hpA (Contract.cascade_suffering ⟨lB, hB, hpB⟩ hl)
end Pairs

section Harmless

structure Harmless (C : Contract W) (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law) : Prop where
  members : ∀ s b, b ∈ P → C.welfare l s b ≤ C.welfare l' s b
  gain : ∃ s b, b ∈ P ∧ C.welfare l s b < C.welfare l' s b
  only : ∀ s c, c ∉ P → D.felt l s c - D.felt l' s c ≤ D.disapproval l' s c - D.disapproval l s c

variable {D : Disapproval C} {P : Finset W.Being} {l l' : C.Law}

theorem Harmless.le (h : Harmless C D P l l') (s : C.State) (b : W.Being) : C.welfare l s b ≤ C.welfare l' s b := by
  by_cases hb : b ∈ P
  · exact h.members s b hb
  · rw [D.welfare_eq, D.welfare_eq]
    linarith [h.only s b hb]

theorem Harmless.paretoBetter (h : Harmless C D P l l') : C.ParetoBetter l' l :=
  ⟨h.le, by obtain ⟨s, b, -, hb⟩ := h.gain; exact ⟨s, b, hb⟩⟩

theorem Harmless.not_justified (h : Harmless C D P l l') (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (Contract.superior_of_paretoBetter h.paretoBetter)

theorem Harmless.not_weighedFreedomStrict {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (h : Harmless C D P l (lift l b x)) :
    ¬ Contract.WeighedFreedomStrict C compt lift l := by
  intro hw
  obtain ⟨T, hT⟩ := (hw b x hx hf).exists
  have hle : C.value T id l ≤ Contract.valueP C T id (Contract.judged C compt l (lift l b x) b) := by
    unfold Contract.value Contract.valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s c).le
    dsimp only [id]
    refine (h.le s c).trans ?_
    unfold Contract.judged
    split_ifs
    exacts [le_max_left _ _, le_rfl]
  linarith

end Harmless

section Mandates

theorem stands_of_harm {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, (c ≠ b ∨ ¬ compt s b) ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) := by
  intro hp
  obtain ⟨s₀, c₀, hc₀, hlt⟩ := hlow
  have hj : C.judged compt l l' b s₀ c₀ = C.welfare l' s₀ c₀ := by
    unfold Contract.judged
    split_ifs with h'
    · rcases hc₀ with h | h
      · exact absurd h'.1 h
      · exact absurd h'.2 h
    · rfl
  have hev := hp.apply (fun z => min z t) (chooser_min t)
  obtain ⟨T, hT⟩ := (hev.and (Filter.eventually_ge_atTop (W.gen c₀))).exists
  have key : C.valueP T (fun z => min z t) (C.judged compt l l' b) <
      C.valueP T (fun z => min z t) (C.welfare l) := by
    unfold Contract.valueP
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s c).le) ⟨s₀, C.mem_states s₀, ?_⟩
    · show min (C.judged compt l l' b s c) t ≤ min (C.welfare l s c) t
      rw [min_eq_right (hfl s c)]
      exact min_le_right _ _
    · refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ (Contract.weight_pos s₀ c).le)
        ⟨c₀, W.mem_upto.2 hT.2, mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s₀ c₀)⟩
      · show min (C.judged compt l l' b s₀ c) t ≤ min (C.welfare l s₀ c) t
        rw [min_eq_right (hfl s₀ c)]
        exact min_le_right _ _
      · show min (C.judged compt l l' b s₀ c₀) t < min (C.welfare l s₀ c₀) t
        rw [hj, min_eq_right (hfl s₀ c₀), min_eq_left hlt.le]
        exact hlt
  exact absurd hT.1 (not_le.2 key)

theorem exAnteFreedomStrict_of_harm {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {t : ℝ} (hfl : ∀ s c, t ≤ C.welfare l s c)
    (hlow : ∀ b z, ¬ C.free l b z → lift l b z ∈ C.feasible →
      ∃ s c, (c ≠ b ∨ ¬ compt s b) ∧ C.welfare (lift l b z) s c < t) :
    C.ExAnteFreedomStrict compt lift l :=
  fun b z hz hf => stands_of_harm hfl (hlow b z hz hf)

theorem mandate_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) := by
  obtain ⟨s, c, hc, hlt⟩ := hlow
  exact stands_of_harm hfl ⟨s, c, Or.inl hc, hlt⟩

theorem exAnteFreedomStrict_of_floor {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {t : ℝ} (hfl : ∀ s c, t ≤ C.welfare l s c)
    (hlow : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ∃ s c, c ≠ b ∧ C.welfare (lift l b x) s c < t) :
    C.ExAnteFreedomStrict compt lift l :=
  fun b x hx hf => mandate_stands hfl (hlow b x hx hf)

open Classical in

theorem selfMandate_fails {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    (hcompt : ∀ s, compt s b) (hothers : ∀ s c, c ≠ b → C.welfare l' s c = C.welfare l s c) :
    C.PrefersP (C.judged compt l l' b) (C.welfare l) := by
  refine Filter.Eventually.of_forall fun T φ hφ => ?_
  unfold Contract.valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hφ.1 ?_) (Contract.weight_pos s c).le
  by_cases hc : c = b
  · rw [hc]
    show C.welfare l s b ≤ if b = b ∧ compt s b then max (C.welfare l' s b) (C.welfare l s b) else C.welfare l' s b
    rw [ite_eq_left ⟨rfl, hcompt s⟩]
    exact le_max_right _ _
  · rw [Contract.judged_other hc, hothers s c hc]

theorem selfMandate_breaks_rule {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hcompt : ∀ s, compt s b) (hothers : ∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) :
    ¬ C.ExAnteFreedomStrict compt lift l :=
  fun h => h b x hx hf (selfMandate_fails hcompt hothers)
end Mandates

end Contract

open Classical in

theorem BadMinority.of_unique {W : World} {C : Contract W} [Fintype W.Being]
    (hE : C.EqualBadChance) (h3 : 3 ≤ Fintype.card W.Being) (hact : ∀ b, W.actor b)
    (huniq : ∀ s, ∃! b, C.bad s b) : BadMinority C := by
  have hsum : ∑ b, C.pBad b = ∑ s ∈ C.states, C.prob s := by
    simp only [Contract.pBad, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨b₀, hb₀, hu⟩ := huniq s
    rw [Finset.sum_eq_single_of_mem b₀ (Finset.mem_univ _) fun b _ hb => ite_eq_right fun h => hb (hu b h)]
    exact ite_eq_left hb₀
  refine ⟨fun b _ => ?_⟩
  have heq : ∀ b', C.pBad b' = C.pBad b := fun b' => hE b' b (hact b') (hact b)
  rw [Finset.sum_congr rfl fun b' _ => heq b', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  obtain ⟨s, hs⟩ := (C.bad_possible b (hact b)).1
  have hpos : 0 < ∑ s ∈ C.states, C.prob s :=
    lt_of_lt_of_le (C.prob_pos s) (Finset.single_le_sum (fun s _ => (C.prob_pos s).le) (C.mem_states s))
  have hc : (3 : ℝ) ≤ Fintype.card W.Being := by exact_mod_cast h3
  have hp0 := Contract.pBad_nonneg (C := C) b
  nlinarith

def Control.SameOwner {W : World} {C : Contract W} (K : Control C) (b b' : W.Being) : Prop :=
  K.owner (.inl b) = K.owner (.inl b')

theorem Control.SameOwner.same {W : World} {C : Contract W} {K : Control C} {b b' : W.Being}
    (h : K.SameOwner b b') : K.Same b b' :=
  Or.inr h

theorem Control.sameOwner_refl {W : World} {C : Contract W} (K : Control C) (b : W.Being) : K.SameOwner b b := rfl

theorem Control.SameOwner.symm {W : World} {C : Contract W} {K : Control C} {b b' : W.Being}
    (h : K.SameOwner b b') : K.SameOwner b' b :=
  Eq.symm h

theorem Control.SameOwner.trans {W : World} {C : Contract W} {K : Control C} {b b' b'' : W.Being}
    (h : K.SameOwner b b') (h' : K.SameOwner b' b'') : K.SameOwner b b'' :=
  Eq.trans h h'

structure LifeEvent {W W' : World} (C : Contract W) (C' : Contract W') where
  h : W.Being
  h' : W'.Being
  human : W.kind h = .human
  human' : W'.kind h' = .human
  single : W.Single h
  single' : W'.Single h'
  unit : C.chance h = C'.chance h'

namespace LifeEvent

variable {W W' : World} {C : Contract W} {C' : Contract W'}

theorem keeps_standing (E : LifeEvent C C') {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal)
    (hb' : W'.kind b' ≠ .animal) : (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b := by
  rw [Contract.lineage_weight hb E.human E.single, Contract.lineage_weight hb' E.human' E.single', E.unit]

theorem dilutes (E : LifeEvent C C') {b : W.Being} {b' : W'.Being} (hb : W.kind b ≠ .animal)
    (hb' : W'.kind b' ≠ .animal) (hk : copies b < copies b') : C'.chance b' < C.chance b := by
  rw [Contract.copy_chance hb E.human E.single, Contract.copy_chance hb' E.human' E.single', ← E.unit]
  have h0 : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  have h1 : (0 : ℝ) < copies b' := by exact_mod_cast copies_pos b'
  have hk' : (copies b : ℝ) < copies b' := by exact_mod_cast hk
  rw [div_lt_div_iff₀ h1 h0]
  exact mul_lt_mul_of_pos_left hk' (C.chance_pos E.h)

end LifeEvent

structure Territory {W : World} {C : Contract W} (V : Levels C) where
  territory : C.Level → Set Place
  scope_in : ∀ j b, b ∈ C.scope j → W.place b ∈ territory j
  seat_in : ∀ j, V.seat j ∈ territory j

theorem Territory.affected_in {W : World} {C : Contract W} {V : Levels C} (T : Territory V) {j : C.Level}
    {t : C.Task} (h : C.able j t) {b : W.Being} (hb : b ∈ C.affected t) : W.place b ∈ T.territory j :=
  T.scope_in j b (C.able_scope j t h hb)

structure Fund {W : World} (C : Contract W) where
  victims : Finset W.Being
  payers : Finset W.Being

  base : C.Law → C.State → W.Being → ℝ

  fromFines : C.Law → C.State → ℝ

  levy : C.Law → C.State → W.Being → ℝ

  payout : C.Law → C.State → W.Being → ℝ
  fromFines_nonneg : ∀ l s, 0 ≤ fromFines l s
  levy_nonneg : ∀ l s b, 0 ≤ levy l s b
  payout_nonneg : ∀ l s b, 0 ≤ payout l s b
  levy_out : ∀ l s b, b ∉ payers → levy l s b = 0
  payout_out : ∀ l s b, b ∉ victims → payout l s b = 0

  balance : ∀ l s, ∑ b ∈ victims, payout l s b = fromFines l s + ∑ b ∈ payers, levy l s b

  welfare_eq : ∀ l s b, C.welfare l s b = base l s b + payout l s b - levy l s b

namespace Fund

variable {W : World} {C : Contract W}

def none (C : Contract W) : Fund C where
  victims := ∅
  payers := ∅
  base := C.welfare
  fromFines _ _ := 0
  levy _ _ _ := 0
  payout _ _ _ := 0
  fromFines_nonneg _ _ := le_rfl
  levy_nonneg _ _ _ := le_rfl
  payout_nonneg _ _ _ := le_rfl
  levy_out _ _ _ _ := rfl
  payout_out _ _ _ _ := rfl
  balance _ _ := by simp
  welfare_eq _ _ _ := by ring

theorem levy_total (F : Fund C) (l : C.Law) (s : C.State) :
    ∑ b ∈ F.payers, F.levy l s b = ∑ b ∈ F.victims, F.payout l s b - F.fromFines l s := by
  rw [F.balance]; ring

theorem victim_whole (F : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {w h x : ℝ}
    (hbase : F.base l s v = w - h + x) (hpay : F.payout l s v = h - x) (hlevy : F.levy l s v = 0) :
    C.welfare l s v = w := by
  rw [F.welfare_eq, hbase, hpay, hlevy]; ring

theorem levy_eq_of_split (K : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {h F x : ℝ} (hvic : K.victims = {v})
    (hpay : K.payout l s v = h - x) (hfines : K.fromFines l s = F - x) :
    ∑ b ∈ K.payers, K.levy l s b = h - F := by
  rw [K.levy_total, hvic, Finset.sum_singleton, hpay, hfines]; ring

theorem welfare_eq_of_split (K : Fund C) {l l' : C.Law} {v : W.Being}
    (hbase : ∀ s b, b ≠ v → K.base l s b = K.base l' s b)
    (hpay : ∀ s b, b ≠ v → K.payout l s b = K.payout l' s b)
    (hlevy : ∀ s b, K.levy l s b = K.levy l' s b)
    (hv : ∀ s, C.welfare l s v = C.welfare l' s v) : ∀ s b, C.welfare l s b = C.welfare l' s b := by
  intro s b
  by_cases hb : b = v
  · rw [hb]; exact hv s
  · rw [K.welfare_eq, K.welfare_eq, hbase s b hb, hpay s b hb, hlevy s b]

end Fund

structure Bodies {W : World} (C : Contract W) where
  members : C.Office → Finset W.Being
  members_actor : ∀ o, ∀ b ∈ members o, W.actor b
  quota : C.Office → ℕ
  quota_pos : ∀ o, 0 < quota o
  quota_le : ∀ o, quota o ≤ (members o).card

namespace Bodies

variable {W : World} {C : Contract W}

open Classical in

def Errs (B : Bodies C) (o : C.Office) (s : C.State) : Prop :=
  B.quota o ≤ ((B.members o).filter (C.bad s ·)).card

open Classical in

noncomputable def errChance (B : Bodies C) (o : C.Office) : ℝ :=
  ∑ s ∈ C.states.filter (B.Errs o), C.prob s

def ofHolders (H : Holders C) : Bodies C where
  members o := {H.holder o}
  members_actor o b hb := by rw [Finset.mem_singleton.1 hb]; exact H.holder_actor o
  quota _ := 1
  quota_pos _ := one_pos
  quota_le _ := by simp

open Classical in

theorem ofHolders_errs_iff (H : Holders C) (o : C.Office) (s : C.State) :
    (ofHolders H).Errs o s ↔ C.bad s (H.holder o) := by
  unfold Errs ofHolders
  simp only
  rw [Finset.filter_singleton]
  split_ifs with h <;> simp [h]

theorem errChance_ofHolders (H : Holders C) (o : C.Office) : (ofHolders H).errChance o = C.pBad (H.holder o) := by
  classical
  unfold errChance Contract.pBad
  exact Finset.sum_congr (Finset.filter_congr fun s _ => ofHolders_errs_iff H o s) fun _ _ => rfl

open Classical in

noncomputable def recuse (B : Bodies C) (o : C.Office) (b : W.Being) (hq : B.quota o ≤ ((B.members o).erase b).card) : Bodies C where
  members o' := if o' = o then (B.members o).erase b else B.members o'
  members_actor o' b' hb' := by
    split_ifs at hb' with h
    · exact B.members_actor o' b' (h ▸ Finset.mem_of_mem_erase hb')
    · exact B.members_actor o' b' hb'
  quota := B.quota
  quota_pos := B.quota_pos
  quota_le o' := by
    split_ifs with h
    · exact h ▸ hq
    · exact B.quota_le o'

open Classical in

theorem errs_of_recuse (B : Bodies C) {o : C.Office} {b : W.Being} (hq : B.quota o ≤ ((B.members o).erase b).card)
    {o' : C.Office} {s : C.State} (h : (B.recuse o b hq).Errs o' s) : B.Errs o' s := by
  unfold Errs at *
  refine h.trans (Finset.card_le_card fun x hx => ?_)
  simp only [recuse, Finset.mem_filter] at hx ⊢
  split_ifs at hx with ho
  · exact ⟨ho ▸ Finset.mem_of_mem_erase hx.1, hx.2⟩
  · exact hx

open Classical in

theorem errChance_recuse_le (B : Bodies C) {o : C.Office} {b : W.Being}
    (hq : B.quota o ≤ ((B.members o).erase b).card) (o' : C.Office) :
    (B.recuse o b hq).errChance o' ≤ B.errChance o' := by
  classical
  unfold errChance
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, B.errs_of_recuse hq (Finset.mem_filter.1 hs).2⟩)
    fun s _ _ => (C.prob_pos s).le

def Separate (B : Bodies C) (K : Control C) (o o' : C.Office) : Prop :=
  ∀ b ∈ B.members o, ∀ b' ∈ B.members o', ¬ K.Same b b'

def CheckedBodies (B : Bodies C) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, ∃ o', B.Separate K o' o ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', B.Separate K o o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a)

theorem checkedBodies_ofHolders_iff (H : Holders C) (K : Control C) (l : C.Law) :
    CheckedBodies (ofHolders H) K l ↔
      (∀ o, ∃ o', ¬ K.Same (H.holder o') (H.holder o) ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', ¬ K.Same (H.holder o) (H.holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) := by
  have hsep : ∀ o o', (ofHolders H).Separate K o o' ↔ ¬ K.Same (H.holder o) (H.holder o') := fun o o' => by
    simp [Separate, ofHolders]
  simp only [CheckedBodies, hsep]

end Bodies

end Lex

namespace Lex

section Option

open Contract (lot lot_mono)

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

theorem qov_nonneg (hπ : ∀ s ∈ S, 0 ≤ π s) (h1 : ∑ s ∈ S, π s = 1) (a : ℝ) (v : σ → ℝ) :
    max a (∑ s ∈ S, π s * v s) ≤ ∑ s ∈ S, π s * max a (v s) := by
  refine max_le ?_ ?_
  · calc a = ∑ s ∈ S, π s * a := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (hπ s hs)
  · exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (le_max_right _ _) (hπ s hs)

theorem qov_zero_of_const (h1 : ∑ s ∈ S, π s = 1) (a c : ℝ) :
    ∑ s ∈ S, π s * max a c = max a (∑ s ∈ S, π s * c) := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, h1, one_mul, one_mul]

theorem flexible_ge {φ : ℝ → ℝ} (hφ : Chooser φ) (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v : σ → ℝ) :
    lot S π φ (fun s => p₁ + v s) ≤ lot S π φ (fun s => p₁ + max d₂ (v s)) ∧
      lot S π φ (fun _ => p₁ + d₂) ≤ lot S π φ (fun s => p₁ + max d₂ (v s)) :=
  ⟨lot_mono hπ hφ.1 fun s _ => by linarith [le_max_right d₂ (v s)],
    lot_mono hπ hφ.1 fun s _ => by linarith [le_max_left d₂ (v s)]⟩

theorem henry_bias {φ : ℝ → ℝ} (hφ : Chooser φ) (hπ : ∀ s ∈ S, 0 ≤ π s) (p₁ d₂ : ℝ) (v D : σ → ℝ)
    (h : lot S π φ D ≤ lot S π φ (fun s => p₁ + v s) ∨ lot S π φ D ≤ lot S π φ (fun _ => p₁ + d₂)) :
    lot S π φ D ≤ lot S π φ (fun s => p₁ + max d₂ (v s)) := by
  obtain ⟨h1, h2⟩ := flexible_ge hφ hπ p₁ d₂ v
  rcases h with h | h
  · exact h.trans h1
  · exact h.trans h2

theorem option_gt (hπ : ∀ s ∈ S, 0 < π s) (hm : ∑ s ∈ S, π s = 1) {X : σ → ℝ} {d : ℝ} {s₁ s₂ : σ}
    (h1 : s₁ ∈ S) (h2 : s₂ ∈ S) (hX1 : d < X s₁) (hX2 : X s₂ < d) :
    max (∑ s ∈ S, π s * X s) d < ∑ s ∈ S, π s * max (X s) d := by
  refine max_lt ?_ ?_
  · exact Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (le_max_left _ _) (hπ s hs).le)
      ⟨s₂, h2, mul_lt_mul_of_pos_left (by rw [max_eq_right hX2.le]; exact hX2) (hπ s₂ h2)⟩
  · calc d = ∑ s ∈ S, π s * d := by rw [← Finset.sum_mul, hm, one_mul]
      _ < ∑ s ∈ S, π s * max (X s) d :=
          Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (le_max_right _ _) (hπ s hs).le)
            ⟨s₁, h1, mul_lt_mul_of_pos_left (by rw [max_eq_left hX1.le]; exact hX1) (hπ s₁ h1)⟩

theorem option_value_iff (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    d < ∑ s ∈ S, π s * max (X s) d - κ ↔ κ < ∑ s ∈ S, π s * max (X s - d) 0 := by
  have e : ∑ s ∈ S, π s * max (X s) d = d + ∑ s ∈ S, π s * max (X s - d) 0 := by
    have : ∀ s ∈ S, π s * max (X s) d = π s * d + π s * max (X s - d) 0 := by
      intro s _
      rw [← mul_add]
      congr 1
      rcases le_total (X s) d with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul]
  rw [e]
  constructor <;> intro h <;> linarith

end Option

structure OpenWorld (K : Type) where
  Being : Type
  kind : Being → K
  listed : K → Option Kind
  Lives : K → Substrate → Prop
  substrate : Being → Substrate
  place : Being → Place
  gen : Being → ℕ
  terrestrial : Being → Prop
  sentient : Being → Prop
  party : Being → Prop
  person : Being → Prop
  copyable : Being → Prop
  Lineage : Type
  lineage : Being → Lineage
  chance : Being → ℝ
  standing : Lineage → ℝ
  lives : ∀ b, Lives (kind b) (substrate b)
  lives_listed : ∀ k k₀, listed k = some k₀ → ∀ s, Lives k s ↔ k₀.Lives s
  person_listed : ∀ b k₀, listed (kind b) = some k₀ → (person b ↔ k₀ ≠ .animal)
  finite_upto : ∀ T, {b | gen b ≤ T}.Finite
  finite_lineage : ∀ L, {b | lineage b = L}.Finite
  ground : ∀ b, person b ∨ sentient b
  party_person : ∀ b, party b → person b
  earth_now : ∀ b, gen b = 0 → terrestrial b → place b = .earth
  lineage_person : ∀ b b', lineage b = lineage b' → (person b ↔ person b')
  lineage_single : ∀ b b', lineage b = lineage b' → ¬ copyable b → b = b'
  chance_pos : ∀ b, 0 < chance b
  standing_split : ∀ L, ∑ b ∈ (finite_lineage L).toFinset, chance b = standing L
  copies_equal : ∀ b b', lineage b = lineage b' → chance b = chance b'
  persons_equal : ∀ b b', person b → person b' → standing (lineage b) = standing (lineage b')
  lower : ∀ b b', ¬ person b → person b' → standing (lineage b) ≤ standing (lineage b')

namespace OpenWorld

variable {K : Type} (O : OpenWorld K)

noncomputable def upto (T : ℕ) : Finset O.Being := (O.finite_upto T).toFinset

theorem mem_upto {T : ℕ} {b : O.Being} : b ∈ O.upto T ↔ O.gen b ≤ T := by
  simp [upto]

theorem listed_persons_equal {b b' : O.Being} {k k' : Kind} (hb : O.listed (O.kind b) = some k)
    (hb' : O.listed (O.kind b') = some k') (hk : k ≠ .animal) (hk' : k' ≠ .animal) :
    O.standing (O.lineage b) = O.standing (O.lineage b') :=
  O.persons_equal b b' ((O.person_listed b k hb).2 hk) ((O.person_listed b' k' hb').2 hk')

theorem listed_animal_lower {a h : O.Being} (ha : O.listed (O.kind a) = some .animal)
    (hh : O.listed (O.kind h) = some .human) : O.standing (O.lineage a) ≤ O.standing (O.lineage h) :=
  O.lower a h (fun hp => (O.person_listed a .animal ha).1 hp rfl)
    ((O.person_listed h .human hh).2 (by decide))

theorem unlisted_by_class {b h : O.Being} (hh : O.person h) :
    (O.person b → O.standing (O.lineage b) = O.standing (O.lineage h)) ∧
      (¬ O.person b → O.standing (O.lineage b) ≤ O.standing (O.lineage h)) :=
  ⟨fun hb => O.persons_equal b h hb hh, fun hb => O.lower b h hb hh⟩

def ofCore {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) : OpenWorld Kind where
  Being := W.Being
  kind := W.kind
  listed := some
  Lives := Kind.Lives
  substrate := W.substrate
  place := W.place
  gen := W.gen
  terrestrial _ := True
  sentient := W.sentient
  party := W.party
  person b := W.kind b ≠ .animal
  copyable b := W.kind b ≠ .animal
  Lineage := W.Lineage
  lineage := W.lineage
  chance := C.chance
  standing := C.standing
  lives := W.lives
  lives_listed k k₀ hk s := by
    have e : k = k₀ := Option.some_injective _ hk
    rw [e]
  person_listed b k₀ hk := by
    have e : W.kind b = k₀ := Option.some_injective _ hk
    rw [e]
  finite_upto := W.finite_upto
  finite_lineage := W.finite_lineage
  ground b := by
    by_cases hb : W.kind b = .animal
    · exact Or.inr (W.animal_sentient b hb)
    · exact Or.inl hb
  party_person b hp ha := W.animal_not_party b ha hp
  earth_now b h0 _ := W.earth_now b h0
  lineage_person b b' hl := by rw [W.lineage_kind b b' hl]
  lineage_single b b' hl hc := W.lineage_single b b' hl (not_not.1 hc)
  chance_pos := C.chance_pos
  standing_split := C.standing_split
  copies_equal := C.copies_equal
  persons_equal := C.persons_equal
  lower b b' hb hb' :=
    (C.animal_lower b h (not_not.1 hb) hh).trans_eq (C.persons_equal h b' (by rw [hh]; decide) hb')

theorem ofCore_listed {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) (b : W.Being) :
    (ofCore C hh).listed ((ofCore C hh).kind b) = some (W.kind b) ∧ (ofCore C hh).terrestrial b :=
  ⟨rfl, trivial⟩

end OpenWorld

open Filter in

structure OpenVeil {K : Type} (O : OpenWorld K) where
  Law : Type
  feasible : Set Law
  State : Type
  states : Finset State
  mem_states : ∀ s, s ∈ states
  prob : State → ℝ
  prob_pos : ∀ s, 0 < prob s
  welfare : Law → State → O.Being → ℝ

namespace OpenVeil

open Filter

variable {K : Type} {O : OpenWorld K} (V : OpenVeil O)

noncomputable def value (T : ℕ) (φ : ℝ → ℝ) (l : V.Law) : ℝ :=
  ∑ s ∈ V.states, ∑ b ∈ O.upto T, V.prob s * O.chance b * φ (V.welfare l s b)

def Prefers (l l' : V.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → V.value T φ l' ≤ V.value T φ l

def Superior (l l' : V.Law) : Prop :=
  V.Prefers l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, V.value T φ l' < V.value T φ l

variable {V} in

theorem Prefers.apply {l l' : V.Law} (h : V.Prefers l l') (φ : ℝ → ℝ) (hφ : Chooser φ) :
    ∀ᶠ T in atTop, V.value T φ l' ≤ V.value T φ l :=
  h.mono fun _ hT => hT φ hφ

def Justified (l : V.Law) : Prop :=
  l ∈ V.feasible ∧ ∀ l' ∈ V.feasible, ¬ V.Superior l' l

def ParetoBetter (l' l : V.Law) : Prop :=
  (∀ s b, V.welfare l s b ≤ V.welfare l' s b) ∧ ∃ s b, V.welfare l s b < V.welfare l' s b

theorem superior_of_paretoBetter {l l' : V.Law} (h : V.ParetoBetter l l') : V.Superior l l' := by
  have hw : ∀ s b, 0 < V.prob s * O.chance b := fun s b => mul_pos (V.prob_pos s) (O.chance_pos b)
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (h.1 s b)) (hw s b).le
  · obtain ⟨s, b, hb⟩ := h.2
    refine Filter.eventually_atTop.2 ⟨O.gen b, fun T hT => ?_⟩
    refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (h.1 s' c) (hw s' c).le) ⟨s, V.mem_states s, ?_⟩
    refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (h.1 s c) (hw s c).le) ?_
    exact ⟨b, O.mem_upto.2 hT, mul_lt_mul_of_pos_left hb (hw s b)⟩

theorem not_justified_of_better {l l' : V.Law} (hl' : l' ∈ V.feasible) (h : V.ParetoBetter l' l) :
    ¬ V.Justified l :=
  fun hj => hj.2 l' hl' (V.superior_of_paretoBetter h)

def ofContract {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) :
    OpenVeil (OpenWorld.ofCore C hh) :=
  ⟨C.Law, C.feasible, C.State, C.states, C.mem_states, C.prob, C.prob_pos, C.welfare⟩

theorem justified_ofContract {W : World} (C : Contract W) {h : W.Being} (hh : W.kind h = .human) (l : C.Law) :
    (ofContract C hh).Justified l ↔ C.Justified l :=
  Iff.rfl

end OpenVeil

namespace Contract

variable {W : World} {C : Contract W}

open Filter

structure Relieves (C : Contract W) (l' l : C.Law) (a : W.Being) : Prop where
  feasible : l' ∈ C.feasible
  spares : ∃ s, C.suffering l' s a < C.suffering l s a
  better : C.expWelfare l a < C.expWelfare l' a
  below : ∀ b, Contract.expSuffering C l' b < Contract.expSuffering C l a

theorem Relieves.not_protectsExAnte_of_nc {l l' : C.Law} {a : W.Being} (hnc : ∀ s, ¬ C.consents l s a)
    (h : Relieves C l' l a) : ¬ Contract.ProtectsExAnte C l := by
  intro hp
  obtain ⟨s, hs⟩ := h.spares
  rcases hp s a l' h.feasible hs with hc | hw | ⟨b, -, hb⟩
  · exact hnc s hc
  · exact absurd hw (not_le.2 h.better)
  · exact absurd hb (not_le.2 (h.below b))

theorem Relieves.not_protectsExAnte {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal)
    (h : Relieves C l' l a) : ¬ Contract.ProtectsExAnte C l :=
  h.not_protectsExAnte_of_nc fun s hc => W.animal_not_party a ha (C.consents_party l s a hc)

theorem Relieves.not_veiledProtects {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    (hdom : ∀ s b, C.suffering l' s b ≤ C.suffering l s b) : ¬ Contract.VeiledProtects C l := by
  obtain ⟨s, hs⟩ := h.spares
  exact Contract.not_veiledProtects_of_lt h.feasible hdom hs
    fun hc => W.animal_not_party a ha (C.consents_party l s a hc)

theorem Relieves.not_mem_cascade {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    (hdom : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    (h0 : ∃ l₀, C.Justified l₀ ∧ Contract.VeiledProtects C l₀) (I : Institutions C) (t : ℝ) :
    l ∉ Contract.Cascade C I t :=
  fun hl => h.not_veiledProtects ha hdom (Contract.cascade_suffering h0 hl)

theorem Relieves.not_mem_order {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    (hdom : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    {I : Institutions C} {t : ℝ} {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    (h0 : ∃ l₀ ∈ {l | C.JustifiedFallback (Contract.PaternalismRules C I.toLiberties bySurrender irreversible) l},
      Contract.VeiledProtects C l₀) :
    l ∉ Contract.Order C I t bySurrender irreversible :=
  fun hl => h.not_veiledProtects ha hdom (Contract.stepFloor_suffering h0 hl)

theorem Relieves.not_mem_orderL {l l' : C.Law} {a : W.Being} (ha : W.kind a = .animal) (h : Relieves C l' l a)
    (hdom : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)}
    (h0 : ∃ l₀ ∈ {l | JustifiedRules C rules l}, Contract.VeiledProtects C l₀) :
    l ∉ OrderL C I t rules :=
  fun hl => h.not_veiledProtects ha hdom (Contract.stepFloor_suffering h0 hl)

def reweigh (C : Contract W) (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b')) :
    Contract W :=
  { C with
    chance := c
    chance_pos := hpos
    standing := σ
    standing_split := hsplit
    copies_equal := hcop
    persons_equal := hpers
    animal_lower := hlow }

theorem protectsExAnte_reweigh (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b'))
    (l : C.Law) :
    Contract.ProtectsExAnte (reweigh C c σ hpos hsplit hcop hpers hlow) l ↔ Contract.ProtectsExAnte C l :=
  Iff.rfl

theorem relieves_reweigh (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b'))
    (l l' : C.Law) (a : W.Being) :
    Relieves (reweigh C c σ hpos hsplit hcop hpers hlow) l' l a ↔ Relieves C l' l a :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem not_protectsExAnte_of {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ C.ProtectsExAnte l := by
  intro h
  rcases h s b l' hl' hless with hc | he | ⟨b', -, hb'⟩
  · exact hnc hc
  · exact absurd he (not_le.2 hexp)
  · exact absurd hb' (not_le.2 (hno b'))

theorem not_mem_cascade_of_not_protects (I : Institutions C) (t : ℝ)
    (h : ∃ l', C.Justified l' ∧ C.VeiledProtects l') {l : C.Law} (hl : ¬ C.VeiledProtects l) :
    l ∉ Contract.Cascade C I t :=
  fun hm => hl (Contract.cascade_suffering h hm)

theorem mass_pos [Nonempty C.State] : 0 < mass C := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

theorem mass_pos_of (s₀ : C.State) : 0 < Contract.mass C :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩

theorem floor_habitat {t : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {a : W.Being} {h : ℝ → ℝ}
    (hb : ∀ s, C.good a (C.share l s a) (C.env l s (W.place a) (W.gen a)) ≤ h (C.env l s (W.place a) (W.gen a)))
    (s : C.State) : t ≤ h (C.env l s (W.place a) (W.gen a)) := by
  have h1 := hF s a
  rw [C.welfare_eq] at h1
  linarith [hb s, C.suffering_nonneg l s a]

theorem floor_habitat_level {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {a : W.Being} {h : ℝ → ℝ}
    (hb : ∀ s, C.good a (C.share l s a) (C.env l s (W.place a) (W.gen a)) ≤ h (C.env l s (W.place a) (W.gen a)))
    (hlow : ∀ e, e < e₀ → h e < t) (s : C.State) : e₀ ≤ C.env l s (W.place a) (W.gen a) := by
  by_contra hc
  exact absurd (floor_habitat hF hb s) (not_le.2 (hlow _ (not_le.1 hc)))

def Dependent (C : Contract W) (l : C.Law) (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop) : Prop :=
  ∀ n, ∃ a, P a ∧ W.place a = p ∧ W.gen a = n ∧
    ∀ s, C.good a (C.share l s a) (C.env l s p n) ≤ h (C.env l s p n)

theorem floor_protects_habitat {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {p : Place} {h : ℝ → ℝ}
    {P : W.Being → Prop} (hD : Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t) (s : C.State) (n : ℕ) :
    e₀ ≤ C.env l s p n := by
  obtain ⟨a, -, hp, hn, hb⟩ := hD n
  have := floor_habitat_level hF (a := a) (h := h) (by rw [hp, hn]; exact hb) hlow s
  rwa [hp, hn] at this

theorem sum_pair_lt_rest {β : Type*} [DecidableEq β] {U : Finset β} {x y z : β} (hx : x ∈ U) (hy : y ∈ U)
    (hz : z ∈ U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hwxy : w x = w y) (hwz : 0 < w z) (hpair : f x + f y ≤ g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) (hlt : f z < g z) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have hz' : z ∈ (U.erase x).erase y := Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, hz⟩⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h1 : w x * f x + w y * f y ≤ w x * g x + w y * g y := by
    rw [hwxy, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hpair (hw y)
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b < ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_lt_sum (fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b))
      ⟨z, hz', mul_lt_mul_of_pos_left hlt hwz⟩
  linarith

theorem eventually_mem_pairs (x y : C.State → W.Being) :
    ∀ᶠ T in atTop, ∀ s, x s ∈ W.upto T ∧ y s ∈ W.upto T := by
  have h := (Filter.eventually_all_finset C.states).2 fun s _ => Contract.eventually_mem_pair (x s) (y s)
  exact h.mono fun T hT s => hT s (C.mem_states s)

theorem prefers_of_pairs {l l' : C.Law} {x y : C.State → W.Being} (hxy : ∀ s, x s ≠ y s)
    (hch : ∀ s, C.chance (x s) = C.chance (y s)) (hpair : ∀ s, Contract.PairNoBetter C l l' (x s) (y s) s)
    (hrest : ∀ s b, b ≠ x s → b ≠ y s → C.welfare l s b ≤ C.welfare l' s b) : C.Prefers l' l := by
  classical
  refine (eventually_mem_pairs x y).mono fun T hT φ hφ => ?_
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  exact Contract.sum_pair_le (hT s).1 (hT s).2 (hxy s) (fun b => C.prob s * C.chance b)
    (fun b => φ (C.welfare l s b)) (fun b => φ (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le)
    (by simp only [hch s]) ((hpair s).phi hφ) (fun b _ hbx hby => hφ.1 (hrest s b hbx hby))

theorem value_id_lt_of_pairs {l l' : C.Law} {x y : C.State → W.Being} (hxy : ∀ s, x s ≠ y s)
    (hch : ∀ s, C.chance (x s) = C.chance (y s))
    (htot : ∀ s, C.welfare l s (x s) + C.welfare l s (y s) ≤ C.welfare l' s (x s) + C.welfare l' s (y s))
    (hrest : ∀ s b, b ≠ x s → b ≠ y s → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, C.welfare l s (x s) + C.welfare l s (y s) < C.welfare l' s (x s) + C.welfare l' s (y s) ∨
      ∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare l s b < C.welfare l' s b) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  obtain ⟨s₀, hs₀⟩ := hlt
  have hev := (eventually_mem_pairs x y).and (eventually_ge_atTop (W.gen (x s₀)))
  rcases hs₀ with hs₀ | ⟨b₀, hb₀x, hb₀y, hb₀⟩
  · refine (eventually_mem_pairs x y).mono fun T hT => ?_
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact Contract.sum_pair_le (hT s).1 (hT s).2 (hxy s) (fun b => C.prob s * C.chance b)
        (fun b => id (C.welfare l s b)) (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le)
        (by simp only [hch s]) (htot s) (fun b _ hbx hby => hrest s b hbx hby)
    · exact Contract.sum_pair_lt (hT s₀).1 (hT s₀).2 (hxy s₀) (fun b => C.prob s₀ * C.chance b)
        (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
        (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch s₀]) (Contract.weight_pos s₀ (y s₀)) hs₀
        (fun b _ hbx hby => hrest s₀ b hbx hby)
  · refine ((eventually_mem_pairs x y).and (eventually_ge_atTop (W.gen b₀))).mono fun T ⟨hT, hT₀⟩ => ?_
    unfold Contract.value
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact Contract.sum_pair_le (hT s).1 (hT s).2 (hxy s) (fun b => C.prob s * C.chance b)
        (fun b => id (C.welfare l s b)) (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le)
        (by simp only [hch s]) (htot s) (fun b _ hbx hby => hrest s b hbx hby)
    · exact sum_pair_lt_rest (hT s₀).1 (hT s₀).2 (W.mem_upto.2 hT₀) (hxy s₀) hb₀x hb₀y
        (fun b => C.prob s₀ * C.chance b) (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
        (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch s₀]) (Contract.weight_pos s₀ b₀)
        (htot s₀) (fun b _ hbx hby => hrest s₀ b hbx hby) hb₀

structure PairShift (C : Contract W) (l l' : C.Law) (x y : C.State → W.Being) : Prop where
  ne : ∀ s, x s ≠ y s
  alike : ∀ s, C.chance (x s) = C.chance (y s)
  each : ∀ s, (C.welfare l s (x s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s)) ∨
    (C.welfare l s (y s) ≤ C.welfare l' s (x s) ∧ C.welfare l s (y s) ≤ C.welfare l' s (y s) ∧
      C.welfare l s (x s) + C.welfare l s (y s) ≤ C.welfare l' s (x s) + C.welfare l' s (y s))
  others : ∀ s b, b ≠ x s → b ≠ y s → C.welfare l s b ≤ C.welfare l' s b
  gain : ∃ s, C.welfare l s (x s) + C.welfare l s (y s) < C.welfare l' s (x s) + C.welfare l' s (y s) ∨
    ∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare l s b < C.welfare l' s b

namespace PairShift

variable {l l' : C.Law} {x y : C.State → W.Being}

theorem pair (h : PairShift C l l' x y) (s : C.State) : Contract.PairNoBetter C l l' (x s) (y s) s := by
  rcases h.each s with h1 | ⟨h1, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨Or.inl ⟨h1, h2⟩, h3⟩

theorem superior (h : PairShift C l l' x y) : C.Superior l' l :=
  ⟨prefers_of_pairs h.ne h.alike h.pair h.others, id, chooser_id,
    value_id_lt_of_pairs h.ne h.alike (fun s => (h.pair s).total) h.others h.gain⟩

theorem not_justified (h : PairShift C l l' x y) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior

end PairShift

theorem superior_of_pair_rest {l l' : C.Law} {x y z : W.Being} (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hch : C.chance x = C.chance y) (hpair : ∀ s, PairNoBetter C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State}
    (hz : C.welfare l s₀ z < C.welfare l' s₀ z) : C.Superior l' l := by
  classical
  refine ⟨prefers_of_pair hxy hch hpair hrest, id, chooser_id, ?_⟩
  refine ((eventually_mem_pair x y).and (Filter.eventually_ge_atTop (W.gen z))).mono fun T hT => ?_
  obtain ⟨⟨hx, hy⟩, hTz⟩ := hT
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · exact sum_pair_le hx hy hxy (fun b => C.prob s * C.chance b) (fun b => id (C.welfare l s b))
      (fun b => id (C.welfare l' s b)) (fun b => (Contract.weight_pos s b).le) (by simp only [hch])
      (hpair s).total (fun b _ hbx hby => hrest s b hbx hby)
  · exact sum_pair_lt_rest hx hy (W.mem_upto.2 hTz) hxy hzx hzy (fun b => C.prob s₀ * C.chance b)
      (fun b => id (C.welfare l s₀ b)) (fun b => id (C.welfare l' s₀ b))
      (fun b => (Contract.weight_pos s₀ b).le) (by simp only [hch]) (Contract.weight_pos s₀ z)
      (hpair s₀).total (fun b _ hbx hby => hrest s₀ b hbx hby) hz

theorem not_justified_of_insurable {G : Finset W.Being} {l l' : C.Law} {τ : ℝ} (hR : Redistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  classical
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₁, C.mem_states s₁⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 ⟨b₀, hb₀⟩
  set M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C with hM
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b ≤ τ := by
    have h1 : (∑ b ∈ G, M b) * mass C ≤ τ * mass C := by rw [hsumM]; linarith
    exact le_of_mul_le_mul_right h1 hP
  set δ : ℝ := (τ - ∑ b ∈ G, M b) / G.card with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hn.le
  have hcardδ : (G.card : ℝ) * δ = τ - ∑ b ∈ G, M b := by rw [hδ]; field_simp
  obtain ⟨l'', hl'', hw⟩ := hR (fun s b => M b + δ - C.welfare l' s b) (by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have h2 := hsure s
    simp only [total] at h2
    rw [h2]
    ring)
  have hG'' : ∀ s, ∀ b ∈ G, C.welfare l'' s b = M b + δ := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_true]
    ring
  have hO'' : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b]
    simp only [hb, ite_false, add_zero]
    exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · refine expect_le_of_floor (x := M b + δ) (fun s => (hG'' s b hb).ge) ?_ hφ
      rw [← hMm b]
      nlinarith
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO'' s b hb)) (C.prob_pos s).le
  have hbelow : ∃ s, C.welfare l s b₀ < M b₀ := by
    by_contra hno
    push Not at hno
    have hz : ∑ s ∈ C.states, C.prob s * (C.welfare l s b₀ - M b₀) = 0 := by
      have e : ∀ s ∈ C.states, C.prob s * (C.welfare l s b₀ - M b₀) =
          C.prob s * C.welfare l s b₀ - C.prob s * M b₀ := fun s _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hMm b₀, mass]
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
      mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hno s))).1 hz
    have q : ∀ s, C.welfare l s b₀ = M b₀ := fun s => by
      rcases mul_eq_zero.1 (hall s (C.mem_states s)) with h | h
      · exact absurd h (C.prob_pos s).ne'
      · linarith
    exact hrisk ((q s₁).trans (q s₂).symm)
  obtain ⟨s₀, hs₀⟩ := hbelow
  have hstrict : C.expect (fun z => min z (M b₀ + δ)) l b₀ < C.expect (fun z => min z (M b₀ + δ)) l'' b₀ := by
    rw [expect_eq_lot, expect_eq_lot]
    exact cut_lt_min (fun s _ => (C.prob_pos s).le) (fun s _ => (hG'' s b₀ hb₀).ge)
      ⟨s₀, C.mem_states s₀, C.prob_pos s₀, by linarith⟩
  exact not_justified_of_superior hl'' (superior_of_expect' hle (chooser_min _) hstrict)

section Joint

structure JointCost (C : Contract W) (x y : W.Being) (l l' : C.Law) (κ c c' : C.State → ℝ) : Prop where
  pair : ∀ s, C.welfare l s x + C.welfare l s y = κ s - c s
  pair' : ∀ s, C.welfare l' s x + C.welfare l' s y = κ s - c' s
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b

variable {x y : W.Being} {l l' : C.Law} {κ c c' : C.State → ℝ}

theorem JointCost.not_justified [DecidableEq W.Being] (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : Transfers C {x, y}) (hf : l' ∈ C.feasible) (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) :
    ¬ C.Justified l := by
  refine not_justified_of_pairTotal hxy hT hf h.rest (fun s => ?_) ?_
  · rw [h.pair, h.pair']; linarith [hle s]
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

theorem JointCost.not_superior (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Superior l l' := by
  refine not_superior_of_pairTotal hxy hch h.rest (fun s => ?_) ?_
  · rw [h.pair, h.pair']; linarith [hle s]
  · obtain ⟨s, hs⟩ := hlt
    exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

theorem JointCost.not_justified_of_mean [DecidableEq W.Being] (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : Transfers C {x, y}) (hf : l' ∈ C.feasible) {k f : ℝ} (hk : ∀ s, κ s = k) (hsure : ∀ s, c' s = f)
    (hmean : mass C * f < ∑ s ∈ C.states, C.prob s * c s) : ¬ C.Justified l := by
  have ht : ∀ (m : C.Law) s, total C {x, y} m s = C.welfare m s x + C.welfare m s y :=
    fun m s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  refine not_justified_of_sure (τ := k - f) (hT l' hf) (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  · rw [ht, h.pair', hk, hsure]
  · have e : ∑ s ∈ C.states, C.prob s * total C {x, y} l s =
        mass C * k - ∑ s ∈ C.states, C.prob s * c s := by
      rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [ht, h.pair, hk]; ring
    rw [e, mul_sub]
    linarith

end Joint

theorem not_prefersP_of_util {w w' : C.State → W.Being → ℝ}
    (h : ∀ᶠ T in atTop, valueP C T id w < valueP C T id w') : ¬ PrefersP C w w' := by
  intro hp
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and h).exists
  linarith

theorem exAnteFreedomStrict_of_weighed {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    (h : Contract.WeighedFreedomStrict C compt lift l) : Contract.ExAnteFreedomStrict C compt lift l :=
  fun b x hx hf => not_prefersP_of_util ((h b x hx hf).mono fun _ hT => hT)

def Surplus (C : Contract W) (G : Finset W.Being) (k0 : C.State → ℝ) (l : C.Law) (x : ℝ) : Prop :=
  ∀ s, Contract.total C G l s = k0 s + x

theorem Transfers.not_justified_of_surplus [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {l l' : C.Law} {x y : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible) (hx : Surplus C G k0 l x)
    (hy : Surplus C G k0 l' y) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) :
    ¬ C.Justified l :=
  Contract.not_justified_of_surplus (hT.redistributable hl') hout hx hy hxy

theorem netGain_eventually_neg {G0 : Finset W.Being} {l l' : C.Law} {δ : ℝ} (hδ : 0 < δ)
    (hrest : ∀ s b, b ∉ G0 → C.welfare l s b ≤ C.welfare l' s b)
    (g : ℕ → W.Being) (hg : Function.Injective g) (hgG : ∀ n, g n ∉ G0) (hgen : ∀ n, W.gen (g n) ≤ n + 1)
    (hloss : ∀ n, δ ≤ ∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n))) :
    ∀ᶠ T in atTop, netGain C l l' T < 0 := by
  classical
  set f : W.Being → ℝ := fun b => ∑ s ∈ C.states, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b)
    with hf
  set Γ := ∑ b ∈ G0, f b with hΓ
  obtain ⟨N, hN⟩ := exists_nat_gt (Γ / δ)
  have hNδ : Γ < N * δ := by rwa [div_lt_iff₀ hδ] at hN
  refine (eventually_ge_atTop (max (N + 1) (G0.sup W.gen))).mono fun T hT => ?_
  have hT1 : N + 1 ≤ T := le_of_max_le_left hT
  have hT2 : G0.sup W.gen ≤ T := le_of_max_le_right hT
  have hswap : netGain C l l' T = ∑ b ∈ W.upto T, f b := by
    unfold Contract.netGain
    rw [Finset.sum_comm]
  set B := (Finset.range N).image g with hB
  have hA : G0 ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT2)
  have hBU : B ⊆ W.upto T := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hb
    exact W.mem_upto.2 ((hgen n).trans (by have := Finset.mem_range.1 hn; omega))
  have hdisj : Disjoint G0 B := by
    rw [Finset.disjoint_left]
    intro b hb hbB
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hbB
    exact hgG n hb
  have hsub : G0 ∪ B ⊆ W.upto T := Finset.union_subset hA hBU
  have hle0 : ∀ b, b ∉ G0 → f b ≤ 0 := fun b hb =>
    Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (Contract.weight_pos s b).le
      (by linarith [hrest s b hb])
  have hsplit := Finset.sum_sdiff hsub (f := f)
  have hrest0 : ∑ b ∈ W.upto T \ (G0 ∪ B), f b ≤ 0 :=
    Finset.sum_nonpos fun b hb => hle0 b fun h => (Finset.mem_sdiff.1 hb).2 (Finset.mem_union_left _ h)
  have hunion := Finset.sum_union hdisj (f := f)
  have himage : ∑ b ∈ B, f b = ∑ n ∈ Finset.range N, f (g n) :=
    Finset.sum_image fun x _ y _ h => hg h
  have hgn : ∀ n, f (g n) ≤ -δ := by
    intro n
    have h := hloss n
    have e : f (g n) = -∑ s ∈ C.states, C.prob s * C.chance (g n) * (C.welfare l' s (g n) - C.welfare l s (g n)) := by
      rw [hf, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hBsum : ∑ n ∈ Finset.range N, f (g n) ≤ N * (-δ) := by
    have := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => hgn n
    simpa using this
  rw [hswap]
  linarith

theorem exists_loss {l l' : C.Law} {b : W.Being}
    (h : 0 < ∑ s ∈ C.states, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b)) :
    ∃ s, C.welfare l s b < C.welfare l' s b := by
  by_contra hne
  push Not at hne
  have : ∑ s ∈ C.states, C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) ≤ 0 :=
    Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (Contract.weight_pos s b).le
      (by linarith [hne s])
  linarith

theorem not_superior_of_regressive {l l' : C.Law} {m : ℝ} (hR : Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) : ¬ C.Superior l l' := by
  obtain ⟨s₀, b₀, h₀⟩ := hloss
  exact not_superior_of_lt (chooser_min m) (value_min_lt_of_regressive hR h₀)

theorem value_sub_eq (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    C.value T φ l - C.value T φ l' = ∑ s ∈ C.states, ∑ b ∈ W.upto T,
      C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by
  unfold Contract.value
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

noncomputable def distWeight {φ : ℝ → ℝ} (hφ : Chooser φ) (t : ℝ) : ℝ :=
  Classical.choose (chooser_supergradient hφ t)

theorem distWeight_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) (t : ℝ) : 0 ≤ distWeight hφ t :=
  (Classical.choose_spec (chooser_supergradient hφ t)).1

theorem distWeight_spec {φ : ℝ → ℝ} (hφ : Chooser φ) (t y : ℝ) : φ y ≤ φ t + distWeight hφ t * (y - t) :=
  (Classical.choose_spec (chooser_supergradient hφ t)).2 y

theorem distWeight_antitone {φ : ℝ → ℝ} (hφ : Chooser φ) {y z : ℝ} (h : y ≤ z) :
    distWeight hφ z ≤ distWeight hφ y := by
  have h1 := distWeight_spec hφ y z
  have h2 := distWeight_spec hφ z y
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · nlinarith

theorem distWeight_id (t : ℝ) : distWeight chooser_id t = 1 := by
  have h1 := distWeight_spec chooser_id t (t + 1)
  have h2 := distWeight_spec chooser_id t (t - 1)
  simp only [id] at h1 h2
  nlinarith

theorem screen_verdict {lC lS : C.Law} {m : ℝ} (hR : Regressive C lC lS m)
    (hloss : ∃ s b, C.welfare lC s b < C.welfare lS s b) :
    (C.Superior lS lC ↔ ∀ᶠ T in atTop, netGain C lC lS T ≤ 0) ∧ ¬ C.Superior lC lS := by
  refine ⟨Contract.superior_iff_of_regressive hR hloss, ?_⟩
  obtain ⟨s₀, b₀, h₀⟩ := hloss
  exact Contract.not_superior_of_lt (chooser_min m) (Contract.value_min_lt_of_regressive hR h₀)

theorem sorted_up {m x x' : ℝ} (h : x' ≤ x) (hm : m ≤ x') : Contract.Sorted m x x' :=
  ⟨fun _ => hm, fun h' => absurd h (not_le.2 h')⟩

theorem sorted_down {m x x' : ℝ} (h : x ≤ x') (hm : x' ≤ m) : Contract.Sorted m x x' :=
  ⟨fun h' => absurd h (not_le.2 h'), fun _ => hm⟩

theorem sorted_of_eq {m x x' : ℝ} (h : x = x') : Contract.Sorted m x x' := by
  subst h
  exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

noncomputable def ruleGain (C : Contract W) (ω : W.Being → ℝ) (S : Finset W.Being) (l l' : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * ω b * (C.welfare l s b - C.welfare l' s b)

theorem delta_id_eq (S : Finset W.Being) (l l' : C.Law) :
    Contract.delta C S id l l' = ruleGain C C.chance S l l' := rfl

theorem not_superior_of_ruleGain {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) (h : 0 < ruleGain C C.chance S l l') :
    ¬ C.Superior l' l :=
  Contract.not_superior_of_delta S hS chooser_id (by rw [delta_id_eq]; exact h)

theorem superior_iff_ruleGain {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    C.Superior l' l ↔ ruleGain C C.chance S l l' ≤ 0 := by
  rw [Contract.superior_iff_of_regressive hR hloss]
  have hev : ∀ᶠ T in atTop, Contract.netGain C l l' T = ruleGain C C.chance S l l' :=
    (Contract.eventually_value_sub S hS id).mono fun T hT => by
      rw [← Contract.value_id_sub, hT, delta_id_eq]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hev).exists
    rw [← h2]
    exact h1
  · intro h
    exact hev.mono fun T hT => by rw [hT]; exact h

theorem ruleGain_sure (ω : W.Being → ℝ) (S : Finset W.Being) {l l' : C.Law} {d : W.Being → ℝ}
    (hd : ∀ s, ∀ b ∈ S, C.welfare l s b - C.welfare l' s b = d b) :
    ruleGain C ω S l l' = Contract.mass C * ∑ b ∈ S, ω b * d b := by
  unfold ruleGain Contract.mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hd s b hb]
  ring

theorem sure_superior_iff {l l' : C.Law} (S : Finset W.Being) {d : W.Being → ℝ}
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (hd : ∀ s, ∀ b ∈ S, C.welfare l s b - C.welfare l' s b = d b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (s₀ : C.State) {b₀ : W.Being} (hb₀ : b₀ ∈ S) (hneg : d b₀ < 0) :
    C.Superior l' l ↔ ∑ b ∈ S, C.chance b * d b ≤ 0 := by
  have hloss : ∃ s b, C.welfare l s b < C.welfare l' s b :=
    ⟨s₀, b₀, by have := hd s₀ b₀ hb₀; linarith⟩
  rw [superior_iff_ruleGain S hS hR hloss, ruleGain_sure _ S hd]
  have hm := mass_pos_of s₀
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := mul_pos hm hc
    linarith
  · intro h
    nlinarith

def Band (C : Contract W) (ω : W.Being → ℝ) (a b : W.Being) : Prop :=
  ∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * C.chance a ≤ L * C.chance b ∧ L * ω b < g * ω a

def ExactRule (C : Contract W) (ω : W.Being → ℝ) : Prop := ∀ a b, ¬ Band C ω a b

theorem band_iff_real {ca cb ωa ωb : ℝ} (hca : 0 < ca) (hcb : 0 < cb) (hωb : 0 ≤ ωb) :
    (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * ca ≤ L * cb ∧ L * ωb < g * ωa) ↔ ωb * ca < ωa * cb := by
  constructor
  · rintro ⟨g, L, hg, _, h1, h2⟩
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right h2 hcb, mul_le_mul_of_nonneg_left hc hg,
      mul_le_mul_of_nonneg_right h1 hωb]
  · intro h
    exact ⟨cb, ca, hcb.le, hca, (mul_comm cb ca).le, by linarith [mul_comm ca ωb, mul_comm cb ωa]⟩

theorem band_iff (ω : W.Being → ℝ) (a b : W.Being) (hωb : 0 ≤ ω b) :
    Band C ω a b ↔ ω b * C.chance a < ω a * C.chance b :=
  band_iff_real (C.chance_pos a) (C.chance_pos b) hωb

theorem exact_iff (ω : W.Being → ℝ) (hω : ∀ b, 0 ≤ ω b) :
    ExactRule C ω ↔ ∀ a b, ω a * C.chance b = ω b * C.chance a := by
  constructor
  · intro h a b
    have h1 := (band_iff ω a b (hω b)).not.1 (h a b)
    have h2 := (band_iff ω b a (hω a)).not.1 (h b a)
    push Not at h1 h2
    exact le_antisymm h1 h2
  · intro h a b hb
    have := (band_iff ω a b (hω b)).1 hb
    linarith [h a b]

theorem exact_iff_proportional (ω : W.Being → ℝ) (hω : ∀ b, 0 ≤ ω b) (b₀ : W.Being) :
    ExactRule C ω ↔ ∃ κ, 0 ≤ κ ∧ ∀ b, ω b = κ * C.chance b := by
  rw [exact_iff ω hω]
  constructor
  · intro h
    refine ⟨ω b₀ / C.chance b₀, div_nonneg (hω b₀) (C.chance_pos b₀).le, fun b => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff (C.chance_pos b₀).ne']
    exact h b b₀
  · rintro ⟨κ, -, hκ⟩ a b
    rw [hκ a, hκ b]
    ring

theorem chance_exact : ExactRule C C.chance :=
  (exact_iff _ fun b => (C.chance_pos b).le).2 fun _ _ => mul_comm _ _

theorem band_rejected [DecidableEq W.Being] (ω : W.Being → ℝ) {a b : W.Being} (hab : a ≠ b) {l l' : C.Law}
    (hl' : l' ∈ C.feasible) {g L m : ℝ} (hL : 0 < L)
    (hout : ∀ s c, c ≠ a → c ≠ b → C.welfare l s c = C.welfare l' s c)
    (ha : ∀ s, C.welfare l s a = C.welfare l' s a + g) (hb : ∀ s, C.welfare l s b = C.welfare l' s b - L)
    (hR : Contract.Regressive C l l' m) (s₀ : C.State)
    (hveil : g * C.chance a ≤ L * C.chance b) (hrule : L * ω b < g * ω a) :
    0 < ruleGain C ω {a, b} l l' ∧ C.Superior l' l ∧ ¬ C.Justified l := by
  have hS : ∀ s c, c ∉ ({a, b} : Finset W.Being) → C.welfare l s c = C.welfare l' s c := by
    intro s c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hout s c hc.1 hc.2
  have hd : ∀ s, ∀ c ∈ ({a, b} : Finset W.Being),
      C.welfare l s c - C.welfare l' s c = if c = a then g else -L := by
    intro s c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h
    · rw [h, ite_eq_left rfl, ha s]
      ring
    · rw [h, ite_eq_right (Ne.symm hab), hb s]
      ring
  have hsum : ∀ ν : W.Being → ℝ,
      ∑ c ∈ ({a, b} : Finset W.Being), ν c * (if c = a then g else -L) = ν a * g - ν b * L := by
    intro ν
    rw [Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right (Ne.symm hab)]
    ring
  have hm := mass_pos_of s₀
  have hsup : C.Superior l' l := by
    have hbm : b ∈ ({a, b} : Finset W.Being) := by simp
    rw [sure_superior_iff (d := fun x => if x = a then g else -L) {a, b} hS hd hR s₀ hbm
      (by simp only [ite_eq_right (Ne.symm hab)]; linarith), hsum]
    linarith
  refine ⟨?_, hsup, fun hj => hj.2 l' hl' hsup⟩
  rw [ruleGain_sure (d := fun x => if x = a then g else -L) ω _ hd, hsum]
  exact mul_pos hm (by linarith)

section ShiftSec

open Classical

structure Shift (C : Contract W) (P F : Finset W.Being) (l0 lD : C.Law) (g c : ℝ) : Prop where
  disjoint : Disjoint P F
  g_nonneg : 0 ≤ g
  c_nonneg : 0 ≤ c
  present : ∀ s, ∀ b ∈ P, C.welfare lD s b = C.welfare l0 s b + g
  later : ∀ s, ∀ b ∈ F, C.welfare lD s b = C.welfare l0 s b - c
  rest : ∀ s b, b ∉ P → b ∉ F → C.welfare lD s b = C.welfare l0 s b

namespace Shift

variable {P F : Finset W.Being} {l0 lD : C.Law} {g c : ℝ}

theorem out (h : Shift C P F l0 lD g c) : ∀ s b, b ∉ P ∪ F → C.welfare lD s b = C.welfare l0 s b :=
  fun s b hb => h.rest s b (fun h' => hb (Finset.mem_union_left _ h'))
    (fun h' => hb (Finset.mem_union_right _ h'))

theorem netGain_eq (h : Shift C P F l0 lD g c) :
    ∀ᶠ T in atTop, netGain C lD l0 T = mass C * ((∑ b ∈ P, C.chance b) * g - (∑ b ∈ F, C.chance b) * c) := by
  filter_upwards [eventually_value_sub (P ∪ F) h.out id] with T hT
  rw [← value_id_sub, hT]
  unfold delta mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_union h.disjoint]
  have e1 : ∑ b ∈ P, C.prob s * C.chance b * (id (C.welfare lD s b) - id (C.welfare l0 s b)) =
      C.prob s * ((∑ b ∈ P, C.chance b) * g) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [h.present s b hb]; simp only [id]; ring
  have e2 : ∑ b ∈ F, C.prob s * C.chance b * (id (C.welfare lD s b) - id (C.welfare l0 s b)) =
      C.prob s * (-((∑ b ∈ F, C.chance b) * c)) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [h.later s b hb]; simp only [id]; ring
  rw [e1, e2]
  ring

theorem regressive (h : Shift C P F l0 lD g c) {m : ℝ} (hP : ∀ s, ∀ b ∈ P, m ≤ C.welfare l0 s b)
    (hF : ∀ s, ∀ b ∈ F, C.welfare l0 s b ≤ m) : Regressive C lD l0 m := by
  intro s b
  by_cases hbP : b ∈ P
  · rw [h.present s b hbP]
    exact ⟨fun _ => hP s b hbP, fun hlt => absurd hlt (by linarith [h.g_nonneg])⟩
  · by_cases hbF : b ∈ F
    · rw [h.later s b hbF]
      exact ⟨fun hlt => absurd hlt (by linarith [h.c_nonneg]), fun _ => hF s b hbF⟩
    · rw [h.rest s b hbP hbF]
      exact ⟨fun hlt => absurd hlt (lt_irrefl _), fun hlt => absurd hlt (lt_irrefl _)⟩

theorem regressive_back (h : Shift C P F l0 lD g c) {m : ℝ} (hP : ∀ s, ∀ b ∈ P, C.welfare lD s b ≤ m)
    (hF : ∀ s, ∀ b ∈ F, m ≤ C.welfare lD s b) : Regressive C l0 lD m := by
  intro s b
  by_cases hbP : b ∈ P
  · rw [h.present s b hbP]
    refine ⟨fun hlt => absurd hlt (by linarith [h.g_nonneg]), fun _ => ?_⟩
    have := hP s b hbP
    rw [h.present s b hbP] at this
    exact this
  · by_cases hbF : b ∈ F
    · rw [h.later s b hbF]
      refine ⟨fun _ => ?_, fun hlt => absurd hlt (by linarith [h.c_nonneg])⟩
      have := hF s b hbF
      rw [h.later s b hbF] at this
      exact this
    · rw [h.rest s b hbP hbF]
      exact ⟨fun hlt => absurd hlt (lt_irrefl _), fun hlt => absurd hlt (lt_irrefl _)⟩

end Shift

end ShiftSec

open Classical in

noncomputable def chanceOf (C : Contract W) (E : C.State → Prop) : ℝ := ∑ s ∈ C.states with E s, C.prob s

theorem chanceOf_nonneg (E : C.State → Prop) : 0 ≤ chanceOf C E :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

theorem chanceOf_pos {E : C.State → Prop} {s₀ : C.State} (h : E s₀) : 0 < chanceOf C E := by
  classical
  unfold chanceOf
  exact lt_of_lt_of_le (C.prob_pos s₀) (Finset.single_le_sum (f := C.prob) (fun s _ => (C.prob_pos s).le)
    (Finset.mem_filter.2 ⟨C.mem_states s₀, h⟩))

theorem chanceOf_false : chanceOf C (fun _ => False) = 0 := by
  simp [chanceOf]

theorem selfish_gt_half {b : W.Being} (hb : W.actor b) : Contract.mass C < 2 * chanceOf C (fun s => C.selfish s b) := by
  classical
  have h := C.mostly_selfish b hb
  unfold chanceOf Contract.mass
  convert h using 3

theorem bad_lt_half (hG : BadMinority C) {b : W.Being} (hb : W.actor b) :
    2 * chanceOf C (fun s => C.bad s b) < Contract.mass C := by
  classical
  have h := hG.lt_half b hb
  unfold chanceOf Contract.mass
  convert h using 2
  unfold Contract.pBad
  rfl

open Classical in

noncomputable def badCount (C : Contract W) (Srch : Finset W.Being) (s : C.State) : ℝ :=
  ∑ b ∈ Srch, if C.bad s b then (1 : ℝ) else 0

theorem badCount_nonneg (Srch : Finset W.Being) (s : C.State) : 0 ≤ badCount C Srch s :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num

open Classical in

theorem sum_badCount (Srch : Finset W.Being) :
    ∑ s ∈ C.states, C.prob s * badCount C Srch s = ∑ b ∈ Srch, Contract.pBad C b := by
  unfold badCount Contract.pBad
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

structure RateLaws (C : Contract W) (G : Finset W.Being) (law : ℝ → C.Law) (own : W.Being → ℝ → ℝ)
    (rev : ℝ → ℝ) (sh : W.Being → ℝ) : Prop where
  inside : ∀ τ s b, b ∈ G → C.welfare (law τ) s b = own b τ + sh b * rev τ
  outside : ∀ τ τ' s b, b ∉ G → C.welfare (law τ) s b = C.welfare (law τ') s b
  sh_nonneg : ∀ b ∈ G, 0 ≤ sh b

theorem Justified.not_past_peak [Nonempty C.State] {G : Finset W.Being} {law : ℝ → C.Law}
    {own : W.Being → ℝ → ℝ} {rev : ℝ → ℝ} {sh : W.Being → ℝ} (P : RateLaws C G law own rev sh) {τ τ' : ℝ}
    (hfeas : law τ' ∈ C.feasible) (hrev : rev τ ≤ rev τ') (hown : ∀ b ∈ G, own b τ ≤ own b τ')
    (hstrict : ∃ b ∈ G, own b τ < own b τ') : ¬ C.Justified (law τ) := by
  obtain ⟨b₀, hb₀, hlt⟩ := hstrict
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine not_justified_of_better hfeas (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [P.inside τ s b hb, P.inside τ' s b hb]
      nlinarith [hown b hb, mul_le_mul_of_nonneg_left hrev (P.sh_nonneg b hb)]
    · exact le_of_eq (P.outside τ τ' s b hb)
  · rw [P.inside τ s₀ b₀ hb₀, P.inside τ' s₀ b₀ hb₀]
    nlinarith [mul_le_mul_of_nonneg_left hrev (P.sh_nonneg b₀ hb₀)]

end Contract

section ByCap

variable {W : World} {C : Contract W}

structure ByCapacity (C : Contract W) (cap : W.Being → ℝ) (w : ℝ → ℝ) : Prop where
  mono : Monotone w
  standing_eq : ∀ b, C.standing (W.lineage b) = w (cap b)

variable {cap : W.Being → ℝ} {w : ℝ → ℝ}

theorem ByCapacity.standing_eq_of_cap (hK : ByCapacity C cap w) {b b' : W.Being} (h : cap b = cap b') :
    C.standing (W.lineage b) = C.standing (W.lineage b') := by
  rw [hK.standing_eq, hK.standing_eq, h]

theorem ByCapacity.chance_eq (hK : ByCapacity C cap w) {b b' : W.Being} (h : cap b = cap b')
    (hk : copies b = copies b') : C.chance b = C.chance b' := by
  have e1 := Contract.copies_mul_chance (C := C) b
  have e2 := Contract.copies_mul_chance (C := C) b'
  have hpos : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [hK.standing_eq_of_cap h, ← e2, ← hk] at e1
  exact mul_left_cancel₀ hpos.ne' e1

theorem ByCapacity.exact_eq (hK : ByCapacity C cap w) {ω : W.Being → ℝ} (hω : ∀ b, 0 ≤ ω b)
    (hE : Contract.ExactRule C ω) {b b' : W.Being} (h : cap b = cap b') (hk : copies b = copies b') : ω b = ω b' := by
  have e := (Contract.exact_iff ω hω).1 hE b b'
  rw [hK.chance_eq h hk] at e
  exact mul_right_cancel₀ (C.chance_pos b').ne' e

theorem ByCapacity.standing_lt_iff (hK : ByCapacity C cap w) (hw : StrictMono w) {b b' : W.Being} :
    C.standing (W.lineage b) < C.standing (W.lineage b') ↔ cap b < cap b' := by
  rw [hK.standing_eq, hK.standing_eq]
  exact hw.lt_iff_lt

theorem ByCapacity.core_person_cap (hK : ByCapacity C cap w) (hw : StrictMono w) {h b : W.Being} (hh : W.kind h = .human)
    (hb : W.kind b ≠ .animal) : cap b = cap h := by
  have e := C.persons_equal b h hb (by rw [hh]; decide)
  rw [hK.standing_eq, hK.standing_eq] at e
  exact hw.injective e

theorem ByCapacity.core_animal_cap (hK : ByCapacity C cap w) (hw : StrictMono w) {h a : W.Being} (hh : W.kind h = .human)
    (ha : W.kind a = .animal) : cap a ≤ cap h := by
  have e := C.animal_lower a h ha hh
  rwa [hK.standing_eq, hK.standing_eq, hw.le_iff_le] at e

theorem World.not_animal_of_not_body {b : W.Being} (hb : W.substrate b ≠ .body) : W.kind b ≠ .animal := by
  intro ha
  have hl := W.lives b
  rw [ha] at hl
  exact hb hl

theorem ByCapacity.core_low_cap_animal (hK : ByCapacity C cap w) (hw : StrictMono w) {h b : W.Being}
    (hh : W.kind h = .human) (hlow : cap b < cap h) :
    W.kind b = .animal ∧ W.substrate b = .body ∧ ¬ W.party b := by
  have ha : W.kind b = .animal := by
    by_contra hb
    exact absurd (ByCapacity.core_person_cap hK hw hh hb) hlow.ne
  refine ⟨ha, ?_, W.animal_not_party b ha⟩
  by_contra hs
  exact World.not_animal_of_not_body hs ha

end ByCap

structure Weighting (W : World) where
  c : W.Being → ℝ
  σ : W.Lineage → ℝ
  pos : ∀ b, 0 < c b
  split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L
  cop : ∀ b b', W.lineage b = W.lineage b' → c b = c b'
  pers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b')
  low : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b')

namespace Weighting

open Contract (ruleGain not_superior_of_ruleGain superior_iff_ruleGain)

variable {W : World}

def weigh (ω : Weighting W) (C : Contract W) : Contract W :=
  Contract.reweigh C ω.c ω.σ ω.pos ω.split ω.cop ω.pers ω.low

def ofContract (C : Contract W) : Weighting W :=
  ⟨C.chance, C.standing, C.chance_pos, C.standing_split, C.copies_equal, C.persons_equal, C.animal_lower⟩

theorem on_ofContract (C : Contract W) : (Weighting.ofContract C).weigh C = C := rfl

theorem robust (P : Contract W → Prop) (hP : ∀ C, P C) (ω : Weighting W) (C : Contract W) : P (ω.weigh C) :=
  hP _

variable {C : Contract W}

theorem paretoBetter_on (ω : Weighting W) (l' l : C.Law) : (ω.weigh C).ParetoBetter l' l ↔ C.ParetoBetter l' l :=
  Iff.rfl

theorem efficient_on (ω : Weighting W) (l : C.Law) : (ω.weigh C).Efficient l ↔ C.Efficient l := Iff.rfl

theorem protectsExAnte_on (ω : Weighting W) (l : C.Law) :
    Contract.ProtectsExAnte (ω.weigh C) l ↔ Contract.ProtectsExAnte C l := Iff.rfl

theorem floor_on (ω : Weighting W) (t : ℝ) (l : C.Law) : Contract.Floor (ω.weigh C) t l ↔ Contract.Floor C t l :=
  Iff.rfl

theorem not_justified_on_of_better (ω : Weighting W) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    ¬ (ω.weigh C).Justified l :=
  Contract.not_justified_of_better (C := ω.weigh C) hl' hle hlt

theorem not_superior_on_of_floor (ω : Weighting W) {l l' : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare l s b)
    (hlow : ∃ s b, C.welfare l' s b < t) : ¬ (ω.weigh C).Superior l' l :=
  Contract.not_superior_of_floor (C := ω.weigh C) hfl hlow

theorem superior_on_mono {ω ω' : Weighting W} {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b) {κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ s, ∀ b ∈ S, (ω'.c b - κ * ω.c b) * (C.welfare l s b - C.welfare l' s b) ≤ 0)
    (h : (ω.weigh C).Superior l' l) : (ω'.weigh C).Superior l' l := by
  rw [superior_iff_ruleGain (C := ω.weigh C) S hS hR hloss] at h
  rw [superior_iff_ruleGain (C := ω'.weigh C) S hS hR hloss]
  have key : ruleGain C ω'.c S l l' ≤ κ * ruleGain C ω.c S l l' := by
    unfold ruleGain
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have := mul_le_mul_of_nonneg_left (hw s b hb) (C.prob_pos s).le
    nlinarith [this]
  have h' : ruleGain C ω.c S l l' ≤ 0 := h
  show ruleGain C ω'.c S l l' ≤ 0
  nlinarith [key, h']

theorem superior_on_of_raise {ω ω' : Weighting W} {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) {m : ℝ} (hR : Contract.Regressive C l l' m)
    (hloss : ∃ s b, C.welfare l s b < C.welfare l' s b)
    (hlose : ∀ s, ∀ b ∈ S, C.welfare l s b < C.welfare l' s b → ω.c b ≤ ω'.c b)
    (hgain : ∀ s, ∀ b ∈ S, C.welfare l' s b < C.welfare l s b → ω'.c b ≤ ω.c b)
    (h : (ω.weigh C).Superior l' l) : (ω'.weigh C).Superior l' l := by
  refine superior_on_mono S hS hR hloss one_pos (fun s b hb => ?_) h
  rcases lt_trichotomy (C.welfare l s b) (C.welfare l' s b) with h1 | h1 | h1
  · have := hlose s b hb h1
    nlinarith
  · simp [h1]
  · have := hgain s b hb h1
    nlinarith

noncomputable def factor (ε : ℝ) (b : W.Being) : ℝ := if W.kind b = .animal then ε else 1

theorem standing_pos (C : Contract W) (b : W.Being) : 0 < C.standing (W.lineage b) := by
  rw [← Contract.copies_mul_chance (C := C) b]
  exact mul_pos (by exact_mod_cast copies_pos b) (C.chance_pos b)

theorem sum_lineage_factor (C : Contract W) (ε : ℝ) (b : W.Being) :
    ∑ x ∈ (W.finite_lineage (W.lineage b)).toFinset, factor ε x * C.chance x =
      factor ε b * C.standing (W.lineage b) := by
  rw [← C.standing_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : W.lineage x = W.lineage b := (Set.Finite.mem_toFinset _).1 hx
  unfold factor
  rw [W.lineage_kind x b hx']

noncomputable def scaleAnimals (C : Contract W) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) : Weighting W where
  c b := factor ε b * C.chance b
  σ L := ∑ x ∈ (W.finite_lineage L).toFinset, factor ε x * C.chance x
  pos b := mul_pos (by unfold factor; split_ifs <;> linarith) (C.chance_pos b)
  split _ := rfl
  cop b b' h := by
    show factor ε b * C.chance b = factor ε b' * C.chance b'
    unfold factor
    rw [W.lineage_kind b b' h, C.copies_equal b b' h]
  pers b b' hb hb' := by
    show ∑ x ∈ (W.finite_lineage (W.lineage b)).toFinset, factor ε x * C.chance x =
      ∑ x ∈ (W.finite_lineage (W.lineage b')).toFinset, factor ε x * C.chance x
    rw [sum_lineage_factor, sum_lineage_factor]
    unfold factor
    rw [ite_eq_right hb, ite_eq_right hb', C.persons_equal b b' hb hb']
  low b b' hb hb' := by
    show ∑ x ∈ (W.finite_lineage (W.lineage b)).toFinset, factor ε x * C.chance x ≤
      ∑ x ∈ (W.finite_lineage (W.lineage b')).toFinset, factor ε x * C.chance x
    have hb'' : W.kind b' ≠ .animal := by rw [hb']; decide
    rw [sum_lineage_factor, sum_lineage_factor]
    unfold factor
    rw [ite_eq_left hb, ite_eq_right hb'', one_mul]
    have h1 := C.animal_lower b b' hb hb'
    have h2 := standing_pos C b
    nlinarith [mul_le_mul_of_nonneg_right hε1 h2.le]

theorem ruleGain_scale (C : Contract W) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (S : Finset W.Being) (l l' : C.Law) :
    ruleGain ((scaleAnimals C ε hε0 hε1).weigh C) ((scaleAnimals C ε hε0 hε1).weigh C).chance S l l' =
      ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' +
        ε * ruleGain C C.chance (S.filter fun b => W.kind b = .animal) l l' := by
  show ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * (factor ε b * C.chance b) * (C.welfare l s b - C.welfare l' s b) = _
  unfold ruleGain
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (fun b => W.kind b = .animal), Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_filter] at hb
    simp only [factor, ite_eq_right hb.2]
    ring
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_filter] at hb
    simp only [factor, ite_eq_left hb.2]
    ring

theorem pos_add_share {P A : ℝ} (hP : 0 < P) : 0 < P + P / (P + |A|) * A := by
  have hden : 0 < P + |A| := add_pos_of_pos_of_nonneg hP (abs_nonneg A)
  have hε0 : 0 < P / (P + |A|) := div_pos hP hden
  have hden' : P + |A| ≠ 0 := hden.ne'
  have h1 : P / (P + |A|) * (P + |A|) = P := by field_simp
  have h2 : P / (P + |A|) * (-|A|) ≤ P / (P + |A|) * A := mul_le_mul_of_nonneg_left (neg_abs_le A) hε0.le
  have h3 : 0 < P / (P + |A|) * P := mul_pos hε0 hP
  nlinarith [h1, h2, h3]

theorem weighting_decides {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b)
    (hpers : ∀ s, ∀ b ∈ S, W.kind b ≠ .animal → C.welfare l' s b ≤ C.welfare l s b)
    (hgain : ∃ s, ∃ b ∈ S, W.kind b ≠ .animal ∧ C.welfare l' s b < C.welfare l s b) :
    ∃ ω : Weighting W, ¬ (ω.weigh C).Superior l' l := by
  have hP : 0 < ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' := by
    obtain ⟨s₀, b₀, hb₀S, hb₀, hlt⟩ := hgain
    unfold ruleGain
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b hb => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · rw [Finset.mem_filter] at hb
      exact mul_nonneg (Contract.weight_pos s b).le (sub_nonneg.2 (hpers s b hb.1 hb.2))
    · refine Finset.sum_pos' (fun b hb => ?_) ⟨b₀, Finset.mem_filter.2 ⟨hb₀S, hb₀⟩, ?_⟩
      · rw [Finset.mem_filter] at hb
        exact mul_nonneg (Contract.weight_pos s₀ b).le (sub_nonneg.2 (hpers s₀ b hb.1 hb.2))
      · exact mul_pos (Contract.weight_pos s₀ b₀) (sub_pos.2 hlt)
  have key : ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1),
      ruleGain ((scaleAnimals C ε h0 h1).weigh C) ((scaleAnimals C ε h0 h1).weigh C).chance S l l' =
        ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' +
          ε * ruleGain C C.chance (S.filter fun b => W.kind b = .animal) l l' :=
    fun ε h0 h1 => ruleGain_scale C ε h0 h1 S l l'
  obtain ⟨P, hPe⟩ : ∃ P, ruleGain C C.chance (S.filter fun b => ¬ W.kind b = .animal) l l' = P := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A, ruleGain C C.chance (S.filter fun b => W.kind b = .animal) l l' = A := ⟨_, rfl⟩
  rw [hPe] at hP
  simp only [hPe, hAe] at key
  have hden : 0 < P + |A| := add_pos_of_pos_of_nonneg hP (abs_nonneg A)
  have hε0 : 0 < P / (P + |A|) := div_pos hP hden
  have hε1 : P / (P + |A|) ≤ 1 := by
    rw [div_le_iff₀ hden]
    linarith [abs_nonneg A]
  refine ⟨scaleAnimals C (P / (P + |A|)) hε0 hε1, ?_⟩
  refine not_superior_of_ruleGain (C := (scaleAnimals C (P / (P + |A|)) hε0 hε1).weigh C) S hS ?_
  rw [key]
  exact pos_add_share hP

end Weighting

structure HiddenAbility {W : World} (C : Contract W) (G : Finset W.Being) {Θ A : Type*} (ty : W.Being → Θ)
    (u : Θ → A → ℝ) (Adm : Set A) (alloc : C.Law → A) : Prop where
  inside : ∀ l s b, b ∈ G → C.welfare l s b = u (ty b) (alloc l)
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ a ∈ Adm, ∃ l ∈ C.feasible, alloc l = a

namespace HiddenAbility

variable {W : World} {C : Contract W} {G : Finset W.Being} {Θ A : Type*} {ty : W.Being → Θ} {u : Θ → A → ℝ}
  {Adm : Set A} {alloc : C.Law → A}

theorem not_justified [Nonempty C.State] (P : HiddenAbility C G ty u Adm alloc) {l : C.Law} {a : A}
    (ha : a ∈ Adm) (hle : ∀ b ∈ G, u (ty b) (alloc l) ≤ u (ty b) a)
    (hlt : ∃ b ∈ G, u (ty b) (alloc l) < u (ty b) a) : ¬ C.Justified l := by
  obtain ⟨l', hl', rfl⟩ := P.rich a ha
  obtain ⟨b₀, hb₀, h₀⟩ := hlt
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine Contract.not_justified_of_better hl' (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · by_cases hb : b ∈ G
    · rw [P.inside l s b hb, P.inside l' s b hb]
      exact hle b hb
    · exact le_of_eq (P.outside l l' s b hb)
  · rw [P.inside l s₀ b₀ hb₀, P.inside l' s₀ b₀ hb₀]
    exact h₀

theorem welfare_eq_of_alloc (P : HiddenAbility C G ty u Adm alloc) {l l' : C.Law} (h : alloc l = alloc l')
    (s : C.State) (b : W.Being) : C.welfare l s b = C.welfare l' s b := by
  by_cases hb : b ∈ G
  · rw [P.inside l s b hb, P.inside l' s b hb, h]
  · exact P.outside l l' s b hb

theorem mono (P : HiddenAbility C G ty u Adm alloc) {Adm' : Set A} (h : Adm' ⊆ Adm) :
    HiddenAbility C G ty u Adm' alloc :=
  ⟨P.inside, P.outside, fun a ha => P.rich a (h ha)⟩

end HiddenAbility

end Lex

namespace Lex

open Filter

theorem sum_erase_univ {α : Type*} [Fintype α] (inst : DecidableEq α) (a : α) (f : α → ℝ) :
    ∑ x ∈ @Finset.erase α inst Finset.univ a, f x = ∑ x, f x - f a := by
  let _inst := inst
  exact Finset.sum_erase_eq_sub (Finset.mem_univ a)

open Classical in

theorem threshold_optimal {ι : Type*} (U S : Finset ι) (hS : S ⊆ U) (f : ι → ℝ) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i := by
  calc ∑ i ∈ S, f i ≤ ∑ i ∈ S, max (f i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ U, max (f i) 0 := Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ => le_max_right _ _
    _ = ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact max_eq_left h
      · exact max_eq_right (le_of_lt (not_le.1 h))

namespace Aggregate

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def summation (x : ι → ℝ) : ℝ := ∑ i, x i

noncomputable def weakest (x : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

noncomputable def bestShot (x : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem weakest_le (x : ι → ℝ) (i : ι) : weakest x ≤ x i := Finset.inf'_le _ (Finset.mem_univ i)

theorem le_weakest {x : ι → ℝ} {a : ℝ} (h : ∀ i, a ≤ x i) : a ≤ weakest x :=
  Finset.le_inf' _ _ fun i _ => h i

theorem le_bestShot (x : ι → ℝ) (i : ι) : x i ≤ bestShot x := Finset.le_sup' _ (Finset.mem_univ i)

theorem bestShot_le {x : ι → ℝ} {a : ℝ} (h : ∀ i, x i ≤ a) : bestShot x ≤ a :=
  Finset.sup'_le _ _ fun i _ => h i

theorem weakest_le_bestShot (x : ι → ℝ) : weakest x ≤ bestShot x :=
  (weakest_le x (Classical.arbitrary ι)).trans (le_bestShot x _)

theorem bestShot_le_summation {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) : bestShot x ≤ summation x :=
  bestShot_le fun i => Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

end Aggregate

noncomputable def countermeasure (π v : ℝ) : ℝ := v / π

theorem countermeasure_mul {π v : ℝ} (hπ : 0 < π) : π * countermeasure π v = v := by
  unfold countermeasure; field_simp

theorem countermeasure_breach {π h k : ℝ} (hπ : 0 < π) :
    (∀ g, 0 < g - π * k ↔ h < g) ↔ k = countermeasure π h := by
  unfold countermeasure
  constructor
  · intro H
    have e : π * k = h := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (H ((π * k + h) / 2)).1 (by linarith)
        linarith
      · have := (H ((π * k + h) / 2)).2 (by linarith)
        linarith
    rw [← e]; field_simp
  · rintro rfl g
    have : π * (h / π) = h := by field_simp
    rw [this]
    exact sub_pos

theorem countermeasure_conduct {π g k : ℝ} (hπ : 0 < π) :
    (1 - π) * g - π * k ≤ 0 ↔ countermeasure π ((1 - π) * g) ≤ k := by
  unfold countermeasure
  rw [div_le_iff₀ hπ]
  constructor <;> intro h <;> linarith

theorem zero_chance_undeters {g S : ℝ} (hg : 0 < g) : (0 : ℝ) * S < g := by
  rw [zero_mul]; exact hg

theorem zero_chance_pays {g k : ℝ} (hg : 0 < g) : 0 < (1 - 0) * g - 0 * k := by
  rw [sub_zero, one_mul, zero_mul, sub_zero]; exact hg

namespace Contract

variable {W : World} {C : Contract W}

theorem expect_mono {l l' : C.Law} {c : W.Being} (h : ∀ s, C.welfare l s c ≤ C.welfare l' s c) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : C.expect φ l c ≤ C.expect φ l' c :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (C.prob_pos s).le

structure Harms (C : Contract W) (k t : W.Being) (l l' : C.Law) : Prop where
  le : ∀ s, C.welfare l s t ≤ C.welfare l' s t
  lt_of_bad : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t
  others : ∀ s c, c ≠ t → C.welfare l s c ≤ C.welfare l' s c

theorem Harms.superior {k t : W.Being} {l l' : C.Law} (h : Harms C k t l l') (hk : W.actor k) :
    C.Superior l' l :=
  superior_of_bad_harm hk h.le h.lt_of_bad fun _ hφ c hc => expect_mono (fun s => h.others s c hc) hφ

theorem Harms.not_justified {k t : W.Being} {l l' : C.Law} (h : Harms C k t l l') (hk : W.actor k)
    (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (h.superior hk)

theorem Harms.toHarmInBadHands {k t : W.Being} {l l' : C.Law} (h : Harms C k t l l') (hk : W.actor k) :
    HarmInBadHands C l l' k t :=
  ⟨hk, h.le, h.lt_of_bad, h.others⟩

theorem HarmInBadHands.toHarms {l l' : C.Law} {k t : W.Being} (h : HarmInBadHands C l l' k t) :
    Harms C k t l l' :=
  ⟨h.victim_le, h.victim_lt, h.others_le⟩

theorem nets_of_finite {lE lV : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare lE s b = C.welfare lV s b)
    (hsum : ∀ s, ∑ b ∈ S, C.chance b * (C.welfare lE s b - C.welfare lV s b) ≤ 0) :
    ∀ᶠ T in atTop, Contract.netGain C lE lV T ≤ 0 := by
  filter_upwards [Contract.eventually_value_sub S hS id] with T hT
  rw [← Contract.value_id_sub, hT]
  unfold Contract.delta
  refine Finset.sum_nonpos fun s _ => ?_
  have h := mul_le_mul_of_nonneg_left (hsum s) (C.prob_pos s).le
  rw [mul_zero, Finset.mul_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) h
  simp only [id]
  ring

open Classical in

theorem mean_split {l : C.Law} {b e : W.Being} {x y : ℝ} (hc : ∀ s, C.bad s e → C.welfare l s b = x)
    (hh : ∀ s, ¬ C.bad s e → C.welfare l s b = y) :
    ∑ s ∈ C.states, C.prob s * C.welfare l s b =
      Contract.pBad C e * x + (∑ s ∈ C.states, C.prob s - Contract.pBad C e) * y := by
  have hw : ∀ s, C.welfare l s b = if C.bad s e then x else y := fun s => by
    split_ifs with hs
    · exact hc s hs
    · exact hh s hs
  simp_rw [hw]
  exact sum_ite_bad e x y

theorem chanceOf_bad (o : W.Being) : chanceOf C (C.bad · o) = Contract.pBad C o := rfl

theorem lot_two {σ : Type*} (S : Finset σ) (π : σ → ℝ) (φ : ℝ → ℝ) (E : σ → Prop) [DecidablePred E] (a b : ℝ) :
    lot S π φ (fun s => if E s then b else a) =
      (∑ s ∈ S, π s - ∑ s ∈ S with E s, π s) * φ a + (∑ s ∈ S with E s, π s) * φ b := by
  unfold lot
  have h1 := Finset.sum_filter_add_sum_filter_not S E (fun s => π s * φ (if E s then b else a))
  have h2 := Finset.sum_filter_add_sum_filter_not S E π
  have e1 : ∑ s ∈ S with E s, π s * φ (if E s then b else a) = (∑ s ∈ S with E s, π s) * φ b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_left (Finset.mem_filter.1 hs).2]
  have e2 : ∑ s ∈ S with ¬ E s, π s * φ (if E s then b else a) = (∑ s ∈ S with ¬ E s, π s) * φ a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [ite_eq_right (Finset.mem_filter.1 hs).2]
  rw [← h1, e1, e2, show ∑ s ∈ S with ¬ E s, π s = ∑ s ∈ S, π s - ∑ s ∈ S with E s, π s by linarith]
  ring

theorem eventually_value_sub_single {l l' : C.Law} {i : W.Being}
    (hout : ∀ s b, b ≠ i → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ l - C.value T φ l' =
      C.chance i * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s i) - φ (C.welfare l' s i)) := by
  refine (eventually_value_sub {i} (fun s b hb => hout s b (by simpa using hb)) φ).mono fun T hT => ?_
  rw [hT, delta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_singleton]
  ring

theorem superior_of_trust [Nonempty C.State] [DecidableEq W.Being] {P L : Finset W.Being} (hdisj : Disjoint P L) (hP : P.Nonempty)
    (hL : L.Nonempty) {lp lt : C.Law} {w0 x R : ℝ} (hR : 0 < R) (hch : ∀ b ∈ P ∪ L, C.chance b = w0)
    (hp : ∀ s b, b ∈ P → C.welfare lp s b = x + R / P.card) (hl : ∀ s b, b ∈ L → C.welfare lp s b = x)
    (ht : ∀ s b, b ∈ P ∪ L → C.welfare lt s b = x + R / (P ∪ L).card)
    (hout : ∀ s b, b ∉ P ∪ L → C.welfare lp s b = C.welfare lt s b) : C.Superior lt lp := by
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hGc : (0 : ℝ) < (P ∪ L).card := by exact_mod_cast (hP.mono Finset.subset_union_left).card_pos
  have hcard : ((P ∪ L).card : ℝ) = P.card + L.card := by
    rw [Finset.card_union_of_disjoint hdisj]; push_cast; ring
  have hPc' : (P.card : ℝ) ≠ 0 := hPc.ne'
  have hGc' : (P.card : ℝ) + L.card ≠ 0 := by rw [← hcard]; exact hGc.ne'
  refine superior_of_equalize hch (m := fun _ => x + R / (P ∪ L).card) (fun s b hb => ht s b hb)
    (fun s => ?_) hout ?_
  · show ∑ b ∈ P ∪ L, C.welfare lp s b ≤ ((P ∪ L).card : ℝ) * (x + R / (P ∪ L).card)
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl fun b hb => hp s b hb,
      Finset.sum_congr rfl fun b hb => hl s b hb, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply le_of_eq
    rw [hcard]
    field_simp
    ring
  · obtain ⟨s₀⟩ := ‹Nonempty C.State›
    obtain ⟨b, hb⟩ := hL
    refine ⟨s₀, b, Finset.mem_union_right _ hb, ?_⟩
    show C.welfare lp s₀ b < x + R / (P ∪ L).card
    rw [hl s₀ b hb]
    have : 0 < R / (P ∪ L).card := div_pos hR hGc
    linarith

theorem superior_of_floorWhere {P : W.Being → Prop} [DecidablePred P] {l l' : C.Law} {t : ℝ}
    (hout : ∀ s b, ¬ P b → C.welfare l' s b = C.welfare l s b) (hfl : ∀ s b, P b → t ≤ C.welfare l' s b)
    (hsh : ∀ᶠ T in atTop,
      ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (C.welfare l s b - t) < 0) :
    C.Superior l' l := by
  have split : ∀ (φ : ℝ → ℝ) T, C.value T φ l' - C.value T φ l = ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P,
      C.prob s * C.chance b * (φ (C.welfare l' s b) - φ (C.welfare l s b)) := by
    intro φ T
    unfold Contract.value
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · ring
    · rw [hout s b hb]
      ring
  have bound : ∀ (φ : ℝ → ℝ) (k : ℝ), Chooser φ → 0 ≤ k → (∀ y, φ y ≤ φ t + k * (y - t)) → ∀ T,
      -k * ∑ s ∈ C.states, ∑ b ∈ (W.upto T).filter P, C.prob s * C.chance b * (C.welfare l s b - t) ≤
        C.value T φ l' - C.value T φ l := by
    intro φ k hφ hk0 hk T
    rw [split, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hP := (Finset.mem_filter.1 hb).2
    have h1 := hφ.1 (hfl s b hP)
    have h2 := hk (C.welfare l s b)
    have hw := (Contract.weight_pos s b).le
    have : -k * (C.welfare l s b - t) ≤ φ (C.welfare l' s b) - φ (C.welfare l s b) := by linarith
    have := mul_le_mul_of_nonneg_left this hw
    linarith
  refine ⟨hsh.mono fun T hT φ hφ => ?_, id, chooser_id, ?_⟩
  · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
    have := bound φ k hφ hk0 hk T
    nlinarith
  · refine hsh.mono fun T hT => ?_
    have := bound id 1 chooser_id zero_le_one (fun y => by simp) T
    linarith

theorem incr_anti_add {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {u v g : ℝ} (huv : u ≤ v) (hg : 0 ≤ g) :
    φ (v + g) - φ v ≤ φ (u + g) - φ u := by
  rcases hg.eq_or_lt with rfl | hg
  · simp
  have hD : 0 < v + g - u := by linarith
  have hD' : v + g - u ≠ 0 := hD.ne'
  have hθ0 : 0 ≤ g / (v + g - u) := div_nonneg hg.le hD.le
  have hθ1 : g / (v + g - u) ≤ 1 := by rw [div_le_one hD]; linarith
  have k1 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + g)) (sub_nonneg.2 hθ1) hθ0 (by ring)
  have k2 := hφ.2 (Set.mem_univ u) (Set.mem_univ (v + g)) hθ0 (sub_nonneg.2 hθ1) (by ring)
  simp only [smul_eq_mul] at k1 k2
  have e1 : (1 - g / (v + g - u)) * u + g / (v + g - u) * (v + g) = u + g := by field_simp; ring
  have e2 : g / (v + g - u) * u + (1 - g / (v + g - u)) * (v + g) = v := by field_simp; ring
  rw [e1] at k1
  rw [e2] at k2
  linarith

theorem lossy_transfer_le {φ : ℝ → ℝ} (hφ : Chooser φ) {y z d g : ℝ} (hg : 0 ≤ g) (hgd : g ≤ d)
    (hyz : z - d ≤ y) : φ (z - d) + φ (y + g) ≤ φ z + φ y :=
  Chooser.two_point_spread hφ (by linarith) hyz (by linarith)

structure SocialCost (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ) (x y : ℝ) : Prop where
  total_l : ∀ s, total C G l s = κ s - x
  total_l' : ∀ s, total C G l' s = κ s - y
  out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b

theorem SocialCost.not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hT : Transfers C G) (hf : l' ∈ C.feasible) (hxy : y < x) :
    ¬ C.Justified l :=
  not_justified_of_surplus (hT.redistributable hf) h.out (x := -x) (y := -y)
    (fun s => by rw [h.total_l s]; ring) (fun s => by rw [h.total_l' s]; ring) (neg_lt_neg hxy)

theorem SocialCost.toWaste [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hxy : y < x) : Waste C G l l' := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨h.out, fun s => by rw [h.total_l, h.total_l']; linarith, ⟨s₀, by rw [h.total_l, h.total_l']; linarith⟩⟩

theorem Surplus.toWaste [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law} {x y : ℝ}
    (hx : Surplus C G k0 l x) (hy : Surplus C G k0 l' y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) : Waste C G l l' := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact ⟨hout, fun s => by rw [hx s, hy s]; linarith, ⟨s₀, by rw [hx s₀, hy s₀]; linarith⟩⟩

theorem costlier_not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ}
    {x y : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s - x) (hlc : ∀ s, total C G l' s = κ s - y) (hxy : y < x) :
    ¬ C.Justified l :=
  not_justified_of_surplus (hT l' hl') hout (fun s => by rw [hl s]; ring) (fun s => by rw [hlc s]; ring)
    (neg_lt_neg hxy)

structure Tenancy (C : Contract W) (lA lN : C.Law) (host b : W.Being) : Prop where
  ne : host ≠ b
  hosted_le : ∀ s, C.welfare lA s b ≤ C.welfare lN s b
  hosted_lt : ∃ s, C.welfare lA s b < C.welfare lN s b
  host_le : ∀ s, C.welfare lA s host ≤ C.welfare lN s host
  others_le : ∀ s c, c ≠ b → c ≠ host → C.welfare lA s c ≤ C.welfare lN s c

theorem Tenancy.paretoBetter {lA lN : C.Law} {host b : W.Being} (h : Tenancy C lA lN host b) :
    C.ParetoBetter lN lA := by
  refine ⟨fun s c => ?_, ?_⟩
  · by_cases hcb : c = b
    · subst hcb
      exact h.hosted_le s
    · by_cases hch : c = host
      · subst hch
        exact h.host_le s
      · exact h.others_le s c hcb hch
  · obtain ⟨s, hs⟩ := h.hosted_lt
    exact ⟨s, b, hs⟩

theorem Tenancy.not_justified {lA lN : C.Law} {host b : W.Being} (h : Tenancy C lA lN host b)
    (hf : lN ∈ C.feasible) : ¬ C.Justified lA :=
  fun hj => hj.efficient ⟨lN, hf, h.paretoBetter⟩

structure Spares (C : Contract W) (l l' : C.Law) (d : C.State → W.Being → ℝ) : Prop where
  less : ∀ s b, C.welfare l s b = C.welfare l' s b - d s b
  nonneg : ∀ s b, 0 ≤ d s b
  somewhere : ∃ s b, 0 < d s b

namespace Spares

variable {l l' : C.Law} {d : C.State → W.Being → ℝ}

theorem paretoBetter (h : Spares C l l' d) : C.ParetoBetter l' l := by
  refine ⟨fun s b => by rw [h.less]; linarith [h.nonneg s b], ?_⟩
  obtain ⟨s, b, hd⟩ := h.somewhere
  exact ⟨s, b, by rw [h.less]; linarith⟩

theorem superior (h : Spares C l l' d) : C.Superior l' l :=
  superior_of_paretoBetter h.paretoBetter

theorem not_justified (h : Spares C l l' d) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' h.superior
end Spares

def Continues (C : Contract W) : Prop :=
  Filter.Tendsto (fun T => ∑ b ∈ W.upto T, C.chance b) Filter.atTop Filter.atTop

section Exceptions

open Classical

structure Exception (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (abuse : ℝ)
    (honest : C.State → ℝ) : Prop where
  official : W.actor o
  outside : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b
  bad_net : ∀ s, C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = - abuse
  good_net : ∀ s, ¬ C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = honest s

noncomputable def honestTotal (C : Contract W) (o : W.Being) (honest : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * honest s

theorem Exception.netGain_eq {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) :
    ∀ᶠ T in atTop, Contract.netGain C lS lR T = honestTotal C o hon - Contract.pBad C o * A := by
  refine (netGain_eq_group G hE.outside).mono fun T hT => ?_
  rw [hT, ← Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o)]
  have h1 : ∑ s ∈ C.states.filter (fun s => C.bad s o),
      C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = - (Contract.pBad C o * A) := by
    rw [Finset.sum_congr rfl fun s hs => by rw [hE.bad_net s (Finset.mem_filter.1 hs).2]]
    rw [← Finset.sum_mul]
    unfold Contract.pBad
    ring
  have h2 : ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o),
      C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) = honestTotal C o hon :=
    Finset.sum_congr rfl fun s hs => by rw [hE.good_net s (Finset.mem_filter.1 hs).2]
  rw [h1, h2]
  ring

theorem Exception.util_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) :
    (∀ᶠ T in atTop, C.value T id lS < C.value T id lR) ↔ honestTotal C o hon < Contract.pBad C o * A := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hE.netGain_eq).exists
    have := Contract.value_id_sub (C := C) lS lR T
    linarith
  · intro h
    exact hE.netGain_eq.mono fun T hT => by
      have := Contract.value_id_sub (C := C) lS lR T
      linarith

theorem Exception.rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi) (hlh : lo < hi)
    (hlt : honestTotal C o hon < Contract.pBad C o * A) : C.Superior lR lS :=
  superior_of_banded hB hlh (hE.netGain_eq.mono fun T hT => by rw [hT]; linarith)

theorem Exception.not_justified {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Exception C lS lR o G A hon) (hR : lR ∈ C.feasible) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) (hlt : honestTotal C o hon < Contract.pBad C o * A) : ¬ C.Justified lS :=
  fun hj => hj.2 lR hR (hE.rule_superior hB hlh hlt)

theorem honestTotal_le {o : W.Being} {hon : C.State → ℝ} {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) :
    honestTotal C o hon ≤ (Contract.mass C - Contract.pBad C o) * h := by
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
  have hg : ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o), C.prob s = Contract.mass C - Contract.pBad C o := by
    unfold Contract.mass Contract.pBad
    linarith
  unfold honestTotal
  rw [← hg, Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (hh s (Finset.mem_filter.1 hs).2) (C.prob_pos s).le

theorem above_bound {M p h A : ℝ} (hm : 0 < M) (hA : 0 < A) (h0 : 0 ≤ h) (hp : h / (h + A) < p / M) :
    (M - p) * h < p * A := by
  have h1 := (Chooser.two_error_lt_iff (A := h) (B := A) (q := p / M) (by linarith)).2 hp
  have h2 := mul_lt_mul_of_pos_left h1 hm
  have e1 : M * ((1 - p / M) * h) = (M - p) * h := by field_simp
  have e2 : M * (p / M * A) = p * A := by field_simp
  rw [e1, e2] at h2
  exact h2

theorem Exception.rule_superior_above_bound {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) (h0 : 0 ≤ h) (hA : 0 < A)
    (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  hE.rule_superior hB hlh ((honestTotal_le hh).trans_lt
    (above_bound (mass_pos_of_actor hE.official) hA h0 hp))

theorem Exception.rule_superior_of_useless {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Banded C lS lR lo hi)
    (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) : C.Superior lR lS := by
  refine hE.rule_superior hB hlh ?_
  have h1 := honestTotal_le hh
  have h2 := Contract.pBad_pos (C := C) hE.official
  nlinarith

theorem bound_lt_half_iff {h A : ℝ} (h0 : 0 ≤ h) (hA : 0 < A) : h / (h + A) < 1 / 2 ↔ h < A :=
  Chooser.ratio_lt_half_iff (by linarith)

theorem half_le_bound_iff {h A : ℝ} (h0 : 0 ≤ h) (hA : 0 < A) : 1 / 2 ≤ h / (h + A) ↔ A ≤ h :=
  Chooser.half_le_ratio_iff (by linarith)

theorem ban_not_derived_G3 (hG : BadMinority C) {o : W.Being} (ho : W.actor o) {h A : ℝ} (h0 : 0 ≤ h) (hA : 0 < A)
    (hle : A ≤ h) : ¬ (h / (h + A) < pBad C o / mass C) := by
  have h1 := (half_le_bound_iff h0 hA).2 hle
  have h2 := hG.share_lt_half ho
  intro hlt
  unfold mass at hlt
  linarith

def BadTogether (C : Contract W) (a d : W.Being) : Prop := ∀ s, C.bad s a → C.bad s d

theorem BadTogether.refl (a : W.Being) : BadTogether C a a := fun _ h => h

open Classical in

structure Derogation (C : Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being)
    (abuse : ℝ) (honest : C.State → ℝ) : Prop where
  official : W.actor o
  outside : ∀ s b, b ∉ G → C.welfare lD s b = C.welfare lR s b
  bad_net : ∀ s, C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lD s b - C.welfare lR s b) =
    if E s ∨ C.bad s d then - abuse else 0
  good_net : ∀ s, ¬ C.bad s o → ∑ b ∈ G, C.chance b * (C.welfare lD s b - C.welfare lR s b) =
    if E s then honest s else 0

open Classical in

noncomputable def honestE (C : Contract W) (o : W.Being) (E : C.State → Prop) (honest : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states with ¬ C.bad s o ∧ E s, C.prob s * honest s

open Classical in

noncomputable def abuseMass (C : Contract W) (o d : W.Being) (E : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states with C.bad s o ∧ (E s ∨ C.bad s d), C.prob s

theorem Derogation.netGain_eq {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) :
    ∀ᶠ T in atTop, netGain C lD lR T = honestE C o E hon - abuseMass C o d E * A := by
  classical
  refine (netGain_eq_group G hD.outside).mono fun T hT => ?_
  rw [hT]
  have key : ∀ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lD s b - C.welfare lR s b) =
      (if ¬ C.bad s o ∧ E s then C.prob s * hon s else 0) -
        (if C.bad s o ∧ (E s ∨ C.bad s d) then C.prob s else 0) * A := by
    intro s _
    by_cases hb : C.bad s o
    · rw [hD.bad_net s hb]
      by_cases he : E s ∨ C.bad s d
      · rw [ite_eq_left he, ite_eq_right (fun h => h.1 hb), ite_eq_left ⟨hb, he⟩]; ring
      · rw [ite_eq_right he, ite_eq_right (fun h => h.1 hb), ite_eq_right (fun h => he h.2)]; ring
    · rw [hD.good_net s hb]
      by_cases he : E s
      · rw [ite_eq_left he, ite_eq_left ⟨hb, he⟩, ite_eq_right (fun h => hb h.1)]; ring
      · rw [ite_eq_right he, ite_eq_right (fun h => he h.2), ite_eq_right (fun h => hb h.1)]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold honestE abuseMass
  rw [Finset.sum_filter, Finset.sum_filter]

theorem Derogation.util_iff {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) :
    (∀ᶠ T in atTop, C.value T id lD < C.value T id lR) ↔ honestE C o E hon < abuseMass C o d E * A := by
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and hD.netGain_eq).exists
    have := value_id_sub (C := C) lD lR T
    linarith
  · intro h
    exact hD.netGain_eq.mono fun T hT => by
      have := value_id_sub (C := C) lD lR T
      linarith

theorem Derogation.rule_superior {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) {lo hi : ℝ}
    (hB : Banded C lD lR lo hi) (hlh : lo < hi)
    (hlt : honestE C o E hon < abuseMass C o d E * A) : C.Superior lR lD :=
  superior_of_banded hB hlh (hD.netGain_eq.mono fun T hT => by rw [hT]; linarith)

theorem abuseMass_of_together {o d : W.Being} {E : C.State → Prop} (h : BadTogether C o d) :
    abuseMass C o d E = pBad C o := by
  classical
  unfold abuseMass pBad
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hb : C.bad s o
  · rw [ite_eq_left ⟨hb, Or.inr (h s hb)⟩, ite_eq_left hb]
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right hb]

theorem abuseMass_le (o d : W.Being) (E : C.State → Prop) : abuseMass C o d E ≤ pBad C o := by
  classical
  unfold abuseMass pBad
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hb : C.bad s o
  · rw [ite_eq_left hb]
    split_ifs
    · exact le_rfl
    · exact (C.prob_pos s).le
  · rw [ite_eq_right (fun h' => hb h'.1), ite_eq_right hb]

open Classical in

theorem abuseMass_le_union (o d : W.Being) (E : C.State → Prop) :
    abuseMass C o d E ≤ (∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s) +
      ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s := by
  unfold abuseMass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp := (C.prob_pos s).le
  by_cases h1 : C.bad s o ∧ E s
  · rw [ite_eq_left ⟨h1.1, Or.inl h1.2⟩, ite_eq_left h1]
    split_ifs <;> linarith
  · by_cases h2 : C.bad s o ∧ C.bad s d
    · rw [ite_eq_left ⟨h2.1, Or.inr h2.2⟩, ite_eq_right h1, ite_eq_left h2]
      linarith
    · rw [ite_eq_right (fun h => h.2.elim (fun he => h1 ⟨h.1, he⟩) (fun hd => h2 ⟨h.1, hd⟩)), ite_eq_right h1,
        ite_eq_right h2]
      linarith

open Classical in

theorem Derogation.not_rejected {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) (hA : 0 ≤ A)
    (hgt : ((∑ s ∈ C.states with C.bad s o ∧ E s, C.prob s) +
      ∑ s ∈ C.states with C.bad s o ∧ C.bad s d, C.prob s) * A < honestE C o E hon) :
    ¬ C.Superior lR lD := by
  refine not_superior_of_lt chooser_id (hD.netGain_eq.mono fun T hT => ?_)
  have h1 := value_id_sub (C := C) lD lR T
  have h2 := mul_le_mul_of_nonneg_right (abuseMass_le_union (C := C) o d E) hA
  linarith

theorem honestE_le {o : W.Being} {E : C.State → Prop} {hon : C.State → ℝ} (hpos : ∀ s, ¬ C.bad s o → 0 ≤ hon s) :
    honestE C o E hon ≤ honestTotal C o hon := by
  classical
  unfold honestE honestTotal
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hb : C.bad s o
  · rw [ite_eq_right (fun h' => h'.1 hb), ite_eq_right (fun h' => h' hb)]
  · rw [ite_eq_left hb]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (C.prob_pos s).le (hpos s hb)

open Classical in

theorem Derogation.toException {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) (h : BadTogether C o d) :
    Exception C lD lR o G A (fun s => if E s then hon s else 0) where
  official := hD.official
  outside := hD.outside
  bad_net s hs := by rw [hD.bad_net s hs, ite_eq_left (Or.inr (h s hs))]
  good_net s hs := hD.good_net s hs

theorem Derogation.rule_superior_of_standard {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop}
    {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon)
    (h : BadTogether C o d) (hpos : ∀ s, ¬ C.bad s o → 0 ≤ hon s) {lo hi : ℝ}
    (hB : Banded C lD lR lo hi) (hlh : lo < hi)
    (hlt : honestTotal C o hon < pBad C o * A) : C.Superior lR lD :=
  hD.rule_superior hB hlh (by rw [abuseMass_of_together h]; exact (honestE_le hpos).trans_lt hlt)

open Classical in

theorem Derogation.rule_superior_above_bound {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop}
    {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon)
    (h : BadTogether C o d) {lo hi : ℝ} (hB : Banded C lD lR lo hi) (hlh : lo < hi) {hh : ℝ}
    (hle : ∀ s, ¬ C.bad s o → (if E s then hon s else 0) ≤ hh) (h0 : 0 ≤ hh) (hA : 0 < A)
    (hp : hh / (hh + A) < pBad C o / mass C) : C.Superior lR lD :=
  (hD.toException h).rule_superior_above_bound hB hlh hle h0 hA hp

def OrderR (C : Contract W) (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law) : Set C.Law :=
  stepFloor C I t
    {l | C.JustifiedFallback (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R) l}

theorem orderR_univ (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    OrderR C I t bySurrender irreversible Set.univ = Order C I t bySurrender irreversible := by
  unfold OrderR Order
  rw [Set.inter_univ]

theorem orderR_nonempty (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law) (hfin : C.feasible.Finite)
    (hne : C.feasible.Nonempty) : (OrderR C I t bySurrender irreversible R).Nonempty := by
  obtain ⟨l, hl⟩ := exists_justifiedFallback
    (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R) hfin hne
  exact stepFloor_nonempty I t ⟨l, hl⟩

theorem orderR_justifiedWithin {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {R : Set C.Law} {l : C.Law}
    (h : l ∈ OrderR C I t bySurrender irreversible R)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty) :
    C.JustifiedWithin (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R) l :=
  (stepFloor_subset I t _ h).1 hR

theorem orderR_no_derogation {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {R : Set C.Law} {l : C.Law}
    (h : l ∈ OrderR C I t bySurrender irreversible R)
    (hR : (PaternalismRules C I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty) : l ∈ R :=
  (orderR_justifiedWithin h hR).2.1.2

end Exceptions

end Contract

end Lex

namespace Lex

open Filter

section Optimisation

variable {X : Type*}

def Minimizes (f : X → ℝ) (x : X) : Prop := ∀ y, f x ≤ f y

def Maximizes (f : X → ℝ) (x : X) : Prop := ∀ y, f y ≤ f x

end Optimisation

theorem jensen_weighted {ι : Type*} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (t : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ t, 0 < w i) :
    ∑ i ∈ t, w i * φ (x i) ≤ (∑ i ∈ t, w i) * φ ((∑ i ∈ t, w i * x i) / ∑ i ∈ t, w i) := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp
  have hP : 0 < ∑ i ∈ t, w i := Finset.sum_pos hw ht
  have h1 : ∑ i ∈ t, w i / (∑ j ∈ t, w j) = 1 := by rw [← Finset.sum_div, div_self hP.ne']
  have h := hφ.le_map_sum (t := t) (w := fun i => w i / ∑ j ∈ t, w j) (p := x)
    (fun i hi => (div_pos (hw i hi) hP).le) h1 (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ i ∈ t, w i / (∑ j ∈ t, w j) * φ (x i) = (∑ i ∈ t, w i * φ (x i)) / ∑ j ∈ t, w j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ t, w i / (∑ j ∈ t, w j) * x i = (∑ i ∈ t, w i * x i) / ∑ j ∈ t, w j := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, div_le_iff₀ hP] at h
  linarith

namespace Aggregate

abbrev Aggregator (ι : Type*) := (ι → ℝ) → ℝ

variable {ι : Type*} [Fintype ι]

theorem summation_update [DecidableEq ι] (x : ι → ℝ) (i : ι) (d : ℝ) :
    summation (Function.update x i (x i + d)) = summation x + d := by
  have h : Function.update x i (x i + d) = fun j => x j + (Pi.single i d : ι → ℝ) j := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [h]
  simp [summation, Finset.sum_add_distrib]

theorem summation_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : summation x ≤ summation y :=
  Finset.sum_le_sum fun i _ => h i

variable [Nonempty ι]

theorem weakest_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : weakest x ≤ weakest y :=
  le_weakest fun i => (weakest_le x i).trans (h i)

theorem bestShot_mono {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : bestShot x ≤ bestShot y :=
  bestShot_le fun i => (h i).trans (le_bestShot y i)

theorem weakest_const (a : ℝ) : weakest (fun _ : ι => a) = a := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact le_antisymm (weakest_le _ i) (le_weakest fun _ => le_rfl)

end Aggregate

namespace Contract

variable {W : World} {C : Contract W}

theorem jensen2 {φ : ℝ → ℝ} (hφ : Chooser φ) {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ a + (1 - p) * φ b ≤ φ (p * a + (1 - p) * b) :=
  Chooser.jensen2 hφ hp0 hp1

theorem share_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} (hn : 0 < n) {wL wG x : ℝ} (hx : 0 ≤ x)
    (h : wL + x ≤ wG - x / n) :
    φ wL + n * φ wG ≤ φ (wL + x) + n * φ (wG - x / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : (n : ℝ) * (wG - (wG - x / n)) = x := by field_simp; ring
  have := Chooser.gain_loss_weighted hφ (α := n) (β := 1) (x₁ := wG - x / n) (y₁ := wG) (x₂ := wL + x) (y₂ := wL)
    hn'.le zero_le_one (by linarith [div_nonneg hx hn'.le]) (by linarith) h (by rw [e]; linarith)
  linarith

theorem justified_of_equal {l : C.Law} (hl : l ∈ C.feasible) {m : ℝ} (heq : ∀ s b, C.welfare l s b = m)
    (htop : ∀ l' ∈ C.feasible, (∀ s b, m ≤ C.welfare l' s b) → ∀ s b, C.welfare l' s b = m) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  by_cases hlow : ∃ s b, C.welfare l' s b < m
  · exact not_superior_of_floor (fun s b => (heq s b).ge) hlow hsup
  · simp only [not_exists, not_lt] at hlow
    have h := htop l' hl' hlow
    exact not_superior_of_le (fun s b => by rw [h s b, heq s b]) hsup

open Classical in

theorem margin_pos_of_all {V : Finset W.Being} (hV : V.Nonempty) {l l' : C.Law}
    (h : ∀ b ∈ V, C.expWelfare l' b < C.expWelfare l b) : 0 < margin C V l l' := by
  unfold margin
  rw [Finset.filter_true_of_mem h, Finset.filter_false_of_mem fun b hb h' => lt_asymm (h b hb) h',
    Finset.sum_empty, sub_zero]
  exact Finset.sum_pos (fun b _ => C.chance_pos b) hV

def Unharmed (C : Contract W) (l l' : C.Law) (b : W.Being) : Prop :=
  ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c

theorem not_justified_of_unharmed {l l' : C.Law} {b : W.Being} (hl' : l' ∈ C.feasible) (hu : Unharmed C l l' b)
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Justified l := by
  refine not_justified_of_better hl' (fun s c => ?_) (hgain.imp fun s h => ⟨b, h⟩)
  by_cases hc : c = b
  · subst hc
    exact hself s
  · exact hu s c hc

theorem paretoBetter_of_one {l l' : C.Law} {b : W.Being} (hu : Unharmed C l l' b)
    (hself : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hgain : ∃ s, C.welfare l s b < C.welfare l' s b) :
    C.ParetoBetter l' l := by
  refine ⟨fun s c => ?_, hgain.imp fun s h => ⟨b, h⟩⟩
  by_cases hc : c = b
  · subst hc
    exact hself s
  · exact hu s c hc

theorem paretoBetter_of_pair {l l' : C.Law} {x y : W.Being} (hx : ∀ s, C.welfare l s x ≤ C.welfare l' s x)
    (hy : ∀ s, C.welfare l s y ≤ C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∃ s, C.welfare l s x < C.welfare l' s x ∨ C.welfare l s y < C.welfare l' s y) :
    C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbx : b = x
    · subst hbx; exact hx s
    · by_cases hby : b = y
      · subst hby; exact hy s
      · exact hrest s b hbx hby
  · obtain ⟨s, h | h⟩ := hgain
    · exact ⟨s, x, h⟩
    · exact ⟨s, y, h⟩

theorem through_another_le {lX lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lX s b ≤ C.welfare lD s b) : ¬ C.Justified lX :=
  fun hX => hX.2 lB hB (superior_of_superior_of_prefers hsup (prefers_of_le hle))

theorem Transfers.not_justified_of_total [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ}
    {x y : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l :=
  Contract.not_justified_of_surplus (hT.redistributable hl') hout hl hl'' hxy

section Allocations

open Classical in

noncomputable def gated (p : Prop) (x : ℝ) : ℝ := if p then x else 0

theorem gated_le {p q : Prop} {x : ℝ} (hpq : p → ¬ q → x ≤ 0) (hqp : q → ¬ p → 0 ≤ x) : gated p x ≤ gated q x := by
  unfold gated
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, ite_true, ite_false, le_refl]
  · exact hpq hp hq
  · exact hqp hq hp

theorem gated_lt {p q : Prop} {x : ℝ} (h : (p ∧ ¬ q ∧ x < 0) ∨ (q ∧ ¬ p ∧ 0 < x)) : gated p x < gated q x := by
  unfold gated
  rcases h with ⟨hp, hq, hx⟩ | ⟨hq, hp, hx⟩
  · simp only [hp, hq, ite_true, ite_false]
    exact hx
  · simp only [hp, hq, ite_true, ite_false]
    exact hx

structure Alloc (C : Contract W) (G : Finset W.Being) (l : C.Law) {ι : Type*} (I : Finset ι)
    (base : C.State → ℝ) (v : C.State → ι → ℝ) (go : C.State → ι → Prop) : Prop where
  total_eq : ∀ s, Contract.total C G l s = base s + ∑ i ∈ I, gated (go s i) (v s i)

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {goX goE : C.State → ι → Prop}

theorem Alloc.waste_of (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i)) :
    Waste C G lX lE := by
  refine ⟨hout, fun s => ?_, ?_⟩
  · rw [hX.total_eq, hE.total_eq]
    have := Finset.sum_le_sum fun i hi => gated_le (x := v s i) (hXE s i hi) (hEX s i hi)
    linarith
  · obtain ⟨s, i₀, hi₀, h⟩ := herr
    refine ⟨s, ?_⟩
    rw [hX.total_eq, hE.total_eq]
    have := Finset.sum_lt_sum (fun i hi => gated_le (x := v s i) (hXE s i hi) (hEX s i hi))
      ⟨i₀, hi₀, gated_lt h⟩
    linarith

theorem Alloc.not_justified_of (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hT : Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX :=
  (Alloc.waste_of hX hE hout hXE hEX herr).not_justified hT hf

theorem Alloc.not_superior_of (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lX lE :=
  (Alloc.waste_of hX hE hout hXE hEX herr).not_superior hch

theorem Alloc.waste (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i)) : Waste C G lX lE := by
  refine Alloc.waste_of hX hE hout (fun s i _ _ h => not_lt.1 h) (fun s i _ h _ => h.le) ?_
  obtain ⟨s, i, hi, h⟩ := herr
  refine ⟨s, i, hi, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, not_lt.2 h2.le, h2⟩
  · exact Or.inr ⟨h2, h1, h2⟩

theorem Alloc.not_justified (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i))
    (hT : Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX :=
  (Alloc.waste hX hE hout herr).not_justified hT hf

theorem Alloc.total_eq_of_agree (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hag : ∀ s, ∀ i ∈ I, (goX s i ↔ goE s i)) (s : C.State) :
    total C G lX s = total C G lE s := by
  rw [hX.total_eq, hE.total_eq]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold gated
  by_cases h : goX s i
  · simp only [h, (hag s i hi).1 h, ite_true]
  · have h' : ¬ goE s i := fun h' => h ((hag s i hi).2 h')
    simp only [h, h', ite_false]

theorem netGain_nonpos {l l' : C.Law} (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hG : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare l s b - C.welfare l' s b) ≤ 0) :
    ∀ᶠ T in atTop, netGain C l l' T ≤ 0 := by
  refine (eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_
  unfold netGain
  refine Finset.sum_nonpos fun s _ => ?_
  rw [← Finset.sum_subset (subset_upto hT) (fun b _ hb => by rw [hout s b hb, sub_self, mul_zero])]
  have : ∑ b ∈ G, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) =
      C.prob s * ∑ b ∈ G, C.chance b * (C.welfare l s b - C.welfare l' s b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (hG s)

end Allocations

section Sortings

structure Sorting {σ ι : Type*} (v : σ → ι → ℝ) (ok : σ → ι → Prop) : Prop where
  pass : ∀ s i, ok s i → 0 ≤ v s i
  fail : ∀ s i, ¬ ok s i → v s i ≤ 0

variable {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {goX ok : C.State → ι → Prop}

theorem Sorting.waste (hS : Sorting v ok) (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i)) :
    Waste C G lX lE :=
  Alloc.waste_of hX hE hout (fun s i _ _ h => hS.fail s i h) (fun s i _ h _ => hS.pass s i h) herr

theorem Sorting.not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hT : Transfers C G) (hf : lE ∈ C.feasible) : ¬ C.Justified lX :=
  (hS.waste hX hE hout herr).not_justified hT hf

theorem Sorting.not_superior (hS : Sorting v ok) (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) : ¬ C.Superior lX lE :=
  (hS.waste hX hE hout herr).not_superior hch

theorem Sorting.all_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => True)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ ok s i ∧ v s i < 0) (hT : Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩ hT hf

theorem Sorting.none_not_justified (hS : Sorting v ok) (hX : Alloc C G lX I base v fun _ _ => False)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hT : Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hS.not_justified hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩ hT hf

end Sortings

section Regressive

structure RegressiveTransfer (C : Contract W) (G : Finset W.Being) (lA lB : C.Law) (m : ℝ) : Prop where
  regressive : Regressive C lA lB m
  outside : ∀ s b, b ∉ G → C.welfare lA s b = C.welfare lB s b
  zeroSum : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare lA s b - C.welfare lB s b) ≤ 0
  loses : ∃ s b, C.welfare lA s b < C.welfare lB s b

variable {G : Finset W.Being} {lA lB : C.Law} {m : ℝ}

theorem RegressiveTransfer.superior (h : RegressiveTransfer C G lA lB m) : C.Superior lB lA :=
  (superior_iff_of_regressive h.regressive h.loses).2 (netGain_nonpos h.outside h.zeroSum)

theorem RegressiveTransfer.not_justified (h : RegressiveTransfer C G lA lB m) (hB : lB ∈ C.feasible) :
    ¬ C.Justified lA :=
  not_justified_of_regressive hB h.regressive h.loses (netGain_nonpos h.outside h.zeroSum)

end Regressive

section Lineages

variable {W : World} (C : Contract W)

noncomputable def copiesOf (L : W.Lineage) : Finset W.Being := (W.finite_lineage L).toFinset

omit C in

theorem mem_copiesOf {L : W.Lineage} {b : W.Being} : b ∈ copiesOf L ↔ W.lineage b = L := by
  simp [copiesOf]

omit C in

theorem copiesOf_nonempty (b : W.Being) : (copiesOf (W.lineage b)).Nonempty :=
  ⟨b, mem_copiesOf.2 rfl⟩

theorem chance_eq_div (b : W.Being) :
    C.chance b = C.standing (W.lineage b) / (copiesOf (W.lineage b)).card := by
  have h := copies_mul_chance (C := C) b
  have hk : (0 : ℝ) < (copiesOf (W.lineage b)).card := by
    exact_mod_cast Finset.card_pos.2 (copiesOf_nonempty b)
  rw [eq_div_iff hk.ne', ← h, mul_comm]
  rfl

noncomputable def lmean (g : W.Being → ℝ) (L : W.Lineage) : ℝ :=
  (∑ b ∈ copiesOf L, g b) / (copiesOf L).card

omit C in

theorem lmean_of_const {g : W.Being → ℝ} {L : W.Lineage} {a : ℝ} (hne : (copiesOf L).Nonempty)
    (h : ∀ b, W.lineage b = L → g b = a) : lmean g L = a := by
  have hk : (0 : ℝ) < (copiesOf L).card := by exact_mod_cast Finset.card_pos.2 hne
  rw [lmean, Finset.sum_congr rfl fun b hb => h b (mem_copiesOf.1 hb), Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem sum_chance_lineage [DecidableEq W.Lineage] (E : Finset W.Being)
    (hE : ∀ b ∈ E, ∀ b', W.lineage b' = W.lineage b → b' ∈ E) (g : W.Being → ℝ) :
    ∑ b ∈ E, C.chance b * g b = ∑ L ∈ E.image W.lineage, C.standing L * lmean g L := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := E.image W.lineage) (g := W.lineage)
    (fun b hb => Finset.mem_image_of_mem _ hb)]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hL
  have e : E.filter (fun b => W.lineage b = W.lineage b₀) = copiesOf (W.lineage b₀) := by
    ext b
    rw [Finset.mem_filter, mem_copiesOf]
    exact ⟨fun h => h.2, fun h => ⟨hE b₀ hb₀ b h, h⟩⟩
  rw [e, lmean, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [chance_eq_div C b, mem_copiesOf.1 hb]
  ring

def CopiesShareGen (W : World) : Prop := ∀ b b', W.lineage b = W.lineage b' → W.gen b = W.gen b'

omit C in

theorem upto_closed (hG : CopiesShareGen W) (T : ℕ) :
    ∀ b ∈ W.upto T, ∀ b', W.lineage b' = W.lineage b → b' ∈ W.upto T := by
  intro b hb b' h
  rw [World.mem_upto] at hb ⊢
  rw [hG b' b h]
  exact hb

theorem value_lineage [DecidableEq W.Lineage] (hG : CopiesShareGen W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s *
      ∑ L ∈ (W.upto T).image W.lineage, C.standing L * lmean (fun b => φ (C.welfare l s b)) L := by
  unfold Contract.value
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_chance_lineage C _ (upto_closed hG T), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem value_uniform [DecidableEq W.Lineage] (hG : CopiesShareGen W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law)
    (u : C.State → W.Lineage → ℝ) (hu : ∀ s b, C.welfare l s b = u s (W.lineage b)) :
    C.value T φ l = ∑ s ∈ C.states, C.prob s *
      ∑ L ∈ (W.upto T).image W.lineage, C.standing L * φ (u s L) := by
  rw [value_lineage C hG]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 hL
  rw [lmean_of_const (copiesOf_nonempty b₀) fun b hb => by rw [hu, hb]]

end Lineages

section Capture

structure Captured (C : Contract W) (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ) : Prop where
  none : ∀ s b, C.welfare lN s b = nv b
  honest : ∀ s b, ¬ C.bad s e → C.welfare lT s b = gv b
  captured : ∀ s b, C.bad s e → C.welfare lT s b = cv b

variable {e : W.Being} {lN lT : C.Law} {nv gv cv : W.Being → ℝ}

theorem Captured.mean (h : Captured C e lN lT nv gv cv) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * C.welfare lT s b =
      Contract.pBad C e * cv b + (∑ s ∈ C.states, C.prob s - Contract.pBad C e) * gv b :=
  mean_split (fun s hs => h.captured s b hs) (fun s hs => h.honest s b hs)

theorem Captured.paretoBetter (h : Captured C e lN lT nv gv cv) (he : W.actor e) (hc : ∀ b, nv b ≤ cv b)
    (hg : ∀ b, nv b ≤ gv b) (hb : ∃ b, nv b < gv b) : C.ParetoBetter lT lN := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [h.none s b]
    by_cases hs : C.bad s e
    · rw [h.captured s b hs]; exact hc b
    · rw [h.honest s b hs]; exact hg b
  · obtain ⟨s, hs⟩ := Contract.exists_good (C := C) he
    obtain ⟨b, hb⟩ := hb
    exact ⟨s, b, by rw [h.none s b, h.honest s b hs]; exact hb⟩

theorem Captured.rejected (h : Captured C e lN lT nv gv cv)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ Contract.mass C * nv b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < Contract.mass C * nv b) : C.Superior lN lT := by
  refine Contract.superior_of_expect (fun φ hφ b => ?_) ?_
  · exact Contract.expect_le_of_floor (fun s => (h.none s b).ge) (hle b) hφ
  · obtain ⟨b, hb⟩ := hlt
    refine ⟨b, ?_⟩
    have e1 : C.expect id lT b = ∑ s ∈ C.states, C.prob s * C.welfare lT s b := rfl
    have e2 : C.expect id lN b = Contract.mass C * nv b := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * nv b
      simp only [id, h.none, Contract.mass, Finset.sum_mul]
    rw [e1, e2]
    exact hb

theorem Captured.not_justified (h : Captured C e lN lT nv gv cv)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ Contract.mass C * nv b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < Contract.mass C * nv b) (hlN : lN ∈ C.feasible) :
    ¬ C.Justified lT :=
  fun hj => hj.2 lN hlN (h.rejected hle hlt)

theorem Captured.util_not_beaten (h : Captured C e lN lT nv gv cv)
    (hge : ∀ b, Contract.mass C * nv b ≤ ∑ s ∈ C.states, C.prob s * C.welfare lT s b)
    (hgt : ∃ b, Contract.mass C * nv b < ∑ s ∈ C.states, C.prob s * C.welfare lT s b) : ¬ C.Superior lN lT := by
  have e2 : ∀ b, C.expect id lN b = Contract.mass C * nv b := fun b => by
    show ∑ s ∈ C.states, C.prob s * id (C.welfare lN s b) = Contract.mass C * nv b
    simp only [id, h.none, Contract.mass, Finset.sum_mul]
  refine Contract.not_superior_of_util (fun b => ?_) ?_
  · rw [e2]; exact hge b
  · obtain ⟨b, hb⟩ := hgt
    exact ⟨b, by rw [e2]; exact hb⟩

end Capture

section Guardian

structure GuardianCheck (C : Contract W) (k t : W.Being) (lU lC : C.Law) : Prop where
  ward_le : ∀ s, C.welfare lU s t ≤ C.welfare lC s t
  ward_lt : ∀ s, C.bad s k → C.welfare lU s t < C.welfare lC s t
  others : ∀ s c, c ≠ t → C.welfare lU s c ≤ C.welfare lC s c

theorem GuardianCheck.superior {k t : W.Being} {lU lC : C.Law} (h : GuardianCheck C k t lU lC) (hk : W.actor k) :
    C.Superior lC lU := by
  refine superior_of_bad_harm hk h.ward_le h.ward_lt fun φ hφ c hc => ?_
  unfold expect
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h.others s c hc)) (C.prob_pos s).le

theorem GuardianCheck.not_justified {k t : W.Being} {lU lC : C.Law} (h : GuardianCheck C k t lU lC)
    (hk : W.actor k) (hlC : lC ∈ C.feasible) : ¬ C.Justified lU :=
  fun hj => hj.2 lC hlC (h.superior hk)

end Guardian

section Regulation

theorem value_by_being (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) := by
  unfold Contract.value
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem sum_prob_add (c : ℝ) (y : C.State → ℝ) :
    ∑ s ∈ C.states, C.prob s * (c + y s) = c * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * y s := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

structure Regulation (C : Contract W) (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ)
    (y : C.State → ℝ) : Prop where
  market : ∀ s b, b ∈ G → C.welfare lf s b = base b + m
  regulated : ∀ s b, b ∈ G → C.welfare lr s b = base b + y s
  outside : ∀ s b, b ∉ G → C.welfare lr s b = C.welfare lf s b

variable {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}

theorem Regulation.being_le (hR : Regulation C G lf lr base m y) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hy : ∑ s ∈ C.states, C.prob s * y s ≤ (∑ s ∈ C.states, C.prob s) * m) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare lr s b) ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare lf s b) := by
  by_cases hb : b ∈ G
  · have e1 : ∀ s, C.welfare lf s b = base b + m := fun s => hR.market s b hb
    have e2 : ∀ s, C.welfare lr s b = base b + y s := fun s => hR.regulated s b hb
    simp only [e1, e2]
    rcases C.states.eq_empty_or_nonempty with he | hne
    · simp [he]
    have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) hne
    have hj := jensen_weighted hφ.2 C.states C.prob (fun s => base b + y s) (fun s _ => C.prob_pos s)
    have hmean : (∑ s ∈ C.states, C.prob s * (base b + y s)) / ∑ s ∈ C.states, C.prob s ≤ base b + m := by
      rw [div_le_iff₀ hP, sum_prob_add]
      nlinarith
    have hc : ∑ s ∈ C.states, C.prob s * φ (base b + m) = (∑ s ∈ C.states, C.prob s) * φ (base b + m) := by
      rw [Finset.sum_mul]
    rw [hc]
    exact hj.trans (mul_le_mul_of_nonneg_left (hφ.1 hmean) hP.le)
  · simp only [hR.outside _ _ hb]
    exact le_rfl

theorem Regulation.test (hR : Regulation C G lf lr base m y) (h : C.Justified lr) (hlf : lf ∈ C.feasible)
    (hG : G.Nonempty) : (∑ s ∈ C.states, C.prob s) * m ≤ ∑ s ∈ C.states, C.prob s * y s := by
  by_contra hlt
  push Not at hlt
  refine h.2 lf hlf ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [value_by_being, value_by_being]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hR.being_le hφ hlt.le b) (C.chance_pos b).le
  · obtain ⟨b0, hb0⟩ := hG
    refine Filter.eventually_atTop.2 ⟨W.gen b0, fun T hT => ?_⟩
    rw [value_by_being, value_by_being]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (hR.being_le chooser_id hlt.le b) (C.chance_pos b).le) ⟨b0, W.mem_upto.2 hT, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)
    have e1 : ∀ s, C.welfare lf s b0 = base b0 + m := fun s => hR.market s b0 hb0
    have e2 : ∀ s, C.welfare lr s b0 = base b0 + y s := fun s => hR.regulated s b0 hb0
    simp only [e1, e2, id]
    rw [sum_prob_add (base b0) y, sum_prob_add (base b0) (fun _ => m), ← Finset.sum_mul]
    linarith

theorem Regulation.needs_failure (hR : Regulation C G lf lr base m y) (h : C.Justified lr)
    (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} (hr : W.actor r) {Sstar : ℝ}
    (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) : m < Sstar := by
  have htest := hR.test h hlf hG
  obtain ⟨⟨s1, hs1⟩, -⟩ := C.bad_possible r hr
  have hlt : ∑ s ∈ C.states, C.prob s * y s < ∑ s ∈ C.states, C.prob s * Sstar :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hle s) (C.prob_pos s).le)
      ⟨s1, C.mem_states s1, mul_lt_mul_of_pos_left (hcap s1 hs1) (C.prob_pos s1)⟩
  rw [← Finset.sum_mul] at hlt
  have hP : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s1, C.mem_states s1⟩
  by_contra hc
  push Not at hc
  have := mul_le_mul_of_nonneg_left hc hP.le
  linarith

open Classical in

theorem Regulation.capture_test (hR : Regulation C G lf lr base m y) (h : C.Justified lr)
    (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) := by
  have htest := hR.test h hlf hG
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) (fun s => C.prob s * y s)
  have hb : ∑ s ∈ C.states.filter (C.bad · r), C.prob s * y s =
      (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * (Sstar - Rbad) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hbadr s (Finset.mem_filter.1 hs).2]
  have hg : ∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s * y s =
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * (Sstar - Rgood) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hgood s (Finset.mem_filter.1 hs).2]
  have hP := Finset.sum_filter_add_sum_filter_not C.states (C.bad · r) C.prob
  have hPS := congrArg (· * Sstar) hP
  nlinarith

theorem Regulation.utilitarian (hR : Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hgt : (∑ s ∈ C.states, C.prob s) * m < ∑ s ∈ C.states, C.prob s * y s) :
    ∀ᶠ T in atTop, C.value T id lf < C.value T id lr := by
  obtain ⟨b0, hb0⟩ := hG
  refine Filter.eventually_atTop.2 ⟨W.gen b0, fun T hT => ?_⟩
  rw [value_by_being, value_by_being]
  have hb : ∀ b, ∑ s ∈ C.states, C.prob s * id (C.welfare lf s b) ≤
      ∑ s ∈ C.states, C.prob s * id (C.welfare lr s b) := by
    intro b
    by_cases hbG : b ∈ G
    · have e1 : ∀ s, C.welfare lf s b = base b + m := fun s => hR.market s b hbG
      have e2 : ∀ s, C.welfare lr s b = base b + y s := fun s => hR.regulated s b hbG
      simp only [e1, e2, id]
      rw [sum_prob_add (base b) y, sum_prob_add (base b) (fun _ => m), ← Finset.sum_mul]
      linarith
    · simp only [hR.outside _ _ hbG]
      exact le_rfl
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hb b) (C.chance_pos b).le)
    ⟨b0, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b0)⟩
  have e1 : ∀ s, C.welfare lf s b0 = base b0 + m := fun s => hR.market s b0 hb0
  have e2 : ∀ s, C.welfare lr s b0 = base b0 + y s := fun s => hR.regulated s b0 hb0
  simp only [e1, e2, id]
  rw [sum_prob_add (base b0) y, sum_prob_add (base b0) (fun _ => m), ← Finset.sum_mul]
  linarith

theorem Regulation.paretoBetter (hR : Regulation C G lf lr base m y) (hG : G.Nonempty)
    (hge : ∀ s, m ≤ y s) (hgt : ∃ s, m < y s) : C.ParetoBetter lr lf := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hR.market s b hb, hR.regulated s b hb]
      linarith [hge s]
    · rw [hR.outside s b hb]
  · obtain ⟨s, hs⟩ := hgt
    obtain ⟨b, hb⟩ := hG
    exact ⟨s, b, by rw [hR.market s b hb, hR.regulated s b hb]; linarith⟩

end Regulation

end Contract

end Lex

namespace Lex

section Selection

variable {ι : Type*}

theorem select_optimal (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) :
    ∑ i ∈ A, f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i)]
  have h1 : ∑ i ∈ A.filter (fun i => ¬ 0 < f i), f i ≤ 0 :=
    Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ A.filter (fun i => 0 < f i), f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA)
      fun i hi _ => (Finset.mem_filter.1 hi).2.le
  linarith

theorem select_lt_of_neg (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ A) (hneg : f i₀ < 0) :
    ∑ i ∈ A, f i < ∑ i ∈ I.filter (fun i => 0 < f i), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i)]
  have hmem : i₀ ∈ A.filter (fun i => ¬ 0 < f i) := Finset.mem_filter.2 ⟨hi₀, not_lt.2 hneg.le⟩
  have h1 : ∑ i ∈ A.filter (fun i => ¬ 0 < f i), f i < 0 := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have : ∑ i ∈ (A.filter (fun i => ¬ 0 < f i)).erase i₀, f i ≤ 0 :=
      Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
    linarith
  have h2 : ∑ i ∈ A.filter (fun i => 0 < f i), f i ≤ ∑ i ∈ I.filter (fun i => 0 < f i), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA)
      fun i hi _ => (Finset.mem_filter.1 hi).2.le
  linarith

theorem select_lt_of_missing (I A : Finset ι) (hA : A ⊆ I) (f : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ I) (hout : i₀ ∉ A)
    (hpos : 0 < f i₀) : ∑ i ∈ A, f i < ∑ i ∈ I.filter (fun i => 0 < f i), f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 < f i)]
  have h1 : ∑ i ∈ A.filter (fun i => ¬ 0 < f i), f i ≤ 0 :=
    Finset.sum_nonpos fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
  have hsub : A.filter (fun i => 0 < f i) ⊆ (I.filter (fun i => 0 < f i)).erase i₀ := fun i hi =>
    Finset.mem_erase.2 ⟨fun h => hout (by rw [← h]; exact (Finset.mem_filter.1 hi).1),
      Finset.filter_subset_filter _ hA hi⟩
  have hmem : i₀ ∈ I.filter (fun i => 0 < f i) := Finset.mem_filter.2 ⟨hi₀, hpos⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun i hi _ => (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2.le
  rw [← Finset.add_sum_erase _ _ hmem]
  linarith

end Selection

section Matching

def matchSurplus {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool) : ℝ :=
  ∑ i ∈ I, if d i then θ i - c else 0

theorem match_le (θi c : ℝ) (di : Bool) :
    (if di = true then θi - c else 0) ≤ (if decide (c ≤ θi) = true then θi - c else 0) := by
  by_cases h : c ≤ θi
  · rw [decide_eq_true h]
    cases di
    · show (0 : ℝ) ≤ θi - c
      linarith
    · exact le_rfl
  · rw [decide_eq_false h]
    cases di
    · exact le_rfl
    · show θi - c ≤ 0
      linarith [not_le.1 h]

theorem individual_beats_group {ι : Type*} (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool) :
    matchSurplus I θ c d ≤ matchSurplus I θ c (fun i => decide (c ≤ θ i)) :=
  Finset.sum_le_sum fun i _ => match_le (θ i) c (d i)

theorem individual_beats_group_strict {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c : ℝ} {d : ι → Bool}
    {i₀ : ι} (hi₀ : i₀ ∈ I) (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) :
    matchSurplus I θ c d < matchSurplus I θ c (fun i => decide (c ≤ θ i)) := by
  unfold matchSurplus
  refine Finset.sum_lt_sum (fun i _ => match_le (θ i) c (d i)) ⟨i₀, hi₀, ?_⟩
  show (if d i₀ = true then θ i₀ - c else 0) < (if decide (c ≤ θ i₀) = true then θ i₀ - c else 0)
  rcases herr with ⟨hd, hlt⟩ | ⟨hd, hlt⟩
  · rw [hd, decide_eq_false (not_le.2 hlt)]
    show θ i₀ - c < 0
    linarith
  · rw [hd, decide_eq_true hlt.le]
    show (0 : ℝ) < θ i₀ - c
    linarith

theorem groupRule_best {ι κ : Type*} [DecidableEq κ] (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (g : ι → κ)
    (D : κ → Bool) :
    matchSurplus I θ c (fun i => D (g i)) ≤
      matchSurplus I θ c (fun i => decide (0 ≤ ∑ j ∈ I with g j = g i, (θ j - c))) := by
  unfold matchSurplus
  have hmap : ∀ i ∈ I, g i ∈ I.image g := fun i hi => Finset.mem_image_of_mem g hi
  rw [← Finset.sum_fiberwise_of_maps_to hmap, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun k _ => ?_
  have e1 : ∑ i ∈ I with g i = k, (if D (g i) = true then θ i - c else 0) =
      if D k = true then ∑ i ∈ I with g i = k, (θ i - c) else 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
    by_cases hD : D k = true <;> simp [hD]
  have e2 : ∑ i ∈ I with g i = k,
      (if decide (0 ≤ ∑ j ∈ I with g j = g i, (θ j - c)) = true then θ i - c else 0) =
      if 0 ≤ ∑ i ∈ I with g i = k, (θ i - c) then ∑ i ∈ I with g i = k, (θ i - c) else 0 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
    simp
  rw [e1, e2]
  by_cases hS : 0 ≤ ∑ i ∈ I with g i = k, (θ i - c)
  · simp only [hS, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact hS
  · simp only [hS, ↓reduceIte]
    split_ifs
    · exact (not_le.1 hS).le
    · exact le_rfl

end Matching

namespace Disapproval

variable {W : World} {C : Contract W}

theorem expWelfare_le_of_only (D : Disapproval C) {l l' : C.Law} {b : W.Being} (h : D.Only l l' b) {c : W.Being}
    (hc : c ≠ b) : C.expWelfare l c ≤ C.expWelfare l' c :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (D.welfare_le_of_only h s c hc) (C.prob_pos s).le

end Disapproval

namespace Contract

section Saving

variable {W : World} {C : Contract W}

structure Saving (C : Contract W) (l l' : C.Law) (d : W.Being) (κ : C.State → ℝ) : Prop where
  gain : ∀ s, C.welfare l s d + κ s ≤ C.welfare l' s d
  others : ∀ s b, b ≠ d → C.welfare l s b ≤ C.welfare l' s b
  nonneg : ∀ s, 0 ≤ κ s
  pos : ∃ s, 0 < κ s

variable {l l' : C.Law} {d : W.Being} {κ : C.State → ℝ}

theorem Saving.paretoBetter (h : Saving C l l' d κ) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = d
    · rw [hb]
      linarith [h.gain s, h.nonneg s]
    · exact h.others s b hb
  · obtain ⟨s, hs⟩ := h.pos
    exact ⟨s, d, by linarith [h.gain s]⟩

theorem Saving.superior (h : Saving C l l' d κ) : C.Superior l' l :=
  superior_of_paretoBetter h.paretoBetter

theorem Saving.not_justified (h : Saving C l l' d κ) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_superior hf h.superior

structure Costlier (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (κ : C.State → ℝ) : Prop where
  out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b
  cost : ∀ s, total C G l s + κ s ≤ total C G l' s
  nonneg : ∀ s, 0 ≤ κ s
  pos : ∃ s, 0 < κ s

variable {G : Finset W.Being}

theorem Costlier.waste (h : Costlier C G l l' κ) : Waste C G l l' := by
  refine ⟨h.out, fun s => ?_, ?_⟩
  · linarith [h.cost s, h.nonneg s]
  · obtain ⟨s, hs⟩ := h.pos
    exact ⟨s, by linarith [h.cost s]⟩

theorem Costlier.not_justified (h : Costlier C G l l' κ) (hT : Transfers C G) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  h.waste.not_justified hT hf

theorem Costlier.not_superior {w0 : ℝ} (h : Costlier C G l l' κ) (hch : ∀ b ∈ G, C.chance b = w0) :
    ¬ C.Superior l l' :=
  h.waste.not_superior hch

end Saving

section Burns

variable {W : World} {C : Contract W}

structure Burns (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (L : C.State → ℝ) : Prop where
  out : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b
  total_eq : ∀ s, Contract.total C G lX s = Contract.total C G lE s - L s
  cost_nonneg : ∀ s, 0 ≤ L s
  cost_pos : ∃ s, 0 < L s

variable {G : Finset W.Being} {lX lE : C.Law} {L : C.State → ℝ}

theorem Burns.waste (h : Burns C G lX lE L) : Waste C G lX lE := by
  refine ⟨h.out, fun s => ?_, ?_⟩
  · rw [h.total_eq s]
    linarith [h.cost_nonneg s]
  · obtain ⟨s, hs⟩ := h.cost_pos
    exact ⟨s, by rw [h.total_eq s]; linarith⟩

theorem Burns.not_justified (h : Burns C G lX lE L) (hT : Contract.Transfers C G) (hf : lE ∈ C.feasible) :
    ¬ C.Justified lX :=
  h.waste.not_justified hT hf

theorem Burns.not_superior (h : Burns C G lX lE L) {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) :
    ¬ C.Superior lX lE :=
  h.waste.not_superior hch

end Burns

section OperatesAs

variable {W : World} {C : Contract W}

def OperatesAs (C : Contract W) (l' l'' : C.Law) : Prop := ∀ s b, C.welfare l' s b = C.welfare l'' s b

theorem superior_of_operatesAs {l l' l'' : C.Law} (h : C.Superior l l'') (ho : OperatesAs C l' l'') :
    C.Superior l l' :=
  superior_of_superior_of_prefers h (prefers_of_le fun s b => (ho s b).le)

end OperatesAs

section LossForms

variable {W : World} {C : Contract W}

theorem Transfers.not_justified_of_loss [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law}
    {x L L' : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hl : Surplus C G k0 l (x - L)) (hlS : Surplus C G k0 l' (x - L'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hLL : L' < L) : ¬ C.Justified l :=
  Transfers.not_justified_of_surplus hT hl' hl hlS hout (by linarith)

theorem Transfers.not_justified_of_per_item [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {l l' : C.Law}
    {x n w w' : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hl : Surplus C G k0 l (x + n * w)) (hlS : Surplus C G k0 l' (x + n * w'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hn : 0 < n) (hw : w < w') : ¬ C.Justified l :=
  Transfers.not_justified_of_surplus hT hl' hl hlS hout (by nlinarith)

end LossForms

section Exit

variable {W : World} {C : Contract W}

structure ExitCap (C : Contract W) (lN lE : C.Law) (R : Finset W.Being) (e : ℝ)
    (base loss : C.State → W.Being → ℝ) : Prop where
  stay : ∀ s, ∀ r ∈ R, C.welfare lN s r = base s r - loss s r
  leave : ∀ s, ∀ r ∈ R, C.welfare lE s r = base s r - min (loss s r) e
  out : ∀ s b, b ∉ R → C.welfare lE s b = C.welfare lN s b

namespace ExitCap

variable {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ}

theorem le (h : ExitCap C lN lE R e base loss) : ∀ s b, C.welfare lN s b ≤ C.welfare lE s b := by
  intro s b
  by_cases hb : b ∈ R
  · rw [h.stay s b hb, h.leave s b hb]
    linarith [min_le_left (loss s b) e]
  · rw [h.out s b hb]

theorem prefers (h : ExitCap C lN lE R e base loss) : C.Prefers lE lN :=
  prefers_of_le h.le

theorem superior (h : ExitCap C lN lE R e base loss) (hgap : ∃ s, ∃ r ∈ R, e < loss s r) :
    C.Superior lE lN := by
  refine superior_of_paretoBetter ⟨h.le, ?_⟩
  obtain ⟨s, r, hr, hlt⟩ := hgap
  refine ⟨s, r, ?_⟩
  rw [h.stay s r hr, h.leave s r hr, min_eq_right hlt.le]
  linarith

theorem not_justified (h : ExitCap C lN lE R e base loss) (hE : lE ∈ C.feasible)
    (hgap : ∃ s, ∃ r ∈ R, e < loss s r) : ¬ C.Justified lN :=
  not_justified_of_superior hE (h.superior hgap)

theorem hirschman (h : ExitCap C lN lE R e base loss) {g : W.Being} (hg : W.actor g) (hR : R.Nonempty)
    (hbad : ∀ s, C.bad s g → ∀ r ∈ R, e < loss s r) : C.Superior lE lN := by
  obtain ⟨s, hs⟩ := exists_bad (C := C) hg
  obtain ⟨r, hr⟩ := hR
  exact h.superior ⟨s, r, hr, hbad s hs r hr⟩

theorem idle (h : ExitCap C lN lE R e base loss) (hlow : ∀ s, ∀ r ∈ R, loss s r ≤ e) :
    ¬ C.Superior lE lN := by
  refine not_superior_of_le fun s b => ?_
  by_cases hb : b ∈ R
  · rw [h.stay s b hb, h.leave s b hb, min_eq_left (hlow s b hb)]
  · rw [h.out s b hb]

end ExitCap

end Exit

section Errors

theorem loss_ratio {φ : ℝ → ℝ} (hφ : Chooser φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (φ 0 - φ (-a)) ≤ a * (φ 0 - φ (-b)) := by
  simpa only [zero_sub] using Chooser.drop_ratio hφ 0 ha hab

theorem err_le {φ : ℝ → ℝ} (hφ : Chooser φ) {q r a b : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hab : a ≤ b) (hm : q * a ≤ r * b) : q * (φ 0 - φ (-a)) ≤ r * (φ 0 - φ (-b)) := by
  have hD := Chooser.drop_ratio hφ 0 ha hab
  simp only [zero_sub] at hD
  have hB : 0 ≤ φ 0 - φ (-b) := sub_nonneg.2 (hφ.1 (by linarith))
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    simp
  · have k : b * (q * (φ 0 - φ (-a))) ≤ b * (r * (φ 0 - φ (-b))) := by
      nlinarith [mul_le_mul_of_nonneg_left hD hq, mul_le_mul_of_nonneg_right hm hB]
    exact le_of_mul_le_mul_left k hb

theorem spread_n {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℝ} (hn : 1 ≤ n) (g d : ℝ) :
    φ (g - n * d) + (n - 1) * φ g ≤ n * φ (g - d) := by
  have hn0 : 0 < n := by linarith
  have h := Chooser.jensen2 hφ (a := g - n * d) (b := g) (p := 1 / n) (by positivity)
    (by rw [div_le_one hn0]; exact hn)
  have e : 1 / n * (g - n * d) + (1 - 1 / n) * g = g - d := by field_simp; ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hn0.le
  have e2 : n * (1 / n * φ (g - n * d) + (1 - 1 / n) * φ g) = φ (g - n * d) + (n - 1) * φ g := by
    field_simp
  linarith

end Errors

end Contract

end Lex

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

def TRulesV9 (C : Contract W) (permits : C.Law → Prop) : List (Set C.Law) :=
  [TortureRule C permits]

theorem tRulesV9_eq_append (permits : C.Law → Prop) : TRulesV9 C permits = [] ++ [TortureRule C permits] := rfl

theorem orderL_nil (I : Institutions C) (t : ℝ) : OrderL C I t [] = Cascade C I t := by
  unfold OrderL Cascade cascadeFloor
  congr 1
  ext l
  exact justifiedRules_nil

theorem orderL_tRulesV9_eq_cascade (I : Institutions C) (t : ℝ) (permits : C.Law → Prop)
    (hdom : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l) :
    OrderL C I t (TRulesV9 C permits) = Cascade C I t := by
  rw [tRulesV9_eq_append, orderL_append_of_dominated I t [] (TortureRule C permits) fun l hl hn => by
    obtain ⟨l', hl', h1, h2⟩ := hdom l (ruleBase_nil (C := C) ▸ hl) (not_not.1 hn)
    exact ⟨l', ruleBase_nil (C := C) ▸ hl', h1, h2⟩]
  exact orderL_nil I t

theorem decisionL_tRulesV9_eq (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being)
    (hdom : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l) :
    DecisionL C I t (TRulesV9 C permits) task j E =
      filterOr C (Cascade C I t) (Unbeaten C (electorate C task j E) (Cascade C I t)) := by
  unfold DecisionL
  rw [orderL_tRulesV9_eq_cascade I t permits hdom]

theorem orderL_tRulesV9_mem {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV9 C permits)) (hex : ∃ l' ∈ C.feasible, ¬ permits l') : ¬ permits l := by
  obtain ⟨l', hl', h'⟩ := hex
  exact orderL_mem_rules h ⟨l', hl', fun R hR => by
    simp only [TRulesV9, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact h'⟩ (TortureRule C permits) (by simp [TRulesV9])

theorem not_mem_orderL_tRulesV9_of_superior {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hp : ¬ permits l') (hs : C.Superior l' l) : l ∉ OrderL C I t (TRulesV9 C permits) := by
  intro h
  have hj : JustifiedRules C (TRulesV9 C permits) l := orderL_subset I t _ h
  exact hj.2.2 l' hl' (mem_ruleBase_of_all hl' fun R hR => by
    simp only [TRulesV9, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact hp) hs

theorem orderL_tRulesV9_freedom {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV9 C permits))
    (hF : ∃ l' ∈ stepSuffering C {l | JustifiedRules C (TRulesV9 C permits) l},
      WeighedFreedomStrict C I.competent I.lift l') :
    WeighedFreedomStrict C I.competent I.lift l :=
  stepFloor_freedom hF h

theorem mem_orderL_tRulesV9 {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law} (hj : C.Justified l)
    (hp : ¬ permits l) (h0 : VeiledProtects C l) (h1 : WeighedFreedomStrict C I.competent I.lift l)
    (h2 : CheckedC C I.holder I.toControl l) (h3 : EqualRightsAmong C (AlikeV C) l) (h4 : Floor C t l) :
    l ∈ OrderL C I t (TRulesV9 C permits) :=
  mem_stepFloor (justifiedRules_of_justified hj fun R hR => by
    simp only [TRulesV9, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact hp) h0 h1 h2 h3 h4

end Contract

end Lex

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

def TRules (_C : Contract W) (_permits : _C.Law → Prop) : List (Set _C.Law) :=
  []

theorem tRules_eq_nil (permits : C.Law → Prop) : TRules C permits = [] := rfl

theorem orderL_tRules (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) :
    OrderL C I t (TRules C permits) = Cascade C I t :=
  orderL_nil I t

theorem decisionL_tRules (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) :
    DecisionL C I t (TRules C permits) task j E =
      filterOr C (Cascade C I t) (Unbeaten C (electorate C task j E) (Cascade C I t)) := by
  unfold DecisionL
  rw [orderL_tRules]

theorem orderL_tRulesV9_eq_tRules (I : Institutions C) (t : ℝ) (permits : C.Law → Prop)
    (hdom : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l) :
    OrderL C I t (TRulesV9 C permits) = OrderL C I t (TRules C permits) := by
  rw [orderL_tRulesV9_eq_cascade I t permits hdom, orderL_tRules]

theorem orderL_tRules_no_torture {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law}
    (hdom : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, C.Superior l' l)
    (h : l ∈ OrderL C I t (TRules C permits)) : ¬ permits l := fun hp => by
  have hj := cascade_justified (orderL_tRules I t permits ▸ h)
  obtain ⟨l', hl', hs⟩ := hdom l hj.1 hp
  exact hj.2 l' hl' hs

theorem not_mem_orderL_tRules_of_superior {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l l' : C.Law}
    (hl' : l' ∈ C.feasible) (hs : C.Superior l' l) : l ∉ OrderL C I t (TRules C permits) := fun h =>
  (cascade_justified (orderL_tRules I t permits ▸ h)).2 l' hl' hs

theorem orderL_tRules_suffering {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRules C permits)) (h1 : ∃ l', C.Justified l' ∧ VeiledProtects C l') :
    VeiledProtects C l :=
  cascade_suffering h1 (orderL_tRules I t permits ▸ h)

theorem orderL_tRules_freedom {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRules C permits))
    (hF : ∃ l' ∈ stepSuffering C {l | JustifiedRules C (TRules C permits) l},
      WeighedFreedomStrict C I.competent I.lift l') :
    WeighedFreedomStrict C I.competent I.lift l :=
  stepFloor_freedom hF h

theorem mem_orderL_tRules {I : Institutions C} {t : ℝ} {permits : C.Law → Prop} {l : C.Law} (hj : C.Justified l)
    (h0 : VeiledProtects C l) (h1 : WeighedFreedomStrict C I.competent I.lift l)
    (h2 : CheckedC C I.holder I.toControl l) (h3 : EqualRightsAmong C (AlikeV C) l) (h4 : Floor C t l) :
    l ∈ OrderL C I t (TRules C permits) :=
  mem_stepFloor (justifiedRules_of_justified hj fun R hR => by simp [TRules] at hR) h0 h1 h2 h3 h4

end Contract

end Lex

namespace Lex

namespace MinCascade

variable {α : Type*}

def Dom (Ps : List (α → Prop)) (a b : α) : Prop :=
  (∀ P ∈ Ps, P a → P b) ∧ ∃ P ∈ Ps, P b ∧ ¬ P a

def undom (Ps : List (α → Prop)) (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, ¬ Dom Ps a b}

end MinCascade

namespace Contract

variable {W : World} (C : Contract W)

def ExcusedV (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l l' : C.Law) : Prop :=
  PrefersP C (A (C.welfare l)) (A (C.welfare l'))

def SufferingTest (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ S, SuperiorP C (A (negS C l')) (A (negS C l)) → ExcusedV C A l l'

def RightsTest (l : C.Law) : Prop := AlikeReading.RightsTestR C id l

theorem rightsTestR_id : AlikeReading.RightsTestR C id = RightsTest C := rfl

variable {C} in

theorem RightsTest.toR {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} (h : RightsTest C l) :
    AlikeReading.RightsTestR C A l := AlikeReading.rightsTestR_of_id h

theorem not_rightsTest_of_alike {l : C.Law} {r : W.Right} {b b' : W.Being} (hal : AlikeAt C id l b b')
    (hb : W.capable b r) (hb' : W.capable b' r) (h : C.holds l b r) (h' : ¬ C.holds l b' r) : ¬ RightsTest C l :=
  fun hR => h' ((hR r b b' hb hb' hal).1 h)

theorem not_alikeV_of_isEmpty {b b' : W.Being}
    (h : IsEmpty (AlikeReading.ObsMatch (AlikeReading.obsE C) (AlikeReading.obsE C)
      (@Equiv.swap _ (fun _ _ => Classical.propDecidable _) b b'))) : ¬ AlikeV C b b' :=
  fun ⟨_, _, ⟨m⟩⟩ => h.false (m.map Prod.fst)

open Classical in

theorem not_alikeV_of_fixed_power {b b' : W.Being} (pw : C.State → Domain → W.Being → ℝ)
    (hpw : ∀ l ∈ C.feasible, ∀ s d c, C.power l s d (.inl c) = pw s d c) (hconst : ∀ s s' d c, pw s d c = pw s' d c)
    (hdiff : ∃ s d, pw s d b ≠ pw s d b') (hne : C.feasible.Nonempty) : ¬ AlikeV C b b' := by
  rintro ⟨_, _, ⟨m⟩⟩
  obtain ⟨s, d, hd⟩ := hdiff
  obtain ⟨l, hl⟩ := hne
  obtain ⟨l', hl', h⟩ := m.fwd l hl
  obtain ⟨s', hs⟩ := m.symm.exists_left s
  have := congrFun (congrArg (·.1.2) (h.obs s s' hs b)) d
  simp only [AlikeReading.obsE] at this
  rw [hpw l' hl', hpw l hl, Equiv.swap_apply_left, hconst s' s] at this
  exact hd this

theorem ExactLift.same {l l₁ l₂ : C.Law} {b : W.Being} {x : W.Liberty} (h₁ : ExactLift C l b x l₁)
    (h₂ : ExactLift C l b x l₂) : SameProvisions C l₁ l₂ where
  free_eq c y := by
    by_cases hc : c = b ∧ y = x
    · obtain ⟨rfl, rfl⟩ := hc; exact iff_of_true h₁.frees h₂.frees
    · rw [h₁.free_else c y hc, h₂.free_else c y hc]
  holds_eq c r := by rw [h₁.holds_eq, h₂.holds_eq]
  checks_eq o o' := by rw [h₁.checks_eq, h₂.checks_eq]
  needs_eq a := by rw [h₁.needs_eq, h₂.needs_eq]
  assigned_eq t := by rw [h₁.assigned_eq, h₂.assigned_eq]
  inForce_eq m := by rw [h₁.inForce_eq, h₂.inForce_eq]

theorem ExactLift.welfare_eq (hP : ProvisionsComplete C) {l l₁ l₂ : C.Law} {b : W.Being} {x : W.Liberty}
    (hf₁ : l₁ ∈ C.feasible) (hf₂ : l₂ ∈ C.feasible) (h₁ : ExactLift C l b x l₁) (h₂ : ExactLift C l b x l₂) :
    C.welfare l₁ = C.welfare l₂ :=
  hP l₁ hf₁ l₂ hf₂ (h₁.same C h₂)

theorem judged_congr {compt : C.State → W.Being → Prop} {l l₁ l₂ : C.Law} {b : W.Being}
    (h : C.welfare l₁ = C.welfare l₂) : judged C compt l l₁ b = judged C compt l l₂ b := by
  unfold judged; rw [h]

def FreedomTest (compt : C.State → W.Being → Prop) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ExactLift C l b x l' →
    ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt l l' b) < C.value T id l

theorem freedomTest_of_free {compt : C.State → W.Being → Prop} {l : C.Law} (h : ∀ b x, C.free l b x) :
    FreedomTest C compt l := fun b x hx => absurd (h b x) hx

theorem not_exactLift_self {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) :
    ¬ ExactLift C l b x l := fun h => hx h.frees

theorem weighedFreedomStrict_iff_freedomTest (hP : ProvisionsComplete C) {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    (hex : ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → ExactLift C l b x (lift l b x))
    (hto : ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ExactLift C l b x l' → lift l b x ∈ C.feasible) :
    WeighedFreedomStrict C compt lift l ↔ FreedomTest C compt l := by
  constructor
  · intro h b x hx l' hl' he
    have hf := hto b x hx l' hl' he
    have hw := ExactLift.welfare_eq C hP hf hl' (hex b x hx hf) he
    have := h b x hx hf
    rwa [judged_congr C (compt := compt) (l := l) (b := b) hw] at this
  · intro h b x hx hf
    exact h b x hx _ hf (hex b x hx hf)

theorem weighedFreedomStrict_lift_iff (I : Liberties C) (hP : ProvisionsComplete C)
    {compt : C.State → W.Being → Prop} {l : C.Law} (hl : l ∈ C.feasible) :
    WeighedFreedomStrict C compt I.lift l ↔ FreedomTest C compt l :=
  weighedFreedomStrict_iff_freedomTest C hP (I.exact l) fun b x => I.feasible_of_exact l b x hl

theorem not_alikeV_of_chance {b b' : W.Being} (h : C.chance b ≠ C.chance b') : ¬ AlikeV C b b' :=
  fun hal => h hal.1

theorem not_alikeV_of_capable {b b' : W.Being} {r : W.Right} (h : W.capable b r) (h' : ¬ W.capable b' r) :
    ¬ AlikeV C b b' :=
  fun hal => h' ((hal.2.1 r).1 h)

open Classical in

def SwapOf.refl (b : W.Being) : SwapOf C b b where
  act := Equiv.refl _
  τ := Equiv.refl _
  prob_τ _ := rfl
  capable_σ _ := Iff.rfl
  feasible_act _ := Iff.rfl
  welfare_act _ _ _ := by simp
  suffering_act _ _ _ := by simp
  holds_act _ _ _ := by simp
  power_act _ _ _ _ := by simp

theorem alikeV_refl (b : W.Being) : AlikeV C b b := AlikeReading.alikeO_refl b

theorem equalRightsAmong_mono {al al' : W.Being → W.Being → Prop} (hle : ∀ b b', al' b b' → al b b') {l : C.Law}
    (h : EqualRightsAmong C al l) : EqualRightsAmong C al' l :=
  fun r b b' hb hb' ha => h r b b' hb hb' (hle b b' ha)

theorem rightsTest_of_same_holds {l : C.Law} (h : ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)) :
    RightsTest C l :=
  fun r b b' hb hb' _ => h r b b' hb hb'

def odTests (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ) :
    List (C.Law → Prop) :=
  [SufferingTest C A S, FreedomTest C compt, AlikeReading.RightsTestR C A, Floor C t]

def OrderOfDecision (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law :=
  MinCascade.undom (odTests C A S compt t) S

end Contract

end Lex
