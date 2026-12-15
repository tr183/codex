import Lex.Suffering
import Lex.General.Cascade

open Filter

namespace Lex.ChoiceConsistency

section Abstract

variable {α : Type*}

def maxOn (r : α → α → Prop) (M : Set α) : Set α := {x | x ∈ M ∧ ∀ y ∈ M, ¬ r y x}

def fallback (S : Set α) (P : α → Prop) : Set α := {x | x ∈ S ∧ (P x ∨ ∀ y ∈ S, ¬ P y)}

def SenAlpha (Ch : Set α → Set α) : Prop :=
  ∀ M N : Set α, N.Finite → M ⊆ N → ∀ x ∈ M, x ∈ Ch N → x ∈ Ch M

def SenBeta (Ch : Set α → Set α) : Prop :=
  ∀ M N : Set α, N.Finite → M ⊆ N → ∀ x ∈ Ch M, ∀ y ∈ Ch M, x ∈ Ch N → y ∈ Ch N

def PathIndep (Ch : Set α → Set α) : Prop :=
  ∀ M N : Set α, M.Finite → N.Finite → Ch (M ∪ N) = Ch (Ch M ∪ Ch N)

def WARP (Ch : Set α → Set α) : Prop :=
  ∀ M N : Set α, N.Finite → M ⊆ N → (Ch N ∩ M).Nonempty → Ch M = Ch N ∩ M

def Rationalizable (Ch : Set α → Set α) : Prop :=
  ∃ R : α → α → Prop, (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y ∨ R y x) ∧
    ∀ M : Set α, M.Finite → Ch M = {x | x ∈ M ∧ ∀ y ∈ M, R x y}

def Outcast (Ch : Set α → Set α) : Prop :=
  ∀ M N : Set α, N.Finite → M ⊆ N → Ch N ⊆ M → Ch M = Ch N

theorem maxOn_subset (r : α → α → Prop) (M : Set α) : maxOn r M ⊆ M := fun _ h => h.1

theorem fallback_subset (S : Set α) (P : α → Prop) : fallback S P ⊆ S := fun _ h => h.1

theorem fallback_of_exists {S : Set α} {P : α → Prop} (h : ∃ y ∈ S, P y) {x : α} (hx : x ∈ fallback S P) : P x :=
  hx.2.resolve_right fun hn => by obtain ⟨y, hy, hp⟩ := h; exact hn y hy hp

theorem fallback_eq_of_exists {S : Set α} {P : α → Prop} (h : ∃ y ∈ S, P y) : fallback S P = {x | x ∈ S ∧ P x} := by
  ext x
  exact ⟨fun hx => ⟨hx.1, fallback_of_exists h hx⟩, fun hx => ⟨hx.1, Or.inl hx.2⟩⟩

theorem fallback_eq_of_not {S : Set α} {P : α → Prop} (h : ¬ ∃ y ∈ S, P y) : fallback S P = S := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, Or.inr fun y hy hp => h ⟨y, hy, hp⟩⟩⟩

theorem warp_of_rationalizable {Ch : Set α → Set α} (h : Rationalizable Ch) : WARP Ch := by
  obtain ⟨R, htr, -, hCh⟩ := h
  intro M N hN hMN ⟨a, haN, haM⟩
  rw [hCh M (hN.subset hMN)]
  rw [hCh N hN] at haN ⊢
  ext x
  constructor
  · rintro ⟨hxM, hx⟩
    exact ⟨⟨hMN hxM, fun y hy => htr _ _ _ (hx a haM) (haN.2 y hy)⟩, hxM⟩
  · rintro ⟨⟨-, hx⟩, hxM⟩
    exact ⟨hxM, fun y hy => hx y (hMN hy)⟩

theorem alpha_of_warp {Ch : Set α → Set α} (h : WARP Ch) : SenAlpha Ch := by
  intro M N hN hMN x hxM hxN
  rw [h M N hN hMN ⟨x, hxN, hxM⟩]
  exact ⟨hxN, hxM⟩

theorem beta_of_warp {Ch : Set α → Set α} (h : WARP Ch) (hsub : ∀ M, Ch M ⊆ M) : SenBeta Ch := by
  intro M N hN hMN x hx y hy hxN
  have hE := h M N hN hMN ⟨x, hxN, hsub M hx⟩
  rw [hE] at hy
  exact hy.1

theorem pathIndep_of_warp {Ch : Set α → Set α} (h : WARP Ch) (hsub : ∀ M, Ch M ⊆ M)
    (hne : ∀ M : Set α, M.Finite → M.Nonempty → (Ch M).Nonempty) : PathIndep Ch := by
  intro M N hM hN
  have hU : (M ∪ N).Finite := hM.union hN
  have hK : Ch M ∪ Ch N ⊆ M ∪ N := Set.union_subset_union (hsub M) (hsub N)
  rcases (M ∪ N).eq_empty_or_nonempty with he | hne'
  · have hM0 : M = ∅ := Set.eq_empty_of_subset Set.subset_union_left he
    have hN0 : N = ∅ := Set.eq_empty_of_subset Set.subset_union_right he
    have h1 : Ch M ∪ Ch N = ∅ := Set.eq_empty_of_subset hK he
    rw [he, h1]
  obtain ⟨a, ha⟩ := hne _ hU hne'

  have key : ∀ (P : Set α), P ⊆ M ∪ N → ∀ x ∈ Ch (M ∪ N), x ∈ P → x ∈ Ch P := fun P hP x hx hxP =>
    (alpha_of_warp h) P (M ∪ N) hU hP x hxP hx
  have hA : Ch (M ∪ N) ⊆ Ch M ∪ Ch N := by
    intro x hx
    rcases hsub _ hx with hxM | hxN
    · exact Or.inl (key M Set.subset_union_left x hx hxM)
    · exact Or.inr (key N Set.subset_union_right x hx hxN)
  have hE := h (Ch M ∪ Ch N) (M ∪ N) hU hK ⟨a, ha, hA ha⟩
  rw [hE]
  exact (Set.inter_eq_left.2 hA).symm

theorem not_alpha_of_binary_cycle {Ch : Set α → Set α} {a b c : α} (hab : Ch {a, b} = {a}) (hbc : Ch {b, c} = {b})
    (hca : Ch {c, a} = {c}) (hsub : Ch {a, b, c} ⊆ {a, b, c}) (hne : (Ch {a, b, c}).Nonempty)
    (hdab : a ≠ b) (hdbc : b ≠ c) (hdca : c ≠ a) : ¬ SenAlpha Ch := by
  intro hα
  obtain ⟨x, hx⟩ := hne
  have hfin : ({a, b, c} : Set α).Finite := Set.toFinite _
  rcases hsub hx with h | h | h
  · rw [h] at hx
    have := hα {c, a} {a, b, c} hfin (by intro y hy; rcases hy with rfl | rfl <;> simp) a (by simp) hx
    rw [hca] at this
    exact hdca (Set.mem_singleton_iff.1 this).symm
  · rw [h] at hx
    have := hα {a, b} {a, b, c} hfin (by intro y hy; rcases hy with rfl | rfl <;> simp) b (by simp) hx
    rw [hab] at this
    exact hdab (Set.mem_singleton_iff.1 this).symm
  · rw [h] at hx
    have := hα {b, c} {a, b, c} hfin (by intro y hy; rcases hy with rfl | rfl <;> simp) c (by simp) hx
    rw [hbc] at this
    exact hdbc (Set.mem_singleton_iff.1 this).symm

section Order

theorem transGen_of_trans {r : α → α → Prop} (htr : ∀ a b c, r a b → r b c → r a c) {a b : α}
    (h : Relation.TransGen r a b) : r a b := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact htr _ _ _ ih h

variable {r : α → α → Prop}

theorem exists_max_above (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {S : Set α} (hS : S.Finite)
    {x : α} (hx : x ∈ S) : ∃ m ∈ maxOn r S, m = x ∨ r m x := by
  classical
  suffices H : ∀ n : ℕ, ∀ x ∈ S, (hS.toFinset.filter (fun y => r y x)).card = n → ∃ m ∈ maxOn r S, m = x ∨ r m x from
    H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    by_cases hm : ∀ y ∈ S, ¬ r y x
    · exact ⟨x, ⟨hx, hm⟩, Or.inl rfl⟩
    · push Not at hm
      obtain ⟨y, hyS, hyx⟩ := hm
      have hlt : (hS.toFinset.filter (fun z => r z y)).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hz ⊢
          exact ⟨hz.1, htr _ _ _ hz.2 hyx⟩
        · have hy : y ∈ hS.toFinset.filter (fun z => r z x) := by simp [hyS, hyx]
          have := hsub hy
          simp only [Finset.mem_filter] at this
          exact hirr y this.2
      obtain ⟨m, hm, hmy⟩ := ih _ hlt y hyS rfl
      refine ⟨m, hm, Or.inr ?_⟩
      rcases hmy with rfl | h'
      · exact hyx
      · exact htr _ _ _ h' hyx

theorem maxOn_nonempty (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {S : Set α} (hS : S.Finite)
    (hne : S.Nonempty) : (maxOn r S).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, -⟩ := exists_max_above htr hirr hS hx
  exact ⟨m, hm⟩

theorem maxOn_alpha : SenAlpha (maxOn r) :=
  fun _ _ _ hMN _ hxM hxN => ⟨hxM, fun y hy => hxN.2 y (hMN hy)⟩

theorem maxOn_eq_of_superset (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {M N : Set α}
    (hN : N.Finite) (hMN : M ⊆ N) (hJ : maxOn r N ⊆ M) : maxOn r M = maxOn r N := by
  ext x
  refine ⟨fun hx => ⟨hMN hx.1, fun y hy hyx => ?_⟩, fun hx => maxOn_alpha M N hN hMN x (hJ hx) hx⟩
  obtain ⟨m, hm, hmy⟩ := exists_max_above htr hirr hN hy
  have hmx : r m x := by rcases hmy with rfl | h; exacts [hyx, htr _ _ _ h hyx]
  exact hx.2 m (hJ hm) hmx

theorem maxOn_pathIndep (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) : PathIndep (maxOn r) := by
  intro M N hM hN
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    have hx' : x ∈ maxOn r M ∪ maxOn r N := by
      rcases hx with hxM | hxN
      · exact Or.inl ⟨hxM, fun y hy => hmax y (Or.inl hy)⟩
      · exact Or.inr ⟨hxN, fun y hy => hmax y (Or.inr hy)⟩
    exact ⟨hx', fun y hy => hmax y (Set.union_subset_union (maxOn_subset r M) (maxOn_subset r N) hy)⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨Set.union_subset_union (maxOn_subset r M) (maxOn_subset r N) hx, fun y hy hyx => ?_⟩
    rcases hy with hyM | hyN
    · obtain ⟨m, hm, hmy⟩ := exists_max_above htr hirr hM hyM
      have : r m x := by rcases hmy with rfl | h; exacts [hyx, htr _ _ _ h hyx]
      exact hmax m (Or.inl hm) this
    · obtain ⟨m, hm, hmy⟩ := exists_max_above htr hirr hN hyN
      have : r m x := by rcases hmy with rfl | h; exacts [hyx, htr _ _ _ h hyx]
      exact hmax m (Or.inr hm) this

theorem maxOn_warp_pair {M N : Set α} (hneg : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, r y x → r y z ∨ r z x) (hMN : M ⊆ N)
    (hne : (maxOn r N ∩ M).Nonempty) : maxOn r M = maxOn r N ∩ M := by
  obtain ⟨a, haN, haM⟩ := hne
  ext x
  constructor
  · intro hx
    refine ⟨⟨hMN hx.1, fun y hy hyx => ?_⟩, hx.1⟩
    rcases hneg x (hMN hx.1) y hy a (hMN haM) hyx with hya | hax
    · exact haN.2 y hy hya
    · exact hx.2 a haM hax
  · rintro ⟨hxN, hxM⟩
    exact ⟨hxM, fun y hy => hxN.2 y (hMN hy)⟩

theorem maxOn_warp (hneg : ∀ x y z, r y x → r y z ∨ r z x) : WARP (maxOn r) :=
  fun _ _ _ hMN hne => maxOn_warp_pair (fun x _ y _ z _ => hneg x y z) hMN hne

theorem fallback_warp {Ch : Set α → Set α} (h : WARP Ch) (P : α → Prop) :
    WARP fun M => fallback (Ch M) P := by
  intro M N hN hMN hne
  obtain ⟨z, hzF, hzM⟩ := hne
  have hE : Ch M = Ch N ∩ M := h M N hN hMN ⟨z, hzF.1, hzM⟩
  show fallback (Ch M) P = fallback (Ch N) P ∩ M
  rw [hE]
  by_cases hex : ∃ y ∈ Ch N, P y
  · have hz : P z := fallback_of_exists hex hzF
    rw [fallback_eq_of_exists hex, fallback_eq_of_exists (S := Ch N ∩ M) (P := P) ⟨z, ⟨hzF.1, hzM⟩, hz⟩]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  · rw [fallback_eq_of_not hex, fallback_eq_of_not fun ⟨y, hy, hp⟩ => hex ⟨y, hy.1, hp⟩]

def lexr (r : α → α → Prop) (P : α → Prop) (y x : α) : Prop := r y x ∨ (P y ∧ ¬ P x)

theorem lexr_trans (htr : ∀ a b c, r a b → r b c → r a c) {P : α → Prop} (hup : ∀ x y, r y x → P x → P y) :
    ∀ a b c, lexr r P a b → lexr r P b c → lexr r P a c := by
  rintro a b c (hab | ⟨hPa, hPb⟩) (hbc | ⟨hPb', hPc⟩)
  · exact Or.inl (htr _ _ _ hab hbc)
  · exact Or.inr ⟨hup b a hab hPb', hPc⟩
  · exact Or.inr ⟨hPa, fun hPc => hPb (hup c b hbc hPc)⟩
  · exact absurd hPb' hPb

theorem lexr_irrefl (hirr : ∀ a, ¬ r a a) (P : α → Prop) : ∀ a, ¬ lexr r P a a := by
  rintro a (h | ⟨h1, h2⟩)
  exacts [hirr a h, h2 h1]

theorem fallback_maxOn_eq (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {P : α → Prop}
    (hup : ∀ x y, r y x → P x → P y) {M : Set α} (hM : M.Finite) :
    fallback (maxOn r M) P = maxOn (lexr r P) M := by
  ext x
  constructor
  · rintro ⟨hx, hP | hnone⟩
    · exact ⟨hx.1, fun y hy => by rintro (h | ⟨-, h⟩); exacts [hx.2 y hy h, h hP]⟩
    · refine ⟨hx.1, fun y hy => ?_⟩
      rintro (h | ⟨hPy, -⟩)
      · exact hx.2 y hy h
      · obtain ⟨m, hm, hmy⟩ := exists_max_above htr hirr hM hy
        have : P m := by rcases hmy with rfl | h; exacts [hPy, hup y m h hPy]
        exact hnone m hm this
  · rintro ⟨hxM, hx⟩
    refine ⟨⟨hxM, fun y hy h => hx y hy (Or.inl h)⟩, ?_⟩
    by_cases hP : P x
    · exact Or.inl hP
    · exact Or.inr fun y hy hPy => hx y hy.1 (Or.inr ⟨hPy, hP⟩)

theorem fallback_maxOn_alpha (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {P : α → Prop}
    (hup : ∀ x y, r y x → P x → P y) : SenAlpha fun M => fallback (maxOn r M) P := by
  intro M N hN hMN x hxM hxN
  have hxN' : x ∈ fallback (maxOn r N) P := hxN
  show x ∈ fallback (maxOn r M) P
  rw [fallback_maxOn_eq htr hirr hup (hN.subset hMN)]
  rw [fallback_maxOn_eq htr hirr hup hN] at hxN'
  exact maxOn_alpha M N hN hMN x hxM hxN'

theorem fallback_maxOn_pathIndep (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {P : α → Prop}
    (hup : ∀ x y, r y x → P x → P y) : PathIndep fun M => fallback (maxOn r M) P := by
  intro M N hM hN
  have hK : (fallback (maxOn r M) P ∪ fallback (maxOn r N) P).Finite :=
    (hM.subset ((fallback_subset _ _).trans (maxOn_subset _ _))).union
      (hN.subset ((fallback_subset _ _).trans (maxOn_subset _ _)))
  show fallback (maxOn r (M ∪ N)) P = fallback (maxOn r (fallback (maxOn r M) P ∪ fallback (maxOn r N) P)) P
  rw [fallback_maxOn_eq htr hirr hup (hM.union hN), fallback_maxOn_eq htr hirr hup hK,
    fallback_maxOn_eq htr hirr hup hM, fallback_maxOn_eq htr hirr hup hN]
  exact maxOn_pathIndep (lexr_trans htr hup) (lexr_irrefl hirr P) M N hM hN

theorem alpha_maxOn_unbeaten (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {B : α → α → Prop}
    {M N : Set α} (hN : N.Finite) (hMN : M ⊆ N)
    (hBtr : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, B a b → B b c → B a c) (hBirr : ∀ a ∈ N, ¬ B a a)
    (hBneg : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, B y x → B y z ∨ B z x) (hrev : ∀ x ∈ N, ∀ y ∈ N, r x y → ¬ B y x)
    {x : α} (hxM : x ∈ M) (hx : x ∈ fallback (maxOn r N) fun l => ∀ y ∈ maxOn r N, ¬ B y l) :
    x ∈ fallback (maxOn r M) fun l => ∀ y ∈ maxOn r M, ¬ B y l := by
  have hJN : (maxOn r N).Finite := hN.subset (maxOn_subset _ _)

  have hbind : ∃ y ∈ maxOn r N, ∀ z ∈ maxOn r N, ¬ B z y := by
    obtain ⟨m, hm, -⟩ := exists_max_above (r := fun a b => B a b ∧ a ∈ N ∧ b ∈ N)
      (fun a b c h1 h2 => ⟨hBtr a h1.2.1 b h1.2.2 c h2.2.2 h1.1 h2.1, h1.2.1, h2.2.2⟩)
      (fun a h => hBirr a h.2.1 h.1) hJN hx.1
    exact ⟨m, hm.1, fun z hz hzm => hm.2 z hz
      (show B z m ∧ z ∈ N ∧ m ∈ N from ⟨hzm, maxOn_subset _ _ hz, maxOn_subset _ _ hm.1⟩)⟩
  have hxu : ∀ y ∈ maxOn r N, ¬ B y x := fallback_of_exists hbind hx
  refine ⟨maxOn_alpha M N hN hMN x hxM hx.1, Or.inl fun w hw hwx => ?_⟩
  have hwN : w ∈ N := hMN hw.1
  obtain ⟨z, hz, hzw⟩ := exists_max_above htr hirr hN hwN
  rcases hzw with rfl | hzw
  · exact hxu z hz hwx
  · rcases hBneg x (hMN hxM) w hwN z hz.1 hwx with hwz | hzx
    · exact hrev z hz.1 w hwN hzw hwz
    · exact hxu z hz hzx

theorem unbeaten_maxOn_eq (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {B : α → α → Prop}
    {M : Set α} (hM : M.Finite) (hBtr : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, B a b → B b c → B a c)
    (hBirr : ∀ a ∈ M, ¬ B a a) (href : ∀ x ∈ M, ∀ y ∈ M, r x y → B x y) :
    fallback (maxOn r M) (fun l => ∀ y ∈ maxOn r M, ¬ B y l) = maxOn B M := by
  have hJ : (maxOn r M).Finite := hM.subset (maxOn_subset _ _)
  have hBM : ∀ a b c, (B a b ∧ a ∈ M ∧ b ∈ M) → (B b c ∧ b ∈ M ∧ c ∈ M) → (B a c ∧ a ∈ M ∧ c ∈ M) :=
    fun a b c h1 h2 => ⟨hBtr a h1.2.1 b h1.2.2 c h2.2.2 h1.1 h2.1, h1.2.1, h2.2.2⟩
  have hBi : ∀ a, ¬ (B a a ∧ a ∈ M ∧ a ∈ M) := fun a h => hBirr a h.2.1 h.1
  ext x
  constructor
  · intro hx
    have hbind : ∃ y ∈ maxOn r M, ∀ z ∈ maxOn r M, ¬ B z y := by
      obtain ⟨m, hm, -⟩ := exists_max_above hBM hBi hJ hx.1
      exact ⟨m, hm.1, fun z hz hzm => hm.2 z hz
        (show B z m ∧ z ∈ M ∧ m ∈ M from ⟨hzm, maxOn_subset _ _ hz, maxOn_subset _ _ hm.1⟩)⟩
    have hxu := fallback_of_exists hbind hx
    refine ⟨hx.1.1, fun y hy hyx => ?_⟩
    obtain ⟨z, hz, hzy⟩ := exists_max_above htr hirr hM hy
    rcases hzy with rfl | hzy
    · exact hxu z hz hyx
    · exact hxu z hz (hBtr z hz.1 y hy x hx.1.1 (href z hz.1 y hy hzy) hyx)
  · intro hx
    exact ⟨⟨hx.1, fun y hy hyx => hx.2 y hy (href y hy x hx.1 hyx)⟩,
      Or.inl fun y hy => hx.2 y (maxOn_subset _ _ hy)⟩

theorem warp_maxOn_unbeaten (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {B : α → α → Prop}
    (hBtr : ∀ a b c, B a b → B b c → B a c) (hBirr : ∀ a, ¬ B a a) (hBneg : ∀ x y z, B y x → B y z ∨ B z x)
    (href : ∀ x y, r x y → B x y) :
    WARP fun M => fallback (maxOn r M) (fun l => ∀ y ∈ maxOn r M, ¬ B y l) := by
  intro M N hN hMN hne
  have e : ∀ K : Set α, K.Finite →
      fallback (maxOn r K) (fun l => ∀ y ∈ maxOn r K, ¬ B y l) = maxOn B K := fun K hK =>
    unbeaten_maxOn_eq htr hirr hK (fun a _ b _ c _ => hBtr a b c) (fun a _ => hBirr a) (fun x _ y _ => href x y)
  simp only [e N hN, e M (hN.subset hMN)] at hne ⊢
  exact maxOn_warp hBneg M N hN hMN hne

end Order

end Abstract

section Contract

open Contract

variable {W : World} {C : Contract W}

theorem filterOr_eq_fallback (S : Set C.Law) (P : C.Law → Prop) : filterOr C S P = fallback S P := rfl

def JustOn (C : Contract W) (M : Set C.Law) : Set C.Law := maxOn C.Superior M

def VPOn (C : Contract W) (M : Set C.Law) (l : C.Law) : Prop :=
  ∀ l' ∈ M, VSuperior C l' l → ConsentExcused C l l'

def WFSOn (C : Contract W) (M : Set C.Law) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → lift l b x ∈ M →
    ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt l (lift l b x) b) < C.value T id l

def CheckedCOn (C : Contract W) (M : Set C.Law) (holder : C.Office → W.Being) (K : Control C) (l : C.Law) : Prop :=
  (∀ o, ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
  (∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
  (∀ d, ¬ ∃ l' ∈ M, C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
  (∀ d (H : Finset (W.Being ⊕ W.Entity)), ¬ ∃ l' ∈ M, LessConcentratedC C K H d l' l ∧ C.Superior l' l)

def s1On (C : Contract W) (M : Set C.Law) : Set C.Law := filterOr C (JustOn C M) (VPOn C M)

def s2On (C : Contract W) (I : Institutions C) (M : Set C.Law) : Set C.Law :=
  filterOr C (s1On C M) (WFSOn C M I.competent I.lift)

def s3On (C : Contract W) (I : Institutions C) (M : Set C.Law) : Set C.Law :=
  filterOr C (s2On C I M) (CheckedCOn C M I.holder I.toControl)

def s4On (C : Contract W) (I : Institutions C) (M : Set C.Law) : Set C.Law :=
  filterOr C (s3On C I M) fun l => EqualRightsAmong C (Alike C l) l

def cascadeOn (C : Contract W) (I : Institutions C) (t : ℝ) (M : Set C.Law) : Set C.Law :=
  filterOr C (s4On C I M) (Floor C t)

def choiceOn (C : Contract W) (I : Institutions C) (t : ℝ) (V : Finset W.Being) (M : Set C.Law) : Set C.Law :=
  filterOr C (cascadeOn C I t M) (Unbeaten C V (cascadeOn C I t M))

def Beats (C : Contract W) (V : Finset W.Being) (y x : C.Law) : Prop := 0 < margin C V y x

theorem beats_irrefl {V : Finset W.Being} (a : C.Law) : ¬ Beats C V a a := by
  unfold Beats
  have := margin_swap (C := C) V a a
  linarith

theorem beats_asymm {V : Finset W.Being} {a b : C.Law} (h : Beats C V a b) : ¬ Beats C V b a := by
  unfold Beats at *
  have := margin_swap (C := C) V a b
  linarith

theorem cascadeOn_feasible (I : Institutions C) (t : ℝ) : cascadeOn C I t C.feasible = C.Cascade I t := rfl

theorem choiceOn_feasible (I : Institutions C) (t : ℝ) (task : C.Task) (j : C.Level) (E : Finset W.Being) :
    choiceOn C I t (electorate C task j E) C.feasible = DecisionL C I t [] task j E := by
  unfold DecisionL
  rw [orderL_nil]
  rfl

theorem choiceOn_feasible_tRules (I : Institutions C) (t : ℝ) (permits : C.Law → Prop) (task : C.Task) (j : C.Level)
    (E : Finset W.Being) :
    choiceOn C I t (electorate C task j E) C.feasible = DecisionL C I t (TRules C permits) task j E := by
  rw [decisionL_tRules]
  rfl

def menuC (C : Contract W) (M : Set C.Law) (hM : ∀ l m, l ∈ M → C.inForce l m → C.without l m ∈ M) :
    Contract W :=
  { C with feasible := M, without_feasible := hM }

theorem justOn_eq_menu (M : Set C.Law) (hM : ∀ l m, l ∈ M → C.inForce l m → C.without l m ∈ M) :
    JustOn C M = {l | (menuC C M hM).Justified l} := rfl

theorem vpOn_iff_menu (M : Set C.Law) (hM : ∀ l m, l ∈ M → C.inForce l m → C.without l m ∈ M) (l : C.Law) :
    VPOn C M l ↔ VeiledProtects (menuC C M hM) l := Iff.rfl

theorem wfsOn_iff_menu (M : Set C.Law) (hM : ∀ l m, l ∈ M → C.inForce l m → C.without l m ∈ M)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) :
    WFSOn C M compt lift l ↔ WeighedFreedomStrict (menuC C M hM) compt lift l := Iff.rfl

theorem superior_transGen_irrefl (l : C.Law) : ¬ Relation.TransGen C.Superior l l := by
  exact fun h => superior_irrefl l (transGen_of_trans (r := C.Superior) (fun _ _ _ h1 h2 => superior_trans h1 h2) h)

theorem vSuperior_transGen_irrefl (l : C.Law) : ¬ Relation.TransGen (VSuperior C) l l := by
  exact fun h => vSuperior_irrefl l (transGen_of_trans (r := VSuperior C) (fun _ _ _ h1 h2 => vSuperior_trans h1 h2) h)

theorem sup_trans : ∀ a b c : C.Law, C.Superior a b → C.Superior b c → C.Superior a c :=
  fun _ _ _ h1 h2 => superior_trans h1 h2

theorem sup_irrefl : ∀ a : C.Law, ¬ C.Superior a a := fun a => superior_irrefl a

theorem justOn_alpha : SenAlpha (JustOn C) := maxOn_alpha

theorem justOn_pathIndep : PathIndep (JustOn C) := maxOn_pathIndep sup_trans sup_irrefl

theorem justOn_nonempty {M : Set C.Law} (hM : M.Finite) (hne : M.Nonempty) : (JustOn C M).Nonempty :=
  maxOn_nonempty sup_trans sup_irrefl hM hne

theorem justOn_eq_of_rejected {M N : Set C.Law} (hN : N.Finite) (hMN : M ⊆ N) (hJ : JustOn C N ⊆ M) :
    JustOn C M = JustOn C N :=
  maxOn_eq_of_superset sup_trans sup_irrefl hN hMN hJ

theorem justOn_warp_pair {M N : Set C.Law}
    (hneg : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, C.Superior y x → C.Superior y z ∨ C.Superior z x) (hMN : M ⊆ N)
    (hne : (JustOn C N ∩ M).Nonempty) : JustOn C M = JustOn C N ∩ M :=
  maxOn_warp_pair hneg hMN hne

theorem vpOn_mono {M N : Set C.Law} (h : M ⊆ N) {l : C.Law} (hl : VPOn C N l) : VPOn C M l :=
  fun l' hl' => hl l' (h hl')

theorem wfsOn_mono {M N : Set C.Law} (h : M ⊆ N) {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (hl : WFSOn C N compt lift l) :
    WFSOn C M compt lift l :=
  fun b x hx hm => hl b x hx (h hm)

theorem checkedCOn_mono {M N : Set C.Law} (h : M ⊆ N) {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (hl : CheckedCOn C N holder K l) : CheckedCOn C M holder K l :=
  ⟨hl.1, hl.2.1, fun d ⟨l', hl', h'⟩ => hl.2.2.1 d ⟨l', h hl', h'⟩,
    fun d H ⟨l', hl', h'⟩ => hl.2.2.2 d H ⟨l', h hl', h'⟩⟩

theorem mem_cascadeOn_of_passes {I : Institutions C} {t : ℝ} {M N : Set C.Law} (hN : N.Finite) (hMN : M ⊆ N)
    {l : C.Law} (hlM : l ∈ M) (hJ : l ∈ JustOn C N) (h1 : VPOn C N l) (h2 : WFSOn C N I.competent I.lift l)
    (h3 : CheckedCOn C N I.holder I.toControl l) (h4 : EqualRightsAmong C (Alike C l) l) (h5 : Floor C t l) :
    l ∈ cascadeOn C I t M :=
  mem_filterOr (mem_filterOr (mem_filterOr (mem_filterOr (mem_filterOr (justOn_alpha M N hN hMN l hlM hJ)
    (vpOn_mono hMN h1)) (wfsOn_mono hMN h2)) (checkedCOn_mono hMN h3)) h4) h5

theorem cascadeOn_alpha_of_binds {I : Institutions C} {t : ℝ} {M N : Set C.Law} (hN : N.Finite) (hMN : M ⊆ N)
    (b1 : ∃ l ∈ JustOn C N, VPOn C N l) (b2 : ∃ l ∈ s1On C N, WFSOn C N I.competent I.lift l)
    (b3 : ∃ l ∈ s2On C I N, CheckedCOn C N I.holder I.toControl l)
    (b4 : ∃ l ∈ s3On C I N, EqualRightsAmong C (Alike C l) l) (b5 : ∃ l ∈ s4On C I N, Floor C t l)
    {l : C.Law} (hlM : l ∈ M) (hl : l ∈ cascadeOn C I t N) : l ∈ cascadeOn C I t M := by
  have h4 : l ∈ s4On C I N := hl.1
  have h3 : l ∈ s3On C I N := h4.1
  have h2 : l ∈ s2On C I N := h3.1
  have h1 : l ∈ s1On C N := h2.1
  exact mem_cascadeOn_of_passes hN hMN hlM h1.1 (filterOr_of_exists b1 h1) (filterOr_of_exists b2 h2)
    (filterOr_of_exists b3 h3) (filterOr_of_exists b4 h4) (filterOr_of_exists b5 hl)

theorem exists_vpOn {S : Set C.Law} (hS : S.Finite) (hne : S.Nonempty) : ∃ l ∈ S, VPOn C S l := by
  obtain ⟨m, hm⟩ := maxOn_nonempty (r := VSuperior C) (fun _ _ _ h1 h2 => vSuperior_trans h1 h2)
    (fun a => vSuperior_irrefl a) hS hne
  exact ⟨m, hm.1, fun l' hl' hs => (hm.2 l' hl' hs).elim⟩

def s1In (C : Contract W) (M : Set C.Law) : Set C.Law := filterOr C (JustOn C M) (VPOn C (JustOn C M))

theorem s1In_binds {M : Set C.Law} (hM : M.Finite) (hne : M.Nonempty) :
    ∃ l ∈ JustOn C M, VPOn C (JustOn C M) l :=
  exists_vpOn (hM.subset (maxOn_subset _ _)) (justOn_nonempty hM hne)

theorem s1In_eq_of_rejected {M N : Set C.Law} (hN : N.Finite) (hMN : M ⊆ N) (hJ : JustOn C N ⊆ M) :
    s1In C M = s1In C N := by
  unfold s1In
  rw [justOn_eq_of_rejected hN hMN hJ]

theorem floor_of_superior {t : ℝ} {x y : C.Law} (h : C.Superior y x) (hx : Floor C t x) : Floor C t y := by
  intro s b
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT1, hT2⟩ := ((h.1.apply _ (chooser_min t)).and (eventually_ge_atTop (W.gen b))).exists
  exact absurd hT1 (not_le.2 (Suffering.value_min_lt hx hlt hT2))

theorem veilFloor_alpha (t : ℝ) : SenAlpha fun M => filterOr C (JustOn C M) (Floor C t) :=
  fallback_maxOn_alpha sup_trans sup_irrefl fun _ _ h hx => floor_of_superior h hx

theorem veilFloor_pathIndep (t : ℝ) : PathIndep fun M => filterOr C (JustOn C M) (Floor C t) :=
  fallback_maxOn_pathIndep sup_trans sup_irrefl fun _ _ h hx => floor_of_superior h hx

theorem choiceOn_alpha_of {I : Institutions C} {t : ℝ} {V : Finset W.Being} {M N : Set C.Law} (hN : N.Finite)
    (hMN : M ⊆ N) {l : C.Law} (hlM : l ∈ M) (hJ : l ∈ JustOn C N) (h1 : VPOn C N l)
    (h2 : WFSOn C N I.competent I.lift l) (h3 : CheckedCOn C N I.holder I.toControl l)
    (h4 : EqualRightsAmong C (Alike C l) l) (h5 : Floor C t l) (h6 : Unbeaten C V (cascadeOn C I t N) l)
    (hrev : ∀ l' ∈ cascadeOn C I t M, Beats C V l' l → l' ∈ cascadeOn C I t N) : l ∈ choiceOn C I t V M :=
  mem_filterOr (mem_cascadeOn_of_passes hN hMN hlM hJ h1 h2 h3 h4 h5)
    fun l' hl' hb => h6 l' (hrev l' hl' hb) hb

theorem veilStep6_alpha {V : Finset W.Being} {M N : Set C.Law} (hN : N.Finite) (hMN : M ⊆ N)
    (hBtr : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, Beats C V a b → Beats C V b c → Beats C V a c)
    (hBneg : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, Beats C V y x → Beats C V y z ∨ Beats C V z x)
    (hrev : ∀ x ∈ N, ∀ y ∈ N, C.Superior x y → ¬ Beats C V y x) {x : C.Law} (hxM : x ∈ M)
    (hx : x ∈ filterOr C (JustOn C N) (Unbeaten C V (JustOn C N))) :
    x ∈ filterOr C (JustOn C M) (Unbeaten C V (JustOn C M)) :=
  alpha_maxOn_unbeaten sup_trans sup_irrefl hN hMN hBtr (fun a _ => beats_irrefl a) hBneg hrev hxM hx

theorem veilStep6_warp {V : Finset W.Being}
    (hBtr : ∀ a b c : C.Law, Beats C V a b → Beats C V b c → Beats C V a c)
    (hBneg : ∀ x y z : C.Law, Beats C V y x → Beats C V y z ∨ Beats C V z x)
    (href : ∀ x y : C.Law, C.Superior x y → Beats C V x y) :
    WARP fun M => filterOr C (JustOn C M) (Unbeaten C V (JustOn C M)) :=
  warp_maxOn_unbeaten sup_trans sup_irrefl hBtr (fun a => beats_irrefl a) hBneg href

theorem step6_eq_maxOn {V : Finset W.Being} {S : Set C.Law} (hS : S.Finite)
    (hBtr : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Beats C V a b → Beats C V b c → Beats C V a c) :
    filterOr C S (Unbeaten C V S) = maxOn (Beats C V) S := by
  have hu := unbeaten_maxOn_eq (r := fun _ _ : C.Law => False) (fun _ _ _ h _ => h) (fun _ h => h) hS hBtr
    (fun a _ => beats_irrefl a) (fun _ _ _ _ h => h.elim)
  have hmax : maxOn (fun _ _ : C.Law => False) S = S := by
    ext x; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ h => h⟩⟩
  rw [hmax] at hu
  exact hu

theorem step6_pathIndep {V : Finset W.Being} (hBtr : ∀ a b c : C.Law, Beats C V a b → Beats C V b c → Beats C V a c) :
    PathIndep fun S => filterOr C S (Unbeaten C V S) := by
  intro M N hM hN
  have hK : (filterOr C M (Unbeaten C V M) ∪ filterOr C N (Unbeaten C V N)).Finite :=
    (hM.subset (filterOr_subset _ _)).union (hN.subset (filterOr_subset _ _))
  have e : ∀ K : Set C.Law, K.Finite → filterOr C K (Unbeaten C V K) = maxOn (Beats C V) K := fun K hK =>
    step6_eq_maxOn hK fun a _ b _ c _ => hBtr a b c
  show filterOr C (M ∪ N) _ = filterOr C (filterOr C M _ ∪ filterOr C N _) _
  rw [e _ (hM.union hN), e _ hK, e M hM, e N hN]
  exact maxOn_pathIndep hBtr (fun a => beats_irrefl a) M N hM hN

end Contract

section FixesAbstract

variable {α : Type*}

def argmaxOn (c : α → ℝ) (S : Set α) : Set α := {x | x ∈ S ∧ ∀ y ∈ S, c y ≤ c x}

theorem argmaxOn_subset (c : α → ℝ) (S : Set α) : argmaxOn c S ⊆ S := fun _ h => h.1

theorem argmaxOn_nonempty (c : α → ℝ) {S : Set α} (hS : S.Finite) (hne : S.Nonempty) : (argmaxOn c S).Nonempty := by
  obtain ⟨x, hx, h⟩ := Set.exists_max_image S c hS hne
  exact ⟨x, hx, h⟩

variable {r : α → α → Prop}

theorem argmaxOn_maxOn_eq (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {c : α → ℝ}
    (hc : ∀ x y, r y x → c x ≤ c y) {M : Set α} (hM : M.Finite) :
    argmaxOn c (maxOn r M) = maxOn (fun y x => r y x ∨ c x < c y) M := by
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx.1, fun y hy => ?_⟩
    rintro (h | h)
    · exact hx.2 y hy h
    · obtain ⟨m, hm, hmy⟩ := exists_max_above htr hirr hM hy
      have hym : c y ≤ c m := by
        rcases hmy with rfl | h'
        · exact le_rfl
        · exact hc y m h'
      exact absurd (hmax m hm) (not_le.2 (h.trans_le hym))
  · rintro ⟨hxM, hx⟩
    exact ⟨⟨hxM, fun y hy h => hx y hy (Or.inl h)⟩, fun y hy => not_lt.1 fun h => hx y hy.1 (Or.inr h)⟩

theorem lexc_trans (htr : ∀ a b c, r a b → r b c → r a c) {c : α → ℝ} (hc : ∀ x y, r y x → c x ≤ c y) :
    ∀ a b d, (r a b ∨ c b < c a) → (r b d ∨ c d < c b) → (r a d ∨ c d < c a) := by
  rintro a b d (h1 | h1) (h2 | h2)
  · exact Or.inl (htr _ _ _ h1 h2)
  · exact Or.inr (h2.trans_le (hc b a h1))
  · exact Or.inr ((hc d b h2).trans_lt h1)
  · exact Or.inr (h2.trans h1)

theorem lexc_irrefl (hirr : ∀ a, ¬ r a a) (c : α → ℝ) : ∀ a, ¬ (r a a ∨ c a < c a) := by
  rintro a (h | h)
  exacts [hirr a h, lt_irrefl _ h]

theorem argmaxOn_maxOn_alpha (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {c : α → ℝ}
    (hc : ∀ x y, r y x → c x ≤ c y) : SenAlpha fun M => argmaxOn c (maxOn r M) := by
  intro M N hN hMN x hxM hxN
  have hxN' : x ∈ argmaxOn c (maxOn r N) := hxN
  show x ∈ argmaxOn c (maxOn r M)
  rw [argmaxOn_maxOn_eq htr hirr hc (hN.subset hMN)]
  rw [argmaxOn_maxOn_eq htr hirr hc hN] at hxN'
  exact maxOn_alpha M N hN hMN x hxM hxN'

theorem argmaxOn_maxOn_pathIndep (htr : ∀ a b c, r a b → r b c → r a c) (hirr : ∀ a, ¬ r a a) {c : α → ℝ}
    (hc : ∀ x y, r y x → c x ≤ c y) : PathIndep fun M => argmaxOn c (maxOn r M) := by
  intro M N hM hN
  have hK : (argmaxOn c (maxOn r M) ∪ argmaxOn c (maxOn r N)).Finite :=
    (hM.subset ((argmaxOn_subset _ _).trans (maxOn_subset _ _))).union
      (hN.subset ((argmaxOn_subset _ _).trans (maxOn_subset _ _)))
  show argmaxOn c (maxOn r (M ∪ N)) = argmaxOn c (maxOn r (argmaxOn c (maxOn r M) ∪ argmaxOn c (maxOn r N)))
  rw [argmaxOn_maxOn_eq htr hirr hc (hM.union hN), argmaxOn_maxOn_eq htr hirr hc hK,
    argmaxOn_maxOn_eq htr hirr hc hM, argmaxOn_maxOn_eq htr hirr hc hN]
  exact maxOn_pathIndep (lexc_trans htr hc) (lexc_irrefl hirr c) M N hM hN

def wk (B : α → α → Prop) (S : Set α) (a b : α) : Prop := a ∈ S ∧ b ∈ S ∧ ¬ B b a

def smith (B : α → α → Prop) (S : Set α) : Set α :=
  {x | x ∈ S ∧ ∀ y ∈ S, Relation.ReflTransGen (wk B S) x y}

def step6Smith (B : α → α → Prop) (S : Set α) : Set α :=
  {x | (x ∈ maxOn B S ∧ (maxOn B S).Nonempty) ∨ (x ∈ smith B S ∧ maxOn B S = ∅)}

theorem step6Smith_subset (B : α → α → Prop) (S : Set α) : step6Smith B S ⊆ S := by
  rintro x (h | h)
  exacts [h.1.1, h.1.1]

theorem step6Smith_eq_of_unbeaten {B : α → α → Prop} {S : Set α} (h : (maxOn B S).Nonempty) :
    step6Smith B S = maxOn B S := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact absurd hx.2 h.ne_empty
  · exact fun hx => Or.inl ⟨hx, h⟩

theorem smith_dominant {B : α → α → Prop} {S : Set α} {x y : α} (hx : x ∈ smith B S) (hy : y ∈ S)
    (hy' : y ∉ smith B S) : B x y := by
  by_contra hb
  exact hy' ⟨hy, fun z hz => Relation.ReflTransGen.head ⟨hy, hx.1, hb⟩ (hx.2 z hz)⟩

theorem smith_not_loser {B : α → α → Prop} {S : Set α} {L : α} (hlose : ∀ y ∈ S, y ≠ L → B y L) {y : α}
    (hy : y ∈ S) (hyL : y ≠ L) : L ∉ smith B S := by
  intro h
  have key : ∀ a, Relation.ReflTransGen (wk B S) L a → a = L := by
    intro a ha
    induction ha with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      by_contra hne
      exact hbc.2.2 (hlose _ hbc.2.1 hne)
  exact hyL (key y (h.2 y hy))

theorem smith_nonempty {B : α → α → Prop} (hasymm : ∀ a b, B a b → ¬ B b a) {S : Set α} (hS : S.Finite)
    (hne : S.Nonempty) : (smith B S).Nonempty := by
  classical
  have hFne : hS.toFinset.Nonempty := hS.toFinset_nonempty.2 hne
  obtain ⟨x, hxF, hmax⟩ := hS.toFinset.exists_max_image
    (fun x => (hS.toFinset.filter (fun y => Relation.ReflTransGen (wk B S) x y)).card) hFne
  have hxS : x ∈ S := hS.mem_toFinset.1 hxF
  refine ⟨x, hxS, fun y hy => ?_⟩
  by_contra hxy
  have hB : B y x := by
    by_contra hb
    exact hxy (Relation.ReflTransGen.single ⟨hxS, hy, hb⟩)
  have hyx : wk B S y x := ⟨hy, hxS, hasymm _ _ hB⟩
  have hlt : (hS.toFinset.filter (fun z => Relation.ReflTransGen (wk B S) x z)).card <
      (hS.toFinset.filter (fun z => Relation.ReflTransGen (wk B S) y z)).card := by
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, Relation.ReflTransGen.head hyx hz.2⟩
    · have hyy : y ∈ hS.toFinset.filter (fun z => Relation.ReflTransGen (wk B S) y z) :=
        Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hy, Relation.ReflTransGen.refl⟩
      exact hxy (Finset.mem_filter.1 (hsub hyy)).2
  exact absurd (hmax y (hS.mem_toFinset.2 hy)) (not_le.2 hlt)

theorem step6Smith_nonempty {B : α → α → Prop} (hasymm : ∀ a b, B a b → ¬ B b a) {S : Set α} (hS : S.Finite)
    (hne : S.Nonempty) : (step6Smith B S).Nonempty := by
  by_cases h : (maxOn B S).Nonempty
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, Or.inl ⟨hx, x, hx⟩⟩
  · obtain ⟨x, hx⟩ := smith_nonempty hasymm hS hne
    exact ⟨x, Or.inr ⟨hx, Set.not_nonempty_iff_eq_empty.1 h⟩⟩

theorem step6Smith_not_loser {B : α → α → Prop} {S : Set α} {L : α} (hlose : ∀ y ∈ S, y ≠ L → B y L) {y : α}
    (hy : y ∈ S) (hyL : y ≠ L) : L ∉ step6Smith B S := by
  rintro (h | h)
  · exact h.1.2 y hy (hlose y hy hyL)
  · exact smith_not_loser hlose hy hyL h.1

end FixesAbstract

section FixesContract

open Contract

variable {W : World} {C : Contract W}

alias filterOr_congr := General.Cascade.filterOr_congr

def WorstPos (C : Contract W) (minW : C.Law → ℝ) : Prop :=
  (∀ l s b, minW l ≤ C.welfare l s b) ∧ ∀ l, ∃ s b, C.welfare l s b = minW l

theorem floor_iff_minW {minW : C.Law → ℝ} (h : WorstPos C minW) {t : ℝ} {l : C.Law} :
    Floor C t l ↔ t ≤ minW l := by
  constructor
  · intro hf
    obtain ⟨s, b, e⟩ := h.2 l
    exact e ▸ hf s b
  · exact fun ht s b => ht.trans (h.1 l s b)

def floorFix (C : Contract W) (t : ℝ) (minW : C.Law → ℝ) (S : Set C.Law) : Set C.Law :=
  argmaxOn (fun l => min (minW l) t) S

theorem floorFix_eq_of_exists {minW : C.Law → ℝ} (h : WorstPos C minW) {t : ℝ} {S : Set C.Law}
    (hex : ∃ l ∈ S, Floor C t l) : floorFix C t minW S = {l | l ∈ S ∧ Floor C t l} := by
  obtain ⟨l0, h0S, h0⟩ := hex
  rw [floor_iff_minW h] at h0
  ext l
  constructor
  · rintro ⟨hl, hmax⟩
    refine ⟨hl, (floor_iff_minW h).2 ?_⟩
    have := hmax l0 h0S
    simp only [min_eq_right h0] at this
    exact (le_min_iff.1 this).1
  · rintro ⟨hl, hf⟩
    rw [floor_iff_minW h] at hf
    exact ⟨hl, fun y _ => by simp only [min_eq_right hf]; exact min_le_right _ _⟩

theorem floorFix_eq_argmax_of_none {minW : C.Law → ℝ} (h : WorstPos C minW) {t : ℝ} {S : Set C.Law}
    (hnone : ∀ l ∈ S, ¬ Floor C t l) : floorFix C t minW S = argmaxOn minW S := by
  have e : ∀ l ∈ S, min (minW l) t = minW l := fun l hl =>
    min_eq_left (le_of_lt (not_le.1 fun ht => hnone l hl ((floor_iff_minW h).2 ht)))
  ext l
  constructor
  · rintro ⟨hl, hm⟩
    refine ⟨hl, fun y hy => ?_⟩
    have := hm y hy
    simp only at this
    rwa [e y hy, e l hl] at this
  · rintro ⟨hl, hm⟩
    refine ⟨hl, fun y hy => ?_⟩
    simp only
    rw [e y hy, e l hl]
    exact hm y hy

theorem minW_mono {minW : C.Law → ℝ} (h : WorstPos C minW) {x y : C.Law} (hs : C.Superior y x) :
    minW x ≤ minW y := by
  obtain ⟨s, b, e⟩ := h.2 y
  exact e ▸ floor_of_superior (t := minW x) hs (fun s b => h.1 x s b) s b

theorem veilFloorFix_alpha {minW : C.Law → ℝ} (h : WorstPos C minW) (t : ℝ) :
    SenAlpha fun M => floorFix C t minW (JustOn C M) :=
  argmaxOn_maxOn_alpha sup_trans sup_irrefl fun _ _ hs => min_le_min_right t (minW_mono h hs)

theorem veilFloorFix_pathIndep {minW : C.Law → ℝ} (h : WorstPos C minW) (t : ℝ) :
    PathIndep fun M => floorFix C t minW (JustOn C M) :=
  argmaxOn_maxOn_pathIndep sup_trans sup_irrefl fun _ _ hs => min_le_min_right t (minW_mono h hs)

def f4On (C : Contract W) (I : Institutions C) (M : Set C.Law) : Set C.Law :=
  filterOr C (filterOr C (filterOr C (s1In C M) (WFSOn C M I.competent I.lift)) (CheckedCOn C M I.holder I.toControl))
    fun l => EqualRightsAmong C (Alike C l) l

def fixedOn (C : Contract W) (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)
    (M : Set C.Law) : Set C.Law :=
  step6Smith (Beats C V) (floorFix C t minW (f4On C I M))

theorem fixedOn_nonempty (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) {M : Set C.Law}
    (hM : M.Finite) (hne : M.Nonempty) : (fixedOn C I t minW V M).Nonempty := by
  have h4f : (f4On C I M).Finite :=
    hM.subset ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans
      ((filterOr_subset _ _).trans (maxOn_subset _ _)))))
  have h4 : (f4On C I M).Nonempty :=
    filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (filterOr_nonempty _ (justOn_nonempty hM hne))))
  exact step6Smith_nonempty (fun a b h => beats_asymm h) (h4f.subset (argmaxOn_subset _ _))
    (argmaxOn_nonempty _ h4f h4)

theorem fixedOn_not_loser (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being) {M : Set C.Law}
    {L y : C.Law} (hlose : ∀ y ∈ floorFix C t minW (f4On C I M), y ≠ L → Beats C V y L)
    (hy : y ∈ floorFix C t minW (f4On C I M)) (hyL : y ≠ L) : L ∉ fixedOn C I t minW V M :=
  step6Smith_not_loser hlose hy hyL

theorem fixedOn_eq_of_rejected (I : Institutions C) (t : ℝ) (minW : C.Law → ℝ) (V : Finset W.Being)
    {M N : Set C.Law} (hN : N.Finite) (hMN : M ⊆ N) (hJ : JustOn C N ⊆ M)
    (hlift : ∀ l ∈ JustOn C N, ∀ b x, I.lift l b x ∈ N → I.lift l b x ∈ M) :
    fixedOn C I t minW V M = fixedOn C I t minW V N := by
  have h1 : s1In C M = s1In C N := s1In_eq_of_rejected hN hMN hJ
  have hs1 : s1In C N ⊆ JustOn C N := filterOr_subset _ _
  unfold fixedOn f4On
  rw [h1]
  have h2 : filterOr C (s1In C N) (WFSOn C M I.competent I.lift) =
      filterOr C (s1In C N) (WFSOn C N I.competent I.lift) :=
    filterOr_congr fun l hl =>
      ⟨fun h b x hx hm => h b x hx (hlift l (hs1 hl) b x hm), wfsOn_mono hMN⟩
  rw [h2]
  have h3 : filterOr C (filterOr C (s1In C N) (WFSOn C N I.competent I.lift)) (CheckedCOn C M I.holder I.toControl) =
      filterOr C (filterOr C (s1In C N) (WFSOn C N I.competent I.lift)) (CheckedCOn C N I.holder I.toControl) :=
    filterOr_congr fun l hl =>
      ⟨fun h => ⟨h.1, h.2.1, fun d ⟨l', hl', _, hs⟩ => (hs1 (filterOr_subset _ _ hl)).2 l' hl' hs,
        fun d H ⟨l', hl', _, hs⟩ => (hs1 (filterOr_subset _ _ hl)).2 l' hl' hs⟩, checkedCOn_mono hMN⟩
  rw [h3]

end FixesContract

end Lex.ChoiceConsistency
