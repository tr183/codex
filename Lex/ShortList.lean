import Lex.Axioms

namespace Lex.ShortList

open MinCascade

variable {α : Type*}

def PassS (att : α → α → Prop) (D : Set α) (x : α) : Prop := ∀ z ∈ D, ¬ att z x

def tests (att : α → α → Prop) (N : Fin 3 → α → Prop) (D : Set α) : List (α → Prop) :=
  [PassS att D, N 0, N 1, N 2]

def Perm (att : α → α → Prop) (N : Fin 3 → α → Prop) (D : Set α) : Set α := undom (tests att N D) D

variable {att : α → α → Prop} {N : Fin 3 → α → Prop}

theorem passS_anti {D E : Set α} (h : D ⊆ E) {x : α} (hx : PassS att E x) : PassS att D x :=
  fun z hz => hx z (h hz)

theorem dom_congr_head {P P' : α → Prop} {Ps : List (α → Prop)} {x y : α} (hx : P x ↔ P' x) (hy : P y ↔ P' y) :
    Dom (P :: Ps) x y ↔ Dom (P' :: Ps) x y := by
  unfold Dom
  simp only [List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
  rw [hx, hy]

theorem dom_tests_iff (D : Set α) (x y : α) :
    Dom (tests att N D) x y ↔
      ((PassS att D x → PassS att D y) ∧ (N 0 x → N 0 y) ∧ (N 1 x → N 1 y) ∧ (N 2 x → N 2 y)) ∧
        ((PassS att D y ∧ ¬ PassS att D x) ∨ (N 0 y ∧ ¬ N 0 x) ∨ (N 1 y ∧ ¬ N 1 x) ∨ (N 2 y ∧ ¬ N 2 x)) := by
  unfold Dom tests
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
    exists_eq_left]

theorem perm_restrict {D E : Set α} (hDE : D ⊆ E)
    (hS : ∀ x ∈ D, ¬ PassS att E x → ∃ z ∈ D, att z x)
    (hX : ∀ x ∈ D, x ∉ Perm att N E → ∃ y ∈ D, Dom (tests att N E) x y) :
    Perm att N D = Perm att N E ∩ D := by
  have hagree : ∀ x ∈ D, (PassS att D x ↔ PassS att E x) := fun x hx =>
    ⟨fun h => Classical.byContradiction fun hn => by
      obtain ⟨z, hz, hzx⟩ := hS x hx hn
      exact h z hz hzx, passS_anti hDE⟩
  have hdom : ∀ x ∈ D, ∀ y ∈ D, Dom (tests att N D) x y ↔ Dom (tests att N E) x y :=
    fun x hx y hy => dom_congr_head (Ps := [N 0, N 1, N 2]) (hagree x hx) (hagree y hy)
  ext x
  constructor
  · rintro ⟨hxD, hx⟩
    refine ⟨Classical.byContradiction fun hn => ?_, hxD⟩
    obtain ⟨y, hyD, hxy⟩ := hX x hxD hn
    exact hx y hyD ((hdom x hxD y hyD).2 hxy)
  · rintro ⟨⟨_, hx⟩, hxD⟩
    exact ⟨hxD, fun y hy hxy => hx y (hDE hy) ((hdom x hxD y hy).1 hxy)⟩

theorem exists_passS (hirr : ∀ a, ¬ att a a) (htr : ∀ a b c, att a b → att b c → att a c) {D : Set α}
    (hfin : D.Finite) (hne : D.Nonempty) : ∃ x ∈ D, PassS att D x := by
  have : Finite D := hfin.to_subtype
  let r : D → D → Prop := fun a b => att a.1 b.1
  have hirr' : Std.Irrefl r := ⟨fun a => hirr a.1⟩
  have htr' : IsTrans D r := ⟨fun a b c hab hbc => htr _ _ _ hab hbc⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨l₀, hl₀⟩, trivial⟩
  exact ⟨m.1, m.2, fun z hz hzm => hm ⟨z, hz⟩ trivial hzm⟩

theorem no_finite_short_list (hirr : ∀ a, ¬ att a a) (htr : ∀ a b c, att a b → att b c → att a c) {E D : Set α}
    (hnone : ∀ x ∈ E, ¬ PassS att E x) (hDE : D ⊆ E) (hfin : D.Finite) (hne : D.Nonempty) :
    ∃ x ∈ D, PassS att D x ∧ ¬ PassS att E x := by
  obtain ⟨x, hx, hp⟩ := exists_passS hirr htr hfin hne
  exact ⟨x, hx, hp, hnone x (hDE hx)⟩

open Classical in

noncomputable def profL (Ps : List (α → Prop)) (a : α) : Finset (Fin Ps.length) :=
  Finset.univ.filter (fun i => Ps.get i a)

theorem profL_ssubset {Ps : List (α → Prop)} {a b : α} (h : Dom Ps a b) : profL Ps a ⊂ profL Ps b := by
  classical
  obtain ⟨hall, P, hP, hb, ha⟩ := h
  obtain ⟨i, rfl⟩ := List.get_of_mem hP
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩
  · simp only [profL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hall _ (List.get_mem _ _) hj
  · have hi : i ∈ profL Ps b := by simp only [profL, Finset.mem_filter, Finset.mem_univ, true_and]; exact hb
    rw [← he] at hi
    simp only [profL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ha hi

theorem undom_nonempty (Ps : List (α → Prop)) {S : Set α} (hne : S.Nonempty) : (undom Ps S).Nonempty := by
  obtain ⟨m, hmS, hm⟩ := (measure fun a => Ps.length - (profL Ps a).card).wf.has_min S hne
  refine ⟨m, hmS, fun b hb hd => hm b hb ?_⟩
  have h1 := Finset.card_lt_card (profL_ssubset hd)
  have h2 : (profL Ps b).card ≤ Ps.length := by
    calc (profL Ps b).card ≤ Fintype.card (Fin Ps.length) := Finset.card_le_univ _
      _ = Ps.length := Fintype.card_fin _
  show Ps.length - (profL Ps b).card < Ps.length - (profL Ps m).card
  omega

namespace Three

abbrev attT : Fin 3 → Fin 3 → Prop := fun a b => a = 2 ∧ b = 0

abbrev NT : Fin 3 → Fin 3 → Prop := fun i a => i ≠ 2 ∨ a ≠ 2

instance : DecidableRel attT := fun a b => inferInstanceAs (Decidable (a = 2 ∧ b = 0))
instance (i : Fin 3) : DecidablePred (NT i) := fun a => inferInstanceAs (Decidable (i ≠ 2 ∨ a ≠ 2))

theorem full : Perm attT NT ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) = {1} := by
  ext a
  simp only [Perm, undom, Set.mem_ofPred_eq, Finset.mem_coe, dom_tests_iff, PassS, Set.mem_singleton_iff]
  revert a
  decide

theorem drop_z : Perm attT NT (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) = {0, 1} := by
  ext a
  simp only [Perm, undom, Set.mem_ofPred_eq, Finset.mem_coe, dom_tests_iff, PassS, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert a
  decide

theorem drop_x : Perm attT NT (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) = {1} := by
  ext a
  simp only [Perm, undom, Set.mem_ofPred_eq, Finset.mem_coe, dom_tests_iff, PassS, Set.mem_singleton_iff]
  revert a
  decide

theorem keep_z_only : Perm attT NT (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) = {0, 2} := by
  ext a
  simp only [Perm, undom, Set.mem_ofPred_eq, Finset.mem_coe, dom_tests_iff, PassS, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert a
  decide

theorem floor_first :
    {a : Fin 3 | NT 2 a} = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∧
      Perm attT NT (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ≠
        Perm attT NT ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · ext a
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    revert a
    decide
  · rw [drop_z, full]
    intro h
    have := congrArg (fun s : Set (Fin 3) => (0 : Fin 3) ∈ s) h
    simp at this

end Three

namespace Contraction

abbrev attC : Fin 4 → Fin 4 → Prop := fun p q => (p = 2 ∧ q = 0) ∨ (p = 3 ∧ q = 1)

abbrev NC : Fin 3 → Fin 4 → Prop := fun _ q => q = 0 ∨ q = 1

instance : DecidableRel attC := fun p q => inferInstanceAs (Decidable ((p = 2 ∧ q = 0) ∨ (p = 3 ∧ q = 1)))
instance (i : Fin 3) : DecidablePred (NC i) := fun q => inferInstanceAs (Decidable (q = 0 ∨ q = 1))

theorem full : Perm attC NC ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) = Set.univ := by
  ext q
  simp only [Perm, undom, Set.mem_ofPred_eq, Finset.mem_coe, dom_tests_iff, PassS, Set.mem_univ, iff_true]
  revert q
  decide

theorem drop : Perm attC NC (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) = {0} := by
  ext q
  simp only [Perm, undom, Set.mem_ofPred_eq, Finset.mem_coe, dom_tests_iff, PassS, Set.mem_singleton_iff]
  revert q
  decide

end Contraction

namespace Chain

abbrev attK : ℕ → ℕ → Prop := fun m n => n < m

abbrev NK : Fin 3 → ℕ → Prop := fun i n => i ≠ 2 ∨ n = 0

theorem passS_univ (n : ℕ) : ¬ PassS attK Set.univ n := fun h => h (n + 1) trivial (Nat.lt_succ_self n)

theorem full : Perm attK NK Set.univ = {0} := by
  ext n
  simp only [Perm, undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    by_contra hn
    refine h 0 trivial ((dom_tests_iff _ _ _).2 ⟨⟨fun hp => absurd hp (passS_univ n), fun _ => Or.inr rfl,
      fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩, Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, ?_⟩))⟩)
    rintro (h2 | h0)
    · exact h2 rfl
    · exact hn h0
  · rintro rfl
    refine ⟨trivial, fun b _ hd => ?_⟩
    obtain ⟨-, h⟩ := (dom_tests_iff _ _ _).1 hd
    rcases h with ⟨hb, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact passS_univ b hb
    · exact h (Or.inr rfl)
    · exact h (Or.inr rfl)
    · exact h (Or.inr rfl)

theorem finite {D : Set ℕ} {m : ℕ} (h0 : 0 ∈ D) (hm : m ∈ D) (hpos : 0 < m) (hmax : ∀ n ∈ D, n ≤ m) :
    Perm attK NK D = {0, m} := by
  have hpm : PassS attK D m := fun z hz hlt => absurd (hmax z hz) (not_le.2 hlt)
  have hp_iff : ∀ n ∈ D, PassS attK D n ↔ n = m := fun n hn =>
    ⟨fun h => by
      by_contra hne
      exact h m hm (lt_of_le_of_ne (hmax n hn) hne), fun h => h ▸ hpm⟩
  ext n
  simp only [Perm, undom, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, h⟩
    by_contra hne
    push Not at hne
    refine h 0 h0 ((dom_tests_iff _ _ _).2 ⟨⟨fun hp => absurd ((hp_iff n hn).1 hp) hne.2, fun _ => Or.inr rfl,
      fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩, Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, ?_⟩))⟩)
    rintro (h2 | h0')
    · exact h2 rfl
    · exact hne.1 h0'
  · rintro (hn0 | hnm)
    · subst hn0
      refine ⟨h0, fun b hb hd => ?_⟩
      obtain ⟨⟨-, -, -, h2⟩, h⟩ := (dom_tests_iff _ _ _).1 hd
      have hb0 : b = 0 := Or.resolve_left (h2 (Or.inr rfl)) (by decide)
      subst hb0
      rcases h with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> exact h1' h1
    · subst hnm
      refine ⟨hm, fun b hb hd => ?_⟩
      obtain ⟨⟨hS, -, -, -⟩, h⟩ := (dom_tests_iff _ _ _).1 hd
      have hbm := (hp_iff b hb).1 (hS hpm)
      subst hbm
      rcases h with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> exact h1' h1

end Chain

end Lex.ShortList

namespace Lex.Contract

open MinCascade

variable {W : World} (C : Contract W)

def SuffAtt (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l' l : C.Law) : Prop :=
  SuperiorP C (A (negS C l')) (A (negS C l)) ∧ ¬ ExcusedV C A l l'

def odLocal (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    Fin 3 → C.Law → Prop :=
  ![WeighedFreedomStrict C compt lift, RightsTest C, Floor C t]

theorem sufferingTest_iff (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (l : C.Law) :
    SufferingTest C A S l ↔ ShortList.PassS (SuffAtt C A) S l := by
  unfold SufferingTest ShortList.PassS SuffAtt
  constructor
  · rintro h z hz ⟨hsup, hne⟩
    exact hne (h z hz hsup)
  · intro h z hz hsup
    exact Classical.byContradiction fun hn => h z hz ⟨hsup, hn⟩

theorem odTests_eq (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    C.odTests A S compt lift t = ShortList.tests (SuffAtt C A) (odLocal C compt lift t) S := by
  have hs : SufferingTest C A S = ShortList.PassS (SuffAtt C A) S :=
    funext fun l => propext (sufferingTest_iff C A S l)
  unfold odTests ShortList.tests odLocal
  rw [hs]
  rfl

theorem orderOfDecision_eq_perm (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    C.OrderOfDecision A S compt lift t = ShortList.Perm (SuffAtt C A) (odLocal C compt lift t) S := by
  unfold OrderOfDecision ShortList.Perm
  rw [odTests_eq]

theorem sufferingTest_anti (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {D S : Set C.Law} (h : D ⊆ S)
    {l : C.Law} (hl : SufferingTest C A S l) : SufferingTest C A D l :=
  fun l' hl' hsup => hl l' (h hl') hsup

theorem orderOfDecision_restrict (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {D S : Set C.Law}
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (hDS : D ⊆ S)
    (hS : ∀ l ∈ D, ¬ SufferingTest C A S l → ∃ l' ∈ D, SuffAtt C A l' l)
    (hX : ∀ l ∈ D, l ∉ C.OrderOfDecision A S compt lift t →
      ∃ l' ∈ D, Dom (C.odTests A S compt lift t) l l') :
    C.OrderOfDecision A D compt lift t = C.OrderOfDecision A S compt lift t ∩ D := by
  rw [orderOfDecision_eq_perm, orderOfDecision_eq_perm]
  refine ShortList.perm_restrict hDS (fun l hl hn => hS l hl fun h => hn ((sufferingTest_iff C A S l).1 h))
    (fun l hl hn => ?_)
  rw [← orderOfDecision_eq_perm] at hn
  obtain ⟨l', hl', hd⟩ := hX l hl hn
  refine ⟨l', hl', ?_⟩
  rw [← odTests_eq]
  exact hd

theorem orderOfDecision_nonempty (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) {S : Set C.Law}
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (hne : S.Nonempty) :
    (C.OrderOfDecision A S compt lift t).Nonempty :=
  ShortList.undom_nonempty _ hne

end Lex.Contract
