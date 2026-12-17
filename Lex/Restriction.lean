import Lex.Guarantees

noncomputable section

open Classical

namespace Lex

namespace Restriction

open MinCascade Guarantees

variable {α β : Type*} [LinearOrder β]

def thrTests (Q : Fin 3 → α → Prop) (g : α → β) (T : List β) : List (α → Prop) :=
  [Q 0, Q 1, Q 2] ++ T.map (fun t l => t ≤ g l)

def PermT (Q : Fin 3 → α → Prop) (g : α → β) (S : Set α) (T : List β) : Set α := undom (thrTests Q g T) S

theorem thrTests_single (Q : Fin 3 → α → Prop) (g : α → β) (t : β) :
    thrTests Q g [t] = tests Q (fun l => t ≤ g l) := rfl

theorem forall_three (Q : Fin 3 → α → Prop) (a b : α) :
    (∀ P ∈ [Q 0, Q 1, Q 2], P a → P b) ↔ prof Q a ⊆ prof Q b := by
  rw [prof_subset_iff, forall_fin3]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]

theorem exists_three (Q : Fin 3 → α → Prop) (a b : α) :
    (∃ P ∈ [Q 0, Q 1, Q 2], P b ∧ ¬ P a) ↔ ¬ prof Q b ⊆ prof Q a := by
  rw [prof_subset_iff]
  push Not
  rw [exists_fin3]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

theorem dom_thr_iff (Q : Fin 3 → α → Prop) (g : α → β) (T : List β) (a b : α) :
    Dom (thrTests Q g T) a b ↔
      prof Q a ⊆ prof Q b ∧ (∀ t ∈ T, t ≤ g a → t ≤ g b) ∧
        (¬ prof Q b ⊆ prof Q a ∨ ∃ t ∈ T, t ≤ g b ∧ ¬ t ≤ g a) := by
  unfold Dom thrTests
  constructor
  · rintro ⟨hall, P, hP, hb, ha⟩
    refine ⟨(forall_three Q a b).1 fun P hP => hall P (List.mem_append_left _ hP),
      fun t ht => hall _ (List.mem_append_right _ (List.mem_map_of_mem ht)), ?_⟩
    rcases List.mem_append.1 hP with hP | hP
    · exact Or.inl ((exists_three Q a b).1 ⟨P, hP, hb, ha⟩)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hP
      exact Or.inr ⟨t, ht, hb, ha⟩
  · rintro ⟨hs, hT, hx⟩
    refine ⟨fun P hP => ?_, ?_⟩
    · rcases List.mem_append.1 hP with hP | hP
      · exact (forall_three Q a b).2 hs P hP
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hP
        exact hT t ht
    · rcases hx with hx | ⟨t, ht, hb, ha⟩
      · obtain ⟨P, hP, hb, ha⟩ := (exists_three Q a b).2 hx
        exact ⟨P, List.mem_append_left _ hP, hb, ha⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht), hb, ha⟩

variable {Q : Fin 3 → α → Prop} {g : α → β} {S : Set α}

theorem dom_of_le {T : List β} {a w : α} (hs : prof Q a ⊆ prof Q w) (hg : g a ≤ g w)
    (hx : ¬ prof Q w ⊆ prof Q a ∨ ∃ t ∈ T, t ≤ g w ∧ ¬ t ≤ g a) : Dom (thrTests Q g T) a w :=
  (dom_thr_iff Q g T a w).2 ⟨hs, fun _ _ h => h.trans hg, hx⟩

theorem permT_nil : PermT Q g S [] = {l | l ∈ S ∧ MaxComb Q S (prof Q l)} := by
  ext l
  simp only [PermT, undom, Set.mem_ofPred_eq, dom_thr_iff, List.not_mem_nil, false_and, exists_false, or_false,
    IsEmpty.forall_iff, implies_true, true_and]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ⟨l, hl, rfl⟩, fun b hb hs => ?_⟩
    by_contra hne
    exact h b hb ⟨hs, fun h' => hne (Finset.Subset.antisymm h' hs)⟩
  · rintro ⟨hl, -, hmax⟩
    refine ⟨hl, fun b hb ⟨hs, hn⟩ => hn ?_⟩
    rw [hmax b hb hs]

theorem restriction {τ : β} (hw : ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, τ ≤ g l) (T : List β) :
    PermT Q g S (T ++ [τ]) = {l | l ∈ PermT Q g S T ∧ τ ≤ g l} := by
  ext l
  simp only [PermT, undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hnew⟩

    have hτ : τ ≤ g l := by
      by_contra hlt
      push Not at hlt
      obtain ⟨B, hB, hsub⟩ := exists_maxComb_above Q hl
      obtain ⟨w, ⟨hwS, hwB⟩, hwτ⟩ := hw B hB
      exact hnew w hwS (dom_of_le (hwB ▸ hsub) (hlt.le.trans hwτ)
        (Or.inr ⟨τ, by simp, hwτ, not_le.2 hlt⟩))
    refine ⟨⟨hl, fun b hb hd => ?_⟩, hτ⟩
    obtain ⟨hs, hT, hx⟩ := (dom_thr_iff Q g T l b).1 hd
    by_cases hbτ : τ ≤ g b
    ·
      refine hnew b hb ((dom_thr_iff Q g _ l b).2 ⟨hs, fun t ht htl => ?_, ?_⟩)
      · rcases List.mem_append.1 ht with ht | ht
        · exact hT t ht htl
        · rw [List.mem_singleton.1 ht]; exact hbτ
      · rcases hx with hx | ⟨t, ht, h1, h2⟩
        · exact Or.inl hx
        · exact Or.inr ⟨t, List.mem_append_left _ ht, h1, h2⟩
    ·
      push Not at hbτ
      have hbl : g b < g l := hbτ.trans_le hτ
      have hstrict : ¬ prof Q b ⊆ prof Q l := by
        rcases hx with hx | ⟨t, _, h1, h2⟩
        · exact hx
        · exact absurd (h1.trans hbl.le) h2
      obtain ⟨B, hB, hsub⟩ := exists_maxComb_above Q hb
      obtain ⟨w, ⟨hwS, hwB⟩, hwτ⟩ := hw B hB
      refine hnew w hwS ((dom_thr_iff Q g _ l w).2 ⟨hwB ▸ hs.trans hsub, fun t ht htl => ?_, ?_⟩)
      · rcases List.mem_append.1 ht with ht | ht
        · exact (hT t ht htl).trans (hbτ.le.trans hwτ)
        · rw [List.mem_singleton.1 ht]; exact hwτ
      · exact Or.inl fun h => hstrict (hsub.trans (hwB ▸ h))
  · rintro ⟨⟨hl, hold⟩, hτ⟩
    refine ⟨hl, fun b hb hd => hold b hb ?_⟩
    obtain ⟨hs, hT, hx⟩ := (dom_thr_iff Q g _ l b).1 hd
    refine (dom_thr_iff Q g T l b).2 ⟨hs, fun t ht => hT t (List.mem_append_left _ ht), ?_⟩
    rcases hx with hx | ⟨t, ht, h1, h2⟩
    · exact Or.inl hx
    · rcases List.mem_append.1 ht with ht | ht
      · exact Or.inr ⟨t, ht, h1, h2⟩
      · rw [List.mem_singleton.1 ht] at h2; exact absurd hτ h2

theorem permT_single_of_witness {t : β} (hw : ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, t ≤ g l) :
    PermT Q g S [t] = {l | l ∈ S ∧ MaxComb Q S (prof Q l) ∧ t ≤ g l} := by
  have h := restriction hw []
  rw [List.nil_append, permT_nil] at h
  rw [h]
  ext l
  simp only [Set.mem_ofPred_eq, and_assoc]

theorem permT_below_iff {t : β} {l : α} (hlt : g l < t) :
    l ∈ PermT Q g S [t] ↔ l ∈ S ∧ MaxComb Q S (prof Q l) ∧ ∀ m ∈ group Q S (prof Q l), g m < t := by
  constructor
  · rintro ⟨hl, hnd⟩
    obtain ⟨B, hB, hsub⟩ := exists_maxComb_above Q hl
    have hEq : prof Q l = B := by
      by_contra hne
      obtain ⟨m, hmS, hmB⟩ := hB.1
      refine hnd m hmS ((dom_thr_iff Q g [t] l m).2 ⟨hmB ▸ hsub, fun s hs hsl => ?_, Or.inl fun h => ?_⟩)
      · rw [List.mem_singleton.1 hs] at hsl; exact absurd hsl (not_le.2 hlt)
      · exact hne (Finset.Subset.antisymm hsub (hmB ▸ h))
    refine ⟨hl, hEq ▸ hB, fun m ⟨hmS, hmB⟩ => ?_⟩
    by_contra hge
    push Not at hge
    exact hnd m hmS (dom_of_le (hmB ▸ le_refl _) (hlt.le.trans hge)
      (Or.inr ⟨t, by simp, hge, not_le.2 hlt⟩))
  · rintro ⟨hl, hB, hno⟩
    rw [PermT, thrTests_single]
    exact group_permitted_of_no_witness hB (fun m hm => not_le.2 (hno m hm)) ⟨hl, rfl⟩

theorem below_mono {t t' : β} (htt : t ≤ t') {l : α} (hlt : g l < t) (hl : l ∈ PermT Q g S [t]) :
    l ∈ PermT Q g S [t'] := by
  obtain ⟨hS, hB, hno⟩ := (permT_below_iff hlt).1 hl
  exact (permT_below_iff (hlt.trans_le htt)).2 ⟨hS, hB, fun m hm => (hno m hm).trans_le htt⟩

theorem permT_anti {t t' : β} (htt : t ≤ t') (hw : ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, t' ≤ g l) :
    PermT Q g S [t'] ⊆ PermT Q g S [t] := by
  have hw' : ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, t ≤ g l := fun B hB => by
    obtain ⟨l, hl, h⟩ := hw B hB; exact ⟨l, hl, htt.trans h⟩
  rw [permT_single_of_witness hw, permT_single_of_witness hw']
  rintro l ⟨h1, h2, h3⟩
  exact ⟨h1, h2, htt.trans h3⟩

theorem promise_iff {τ t : β} (hτt : τ ≤ t) :
    (∀ l ∈ PermT Q g S [t], τ ≤ g l) ↔
      ∀ B, MaxComb Q S B → (∃ m ∈ group Q S B, g m < τ) → ∃ m ∈ group Q S B, t ≤ g m := by
  constructor
  · intro h B hB ⟨m, ⟨hmS, hmB⟩, hmτ⟩
    by_contra hno
    push Not at hno
    have hm : m ∈ PermT Q g S [t] :=
      (permT_below_iff (hmτ.trans_le hτt)).2 ⟨hmS, hmB ▸ hB, fun m' hm' => hno m' (hmB ▸ hm')⟩
    exact absurd (h m hm) (not_le.2 hmτ)
  · intro h l hl
    by_contra hlt
    push Not at hlt
    obtain ⟨hS, hB, hno⟩ := (permT_below_iff (hlt.trans_le hτt)).1 hl
    obtain ⟨m, hm, hmt⟩ := h _ hB ⟨l, ⟨hS, rfl⟩, hlt⟩
    exact absurd hmt (not_le.2 (hno m hm))

theorem top_mem_permT {B : Finset (Fin 3)} (hB : MaxComb Q S B) {m : α} (hm : m ∈ group Q S B)
    (htop : ∀ l ∈ group Q S B, g l ≤ g m) (T : List β) : m ∈ PermT Q g S T := by
  refine ⟨hm.1, fun b hb hd => ?_⟩
  obtain ⟨hs, _, hx⟩ := (dom_thr_iff Q g T m b).1 hd
  have hbB : prof Q b = B := hB.2 b hb (hm.2 ▸ hs)
  rcases hx with hx | ⟨t, _, h1, h2⟩
  · exact hx (hbB.trans hm.2.symm).le
  · exact h2 (h1.trans (htop b ⟨hb, hbB⟩))

theorem exists_top (hfin : S.Finite) {B : Finset (Fin 3)} (hB : MaxComb Q S B) :
    ∃ m ∈ group Q S B, ∀ l ∈ group Q S B, g l ≤ g m :=
  Set.exists_max_image _ g (hfin.subset (group_subset B)) (group_nonempty hB)

theorem no_list_protects (hfin : S.Finite) {B : Finset (Fin 3)} (hB : MaxComb Q S B) {τ : β}
    (hno : ∀ l ∈ group Q S B, g l < τ) : ∃ m, g m < τ ∧ ∀ T : List β, m ∈ PermT Q g S T := by
  obtain ⟨m, hm, htop⟩ := exists_top (g := g) hfin hB
  exact ⟨m, hno m hm, top_mem_permT hB hm htop⟩

theorem protects_iff (hfin : S.Finite) (τ : β) (T : List β) :
    (∀ l ∈ PermT Q g S (T ++ [τ]), τ ≤ g l) ↔ ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, τ ≤ g l := by
  constructor
  · intro h B hB
    by_contra hno
    push Not at hno
    obtain ⟨m, hmτ, hall⟩ := no_list_protects hfin hB hno
    exact absurd (h m (hall _)) (not_le.2 hmτ)
  · intro hw l hl
    rw [restriction hw T] at hl
    exact hl.2

theorem r_least (hfin : S.Finite) {τ : β} (hw : ∀ B, MaxComb Q S B → ∃ l ∈ group Q S B, τ ≤ g l)
    (T E : List β) {l : α} (hl : l ∈ PermT Q g S (T ++ E)) (hτ : τ ≤ g l) :
    ∃ l0 ∈ PermT Q g S T, τ ≤ g l0 ∧ g l0 ≤ g l := by
  by_cases hold : l ∈ PermT Q g S T
  · exact ⟨l, hold, hτ, le_refl _⟩
  have hlS : l ∈ S := hl.1
  have : ∃ b ∈ S, Dom (thrTests Q g T) l b := by
    by_contra h
    push Not at h
    exact hold ⟨hlS, h⟩
  obtain ⟨b, hb, hd⟩ := this
  obtain ⟨hs, hT, hx⟩ := (dom_thr_iff Q g T l b).1 hd

  have hbl : g b < g l := by
    by_contra hge
    push Not at hge
    refine hl.2 b hb ((dom_thr_iff Q g _ l b).2 ⟨hs, fun t ht htl => ?_, ?_⟩)
    · exact htl.trans hge
    · rcases hx with hx | ⟨t, ht, h1, h2⟩
      · exact Or.inl hx
      · exact Or.inr ⟨t, List.mem_append_left _ ht, h1, h2⟩
  have hstrict : ¬ prof Q b ⊆ prof Q l := by
    rcases hx with hx | ⟨t, _, h1, h2⟩
    · exact hx
    · exact absurd (h1.trans hbl.le) h2
  obtain ⟨B, hB, hsub⟩ := exists_maxComb_above Q hb
  obtain ⟨m, hm, htop⟩ := exists_top (g := g) hfin hB
  obtain ⟨w, hwB, hwτ⟩ := hw B hB
  have hml : g m < g l := by
    by_contra hge
    push Not at hge
    exact hl.2 m hm.1 (dom_of_le (hm.2 ▸ hs.trans hsub) hge
      (Or.inl fun h => hstrict (hsub.trans (hm.2 ▸ h))))
  exact ⟨m, top_mem_permT hB hm htop T, hwτ.trans (htop w hwB), hml.le⟩

section Durable

variable {V : Type*} (R : V → V → Prop) (X : V → ℝ)

def Reach (v : V) : Set V := {u | Relation.ReflTransGen R v u}

def Dur (v : V) : ℝ := sInf (X '' Reach R v)

variable {R X}

theorem reach_nonempty (v : V) : (X '' Reach R v).Nonempty := ⟨X v, v, Relation.ReflTransGen.refl, rfl⟩

theorem le_Dur_iff (hX : BddBelow (Set.range X)) {v : V} {c : ℝ} :
    c ≤ Dur R X v ↔ ∀ u, Relation.ReflTransGen R v u → c ≤ X u := by
  rw [Dur, le_csInf_iff (hX.mono (Set.image_subset_range _ _)) (reach_nonempty v)]
  constructor
  · intro h u hu; exact h _ ⟨u, hu, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩; exact h u hu

theorem Dur_le_of_reach (hX : BddBelow (Set.range X)) {v u : V} (h : Relation.ReflTransGen R v u) :
    Dur R X v ≤ X u :=
  (le_Dur_iff hX).1 le_rfl u h

theorem Dur_le (hX : BddBelow (Set.range X)) (v : V) : Dur R X v ≤ X v :=
  Dur_le_of_reach hX Relation.ReflTransGen.refl

theorem Dur_mono (hX : BddBelow (Set.range X)) {v u : V} (h : Relation.ReflTransGen R v u) :
    Dur R X v ≤ Dur R X u :=
  (le_Dur_iff hX).2 fun _ hw => Dur_le_of_reach hX (h.trans hw)

theorem le_Dur_of_mono (hX : BddBelow (Set.range X)) {p : V → ℝ} (hp : ∀ v u, R v u → p v ≤ p u)
    (hpX : ∀ v, p v ≤ X v) (v : V) : p v ≤ Dur R X v := by
  refine (le_Dur_iff hX).2 fun u hu => ?_
  have : p v ≤ p u := by
    induction hu with
    | refl => exact le_rfl
    | tail _ hst ih => exact ih.trans (hp _ _ hst)
  exact this.trans (hpX u)

theorem le_Dur_iff_step (hX : BddBelow (Set.range X)) {v : V} {c : ℝ} :
    c ≤ Dur R X v ↔ c ≤ X v ∧ ∀ u, R v u → c ≤ Dur R X u := by
  constructor
  · intro h
    exact ⟨h.trans (Dur_le hX v), fun u hu => h.trans (Dur_mono hX (Relation.ReflTransGen.single hu))⟩
  · rintro ⟨h1, h2⟩
    refine (le_Dur_iff hX).2 fun w hw => ?_
    rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨u, hvu, huw⟩
    · exact h1
    · exact (h2 u hvu).trans (Dur_le_of_reach hX huw)

theorem Dur_eq_of_mutual (hX : BddBelow (Set.range X)) {v u : V} (h1 : Relation.ReflTransGen R v u)
    (h2 : Relation.ReflTransGen R u v) : Dur R X v = Dur R X u :=
  le_antisymm (Dur_mono hX h1) (Dur_mono hX h2)

end Durable

theorem forall_congr_list {Ps Ps' : List (α → Prop)} {a b : α}
    (h : List.Forall₂ (fun P P' => (P a ↔ P' a) ∧ (P b ↔ P' b)) Ps Ps') :
    (∀ P ∈ Ps, P a → P b) ↔ (∀ P ∈ Ps', P a → P b) := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [hxy.1, hxy.2, ih]

theorem exists_congr_list {Ps Ps' : List (α → Prop)} {a b : α}
    (h : List.Forall₂ (fun P P' => (P a ↔ P' a) ∧ (P b ↔ P' b)) Ps Ps') :
    (∃ P ∈ Ps, P b ∧ ¬ P a) ↔ (∃ P ∈ Ps', P b ∧ ¬ P a) := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [hxy.1, hxy.2, ih]

theorem dom_congr {Ps Ps' : List (α → Prop)} {a b : α}
    (h : List.Forall₂ (fun P P' => (P a ↔ P' a) ∧ (P b ↔ P' b)) Ps Ps') : Dom Ps a b ↔ Dom Ps' a b := by
  unfold Dom
  rw [forall_congr_list h, exists_congr_list h]

theorem undom_congr {Ps Ps' : List (α → Prop)} {S : Set α}
    (h : ∀ a ∈ S, ∀ b ∈ S, List.Forall₂ (fun P P' => (P a ↔ P' a) ∧ (P b ↔ P' b)) Ps Ps') :
    undom Ps S = undom Ps' S := by
  ext a
  simp only [undom, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ha, hn⟩; exact ⟨ha, fun b hb hd => hn b hb ((dom_congr (h a ha b hb)).2 hd)⟩
  · rintro ⟨ha, hn⟩; exact ⟨ha, fun b hb hd => hn b hb ((dom_congr (h a ha b hb)).1 hd)⟩

theorem forall₂_map {γ : Type*} {F G : γ → α → Prop} {a b : α} (hF : ∀ x, (F x a ↔ G x a) ∧ (F x b ↔ G x b))
    (E : List γ) : List.Forall₂ (fun P P' => (P a ↔ P' a) ∧ (P b ↔ P' b)) (E.map F) (E.map G) := by
  induction E with
  | nil => exact List.Forall₂.nil
  | cons x E ih => exact List.Forall₂.cons (hF x) ih

end Restriction

namespace Contract

variable {W : World} (C : Contract W)

def extOrder (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (E : List ℝ) :
    Set C.Law :=
  MinCascade.undom (odTests C A S compt lift t ++ E.map (Floor C)) S

theorem extOrder_nil (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    extOrder C A S compt lift t [] = OrderOfDecision C A S compt lift t := by
  simp [extOrder, OrderOfDecision]

theorem extOrder_eq [Nonempty C.State] [Nonempty W.Being] (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (hb : ∀ l ∈ S, BddBelow (Set.range fun p : C.State × W.Being => C.welfare l p.1 p.2)) (t : ℝ) (E : List ℝ) :
    extOrder C A S compt lift t E = Restriction.PermT (odQ C A S compt lift) C.guarantee S (t :: E) := by
  unfold extOrder Restriction.PermT
  refine Restriction.undom_congr fun a ha b hb' => ?_
  have hF : ∀ x, (Floor C x a ↔ x ≤ C.guarantee a) ∧ (Floor C x b ↔ x ≤ C.guarantee b) := fun x =>
    ⟨C.floor_iff_guarantee (hb a ha) x, C.floor_iff_guarantee (hb b hb') x⟩
  refine List.Forall₂.cons ⟨Iff.rfl, Iff.rfl⟩ (List.Forall₂.cons ⟨Iff.rfl, Iff.rfl⟩
    (List.Forall₂.cons ⟨Iff.rfl, Iff.rfl⟩ (List.Forall₂.cons (hF t) ?_)))
  exact Restriction.forall₂_map hF E

theorem orderOfDecision_eq_permT [Nonempty C.State] [Nonempty W.Being]
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law)
    (hb : ∀ l ∈ S, BddBelow (Set.range fun p : C.State × W.Being => C.welfare l p.1 p.2)) (t : ℝ) :
    OrderOfDecision C A S compt lift t = Restriction.PermT (odQ C A S compt lift) C.guarantee S [t] := by
  rw [← extOrder_nil, extOrder_eq C A S compt lift hb]

theorem extOrder_restriction [Nonempty C.State] [Nonempty W.Being]
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law)
    (hb : ∀ l ∈ S, BddBelow (Set.range fun p : C.State × W.Being => C.welfare l p.1 p.2)) (t τ : ℝ)
    (hw : ∀ B, Guarantees.MaxComb (odQ C A S compt lift) S B →
      ∃ l ∈ Guarantees.group (odQ C A S compt lift) S B, τ ≤ C.guarantee l) :
    extOrder C A S compt lift t [τ] = {l | l ∈ OrderOfDecision C A S compt lift t ∧ τ ≤ C.guarantee l} := by
  rw [extOrder_eq C A S compt lift hb, orderOfDecision_eq_permT C A S compt lift hb]
  exact Restriction.restriction hw [t]

theorem extOrder_no_list [Nonempty C.State] [Nonempty W.Being]
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law)
    (hb : ∀ l ∈ S, BddBelow (Set.range fun p : C.State × W.Being => C.welfare l p.1 p.2)) (hfin : S.Finite)
    {B : Finset (Fin 3)} (hB : Guarantees.MaxComb (odQ C A S compt lift) S B) {τ : ℝ}
    (hno : ∀ l ∈ Guarantees.group (odQ C A S compt lift) S B, C.guarantee l < τ) :
    ∃ m, C.guarantee m < τ ∧ ∀ t E, m ∈ extOrder C A S compt lift t E := by
  obtain ⟨m, hm, hall⟩ := Restriction.no_list_protects (g := C.guarantee) hfin hB hno
  exact ⟨m, hm, fun t E => by rw [extOrder_eq C A S compt lift hb]; exact hall _⟩

end Contract

end Lex
