import Lex.BarePregnancy
import Lex.CoreExtPopulation

namespace Lex.BareBirths

open Finset Contract Filter BarePregnancy

section Generic

variable {ι : Type*} {P I J : Finset ι} {w u v : ι → ℝ} {z β : ℝ}

theorem exists_low (P : Finset ι) (u v : ι → ℝ) (z : ℝ) :
    ∃ c, z < c ∧ ∀ j ∈ P, (z < v j → c ≤ v j) ∧ (z < u j → c ≤ u j) := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨z + 1, by linarith, by simp⟩
  | insert a s _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨min c (min (if z < v a then v a else c) (if z < u a then u a else c)),
      lt_min hc (lt_min (by split_ifs <;> assumption) (by split_ifs <;> assumption)), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨fun h1 => (min_le_right _ _).trans ((min_le_left _ _).trans (by rw [ite_eq_left h1])),
        fun h1 => (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [ite_eq_left h1]))⟩
    · exact ⟨fun h1 => (min_le_left _ _).trans ((h j hj).1 h1), fun h1 => (min_le_left _ _).trans ((h j hj).2 h1)⟩

theorem count_of_weak (hIP : I ⊆ P) (hJP : J ⊆ P) (h : FiniteLots.Weak P w u v) (hI : ∀ j ∈ I, u j = z ∧ z < v j)
    (hJ : ∀ j ∈ J, v j = z ∧ z < u j)
    (hr : ∀ j ∈ P, j ∉ I → j ∉ J → (z < v j ∧ z < u j) ∨ u j = v j) : ∑ j ∈ I, w j ≤ ∑ j ∈ J, w j := by
  classical
  obtain ⟨c, hc, hlow⟩ := exists_low P u v z
  have key := h _ (chooser_min c)
  have e : ∀ j ∈ P, w j * min (u j) c - w j * min (v j) c =
      (c - z) * ((if j ∈ J then w j else 0) - if j ∈ I then w j else 0) := by
    intro j hj
    by_cases hi : j ∈ I
    · have hnj : j ∉ J := fun hj' => by linarith [(hI j hi).2, (hJ j hj').1]
      rw [ite_eq_left hi, ite_eq_right hnj, (hI j hi).1, min_eq_left hc.le, min_eq_right ((hlow j hj).1 (hI j hi).2)]; ring
    · by_cases hj' : j ∈ J
      · rw [ite_eq_left hj', ite_eq_right hi, (hJ j hj').1, min_eq_left hc.le, min_eq_right ((hlow j hj).2 (hJ j hj').2)]
        ring
      · rw [ite_eq_right hj', ite_eq_right hi]
        rcases hr j hj hi hj' with ⟨h1, h2⟩ | h1
        · rw [min_eq_right ((hlow j hj).1 h1), min_eq_right ((hlow j hj).2 h2)]; ring
        · rw [h1]; ring
  have h2 : 0 ≤ ∑ j ∈ P, (w j * min (u j) c - w j * min (v j) c) := by rw [Finset.sum_sub_distrib]; linarith
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hIP, Finset.inter_eq_right.2 hJP] at h2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 (sub_pos.2 hc))

theorem term_le {φ : ℝ → ℝ} (hφ : Chooser φ) (hw : ∀ j ∈ P, 0 ≤ w j) (hI : ∀ j ∈ I, u j = z ∧ v j ≤ β)
    (hJ : ∀ j ∈ J, v j = z ∧ β ≤ u j) (hIJ : ∀ j ∈ I, j ∉ J) (hr : ∀ j ∈ P, j ∉ I → j ∉ J → v j ≤ u j) [DecidableEq ι] :
    ∀ j ∈ P, (φ β - φ z) * ((if j ∈ J then w j else 0) - if j ∈ I then w j else 0) ≤ w j * φ (u j) - w j * φ (v j) := by
  intro j hj
  by_cases hi : j ∈ I
  · rw [ite_eq_right (hIJ j hi), ite_eq_left hi, (hI j hi).1]
    nlinarith [mul_nonneg (hw j hj) (sub_nonneg.2 (hφ.1 (hI j hi).2))]
  · by_cases hj' : j ∈ J
    · rw [ite_eq_left hj', ite_eq_right hi, (hJ j hj').1]
      nlinarith [mul_nonneg (hw j hj) (sub_nonneg.2 (hφ.1 (hJ j hj').2))]
    · rw [ite_eq_right hj', ite_eq_right hi]
      nlinarith [mul_nonneg (hw j hj) (sub_nonneg.2 (hφ.1 (hr j hj hi hj')))]

theorem weak_of_count (hIP : I ⊆ P) (hJP : J ⊆ P) (hw : ∀ j ∈ P, 0 ≤ w j) (hβ : z ≤ β) (hI : ∀ j ∈ I, u j = z ∧ v j ≤ β)
    (hJ : ∀ j ∈ J, v j = z ∧ β ≤ u j) (hIJ : ∀ j ∈ I, j ∉ J) (hr : ∀ j ∈ P, j ∉ I → j ∉ J → v j ≤ u j)
    (hc : ∑ j ∈ I, w j ≤ ∑ j ∈ J, w j) : FiniteLots.Weak P w u v := by
  classical
  intro φ hφ
  have := Finset.sum_le_sum (term_le hφ hw hI hJ hIJ hr)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hIP, Finset.inter_eq_right.2 hJP] at this
  have := mul_nonneg (sub_nonneg.2 (hφ.1 hβ)) (sub_nonneg.2 hc)
  linarith

theorem sup_of_count (hIP : I ⊆ P) (hJP : J ⊆ P) (hw : ∀ j ∈ P, 0 ≤ w j) (hβ : z ≤ β) (hI : ∀ j ∈ I, u j = z ∧ v j ≤ β)
    (hJ : ∀ j ∈ J, v j = z ∧ β ≤ u j) (hIJ : ∀ j ∈ I, j ∉ J) (hr : ∀ j ∈ P, j ∉ I → j ∉ J → v j ≤ u j)
    (hc : ∑ j ∈ I, w j ≤ ∑ j ∈ J, w j) (hs : ∃ j ∈ P, j ∉ I ∧ j ∉ J ∧ 0 < w j ∧ v j < u j) : FiniteLots.Sup P w u v := by
  classical
  refine ⟨weak_of_count hIP hJP hw hβ hI hJ hIJ hr hc, id, chooser_id, ?_⟩
  obtain ⟨j, hj, h1, h2, h3, h4⟩ := hs
  have := Finset.sum_lt_sum (term_le chooser_id hw hI hJ hIJ hr) ⟨j, hj, by
    rw [ite_eq_right h2, ite_eq_right h1]; simp only [id]; nlinarith [mul_pos h3 (sub_pos.2 h4)]⟩
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hIP, Finset.inter_eq_right.2 hJP] at this
  have := mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hc)
  simp only [id] at *
  linarith

end Generic

variable {W : World} {C : Contract W} {ban free : C.Law} {x i : W.Being} {O B : Finset W.Being} {g k : C.State → ℝ}
  {f : C.State → W.Being → ℝ} {z ℓ t : ℝ}

structure Births (ban free : C.Law) (x i : W.Being) (O B : Finset W.Being) (g k : C.State → ℝ) (f : C.State → W.Being → ℝ)
    (z : ℝ) : Prop where
  case : Case ban free x i O g k f
  sub : B ⊆ O
  unborn : ∀ s, ∀ b ∈ B, 0 < f s b → C.welfare ban s b = z
  ended : ∀ s, 0 < k s → C.welfare free s i = z

noncomputable def livesSaved (C : Contract W) (i : W.Being) (k : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states with 0 < k s, C.prob s * C.chance i

noncomputable def birthsLost (C : Contract W) (B : Finset W.Being) (f : C.State → W.Being → ℝ) : ℝ :=
  ∑ j ∈ C.states ×ˢ B with 0 < f j.1 j.2, C.prob j.1 * C.chance j.2

theorem feared_split [DecidableEq W.Being] (h : B ⊆ O) : feared C O f = feared C (O \ B) f + feared C B f := by
  unfold feared
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [← mul_add, Finset.sum_sdiff h]

theorem ban_passes_iff [DecidableEq W.Being] {compt : C.State → W.Being → Prop} (H : Births ban free x i O B g k f z) (hc : ∀ s, compt s x) :
    (∀ᶠ T in atTop, valueP C T id (judged C compt ban free x) < C.value T id ban) ↔
      taken C x g + feared C (O \ B) f + feared C B f < saved C i k := by
  rw [BarePregnancy.ban_passes_iff H.case hc, feared_split H.sub, add_assoc]

theorem Births.floor (H : Births ban free x i O B g k f z) (hg : ∀ s, 0 ≤ g s) (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o)
    (hb : ∃ s, ∃ b ∈ B, 0 < f s b) : Floor C t ban → Floor C t free := by
  refine floor_of_low fun s b hlt => ?_
  obtain ⟨s', b', hB, h0⟩ := hb
  refine ⟨s', b', ?_⟩
  rw [H.unborn s' b' hB h0]
  by_cases ex : b = x
  · subst ex; rw [H.case.her] at hlt; linarith [hg s]
  by_cases ei : b = i
  · subst ei
    exact (H.ended s (by rw [H.case.inside] at hlt; linarith)).ge
  by_cases eO : b ∈ O
  · rw [H.case.others s b eO] at hlt; linarith [hf s b eO]
  · rw [H.case.rest s b ex ei eO] at hlt; exact absurd hlt (lt_irrefl _)

theorem ban_not_kept [DecidableEq W.Being] {compt : C.State → W.Being → Prop} {y : W.Liberty} (H : Births ban free x i O B g k f z)
    (hc : ∀ s, compt s x) (hx : ¬ C.free ban x y) (he : ExactLift C ban x y free) (hj : C.Justified free)
    (hF : FreedomTest C compt free) (hR : RightsTest C free) (hS : SufferingTest C id {l | C.Justified l} free)
    (hfl : Floor C t ban → Floor C t free)
    (hcount : saved C i k ≤ taken C x g + feared C (O \ B) f + feared C B f) :
    ban ∉ OrderOfDecision C id {l | C.Justified l} compt t :=
  BarePregnancy.ban_not_kept H.case hc hx he hj hF hR hS hfl (by rwa [feared_split H.sub, ← add_assoc])

theorem Births.lowest (H : Births ban free x i O B g k f z)
    (hx : ∀ s s', 0 < k s → 0 < g s' → z ≤ C.welfare ban s' x ∧ C.welfare ban s i ≤ C.welfare free s' x)
    (hO : ∀ s s', 0 < k s → ∀ o ∈ O, o ∉ B → 0 < f s' o → z ≤ C.welfare ban s' o ∧ C.welfare ban s i ≤ C.welfare free s' o)
    (hl : ∀ s s', ∀ b ∈ B, 0 < k s → 0 < f s' b → k s ≤ f s' b) : Lowest ban free x i O g k f := by
  intro s s' hk
  rw [H.ended s hk]
  refine ⟨hx s s' hk, fun o ho h0 => ?_⟩
  by_cases hB : o ∈ B
  · have h1 := H.case.inside s
    rw [H.ended s hk] at h1
    rw [H.case.others s' o ho, H.unborn s' o hB h0]
    exact ⟨le_rfl, by linarith [hl s s' o hB hk h0]⟩
  · exact hO s s' hk o ho hB h0

theorem ban_kept_iff [DecidableEq W.Being] {compt : C.State → W.Being → Prop} {y : W.Liberty} (H : Births ban free x i O B g k f z)
    (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s) (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hl : Lowest ban free x i O g k f)
    (hb : ban ∈ C.feasible) (hfr : free ∈ C.feasible) (hmenu : ∀ l ∈ C.feasible, l = ban ∨ l = free)
    (hne : saved C i k ≠ taken C x g + feared C (O \ B) f + feared C B f)
    (hc : ∀ s, compt s x) (hx : ¬ C.free ban x y) (he : ExactLift C ban x y free) (hF : FreedomTest C compt free)
    (hR : RightsTest C free) (hS : SufferingTest C id {l | C.Justified l} free) (hfl : Floor C t ban → Floor C t free) :
    ban ∈ OrderOfDecision C id {l | C.Justified l} compt t ↔
      taken C x g + feared C (O \ B) f + feared C B f < saved C i k := by
  rw [add_assoc, ← feared_split H.sub] at hne ⊢
  exact BarePregnancy.ban_kept_iff H.case hg hk hf hl hb hfr hmenu hne hc hx he hF hR hS hfl

theorem kept_of_more {compt : C.State → W.Being → Prop} (H : Case ban free x i O g k f) (hg : ∀ s, 0 ≤ g s)
    (hb : ban ∈ C.feasible) (hmenu : ∀ l ∈ C.feasible, l = ban ∨ l = free) (hc : ∀ s, compt s x)
    (honly : ∀ b y, ¬ C.free ban b y → b = x) (hS : SufferingTest C id {l | C.Justified l} ban) (hR : RightsTest C ban)
    (hfl : Floor C t free → Floor C t ban) (h : taken C x g + feared C O f < saved C i k) :
    ban ∈ OrderOfDecision C id {l | C.Justified l} compt t := by
  classical
  have hneg : BareAnyTwo.net C (insert x (insert i O)) (C.welfare free) (C.welfare ban) < 0 := by
    have e : BareAnyTwo.net C (insert x (insert i O)) (C.welfare free) (C.welfare ban) =
        - BareAnyTwo.net C (insert x (insert i O)) (C.welfare ban) (C.welfare free) := by
      unfold BareAnyTwo.net
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, H.net hg]; linarith
  refine ⟨⟨hb, fun l hl hs => ?_⟩, fun l hl hd => ?_⟩
  · rcases hmenu l hl with rfl | rfl
    · exact superior_irrefl _ hs
    · exact BareAnyTwo.not_superior_of_net_neg H.same hneg hs
  · obtain ⟨-, Q, hQ, h1, h2⟩ := hd
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact h2 hS
    · refine h2 fun b y hy m hm he => ?_
      have hbx := honly b y hy
      subst hbx
      rcases hmenu m hm with rfl | rfl
      · exact absurd he.frees hy
      · exact (BarePregnancy.ban_passes_iff H hc).2 h
    · exact h2 hR
    · rcases hmenu l hl.1 with rfl | rfl
      · exact h2 h1
      · exact h2 (hfl h1)

section Every

variable (C i k B f) in

noncomputable def savedSet : Finset (C.State × W.Being) := (C.states.filter fun s => 0 < k s) ×ˢ {i}

variable (C B f) in

noncomputable def lostSet : Finset (C.State × W.Being) := (C.states ×ˢ B).filter fun j => 0 < f j.1 j.2

theorem mem_savedSet {j : C.State × W.Being} : j ∈ savedSet C i k ↔ 0 < k j.1 ∧ j.2 = i := by
  unfold savedSet
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_singleton]
  exact and_congr_left fun _ => and_iff_right (C.mem_states _)

theorem mem_lostSet {j : C.State × W.Being} : j ∈ lostSet C B f ↔ j.2 ∈ B ∧ 0 < f j.1 j.2 := by
  unfold lostSet
  rw [Finset.mem_filter, Finset.mem_product]
  exact and_congr_left fun _ => and_iff_right (C.mem_states _)

theorem sum_savedSet : ∑ j ∈ savedSet C i k, C.prob j.1 * C.chance j.2 = livesSaved C i k := by
  unfold savedSet livesSaved
  rw [Finset.sum_product]; exact Finset.sum_congr rfl fun s _ => by rw [Finset.sum_singleton]

open Classical in
theorem savedSet_sub : savedSet C i k ⊆ C.states ×ˢ insert x (insert i O) := fun j hj =>
  Finset.mem_product.2 ⟨C.mem_states _, by rw [(mem_savedSet.1 hj).2]; simp⟩

open Classical in
theorem lostSet_sub (h : B ⊆ O) : lostSet C B f ⊆ C.states ×ˢ insert x (insert i O) := fun _ hj =>
  Finset.mem_product.2 ⟨C.mem_states _, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h (mem_lostSet.1 hj).1))⟩

theorem births_of_prefers (H : Births ban free x i O B g k f z) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s)
    (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hx : ∀ s, 0 < g s → z < C.welfare ban s x)
    (hO : ∀ s, ∀ o ∈ O, o ∉ B → 0 < f s o → z < C.welfare ban s o) (h : C.Prefers free ban) :
    livesSaved C i k ≤ birthsLost C B f := by
  classical
  have h' := (FiniteLots.prefersP_iff (BareAnyTwo.onLots (insert x (insert i O)) H.case.same)).1 h
  rw [← sum_savedSet]
  refine count_of_weak (z := z) savedSet_sub (lostSet_sub H.sub) h' (fun j hj => ?_) (fun j hj => ?_) fun j hj h1 h2 => ?_
  · obtain ⟨h1, h2⟩ := mem_savedSet.1 hj
    have := H.case.inside j.1
    rw [H.ended _ h1] at this
    rw [h2, H.ended _ h1]
    exact ⟨rfl, by linarith⟩
  · obtain ⟨h1, h2⟩ := mem_lostSet.1 hj
    rw [H.case.others _ _ (H.sub h1), H.unborn _ _ h1 h2]; exact ⟨rfl, by linarith⟩
  · rcases Finset.mem_insert.1 (Finset.mem_product.1 hj).2 with e | hj'
    · rw [e, H.case.her]
      rcases (hg j.1).lt_or_eq with h3 | h3
      · exact Or.inl ⟨hx _ h3, by linarith [hx _ h3]⟩
      · exact Or.inr (by rw [← h3, add_zero])
    rcases Finset.mem_insert.1 hj' with e | hj''
    · have h3 : k j.1 = 0 := le_antisymm (not_lt.1 fun h3 => h1 (mem_savedSet.2 ⟨h3, e⟩)) (hk _)
      exact Or.inr (by rw [e, H.case.inside, h3, sub_zero])
    · rw [H.case.others _ _ hj'']
      rcases (hf j.1 j.2 hj'').lt_or_eq with h3 | h3
      · have := hO _ _ hj'' (fun hB => h2 (mem_lostSet.2 ⟨hB, h3⟩)) h3
        exact Or.inl ⟨this, by linarith⟩
      · exact Or.inr (by rw [← h3, add_zero])

theorem data (H : Births ban free x i O B g k f z) (hg : ∀ s, 0 ≤ g s) (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o)
    (h1 : ∀ s, k s ≤ ℓ) (h2 : ∀ s, ∀ b ∈ B, 0 < f s b → ℓ ≤ f s b) :
    (∀ j ∈ savedSet C i k, C.welfare free j.1 j.2 = z ∧ C.welfare ban j.1 j.2 ≤ z + ℓ) ∧
    (∀ j ∈ lostSet C B f, C.welfare ban j.1 j.2 = z ∧ z + ℓ ≤ C.welfare free j.1 j.2) ∧
    (∀ j ∈ savedSet C i k, j ∉ lostSet C B f) ∧
    ∀ j : C.State × W.Being, j ∉ savedSet C i k → C.welfare ban j.1 j.2 ≤ C.welfare free j.1 j.2 := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun _ hj hj' => ?_, fun j hj => ?_⟩
  · obtain ⟨h3, h4⟩ := mem_savedSet.1 hj
    have := H.case.inside j.1
    rw [H.ended _ h3] at this
    rw [h4, H.ended _ h3]; exact ⟨rfl, by linarith [h1 j.1]⟩
  · obtain ⟨h3, h4⟩ := mem_lostSet.1 hj
    rw [H.case.others _ _ (H.sub h3), H.unborn _ _ h3 h4]; exact ⟨rfl, by linarith [h2 _ _ h3 h4]⟩
  · exact H.case.iO (H.sub ((mem_savedSet.1 hj).2 ▸ (mem_lostSet.1 hj').1))
  · by_cases ex : j.2 = x
    · rw [ex, H.case.her]; linarith [hg j.1]
    by_cases ei : j.2 = i
    · rw [ei, H.case.inside]
      linarith [not_lt.1 fun h3 => hj (mem_savedSet.2 ⟨h3, ei⟩)]
    by_cases eO : j.2 ∈ O
    · rw [H.case.others _ _ eO]; linarith [hf j.1 _ eO]
    · exact (H.case.rest _ _ ex ei eO).ge

theorem prefers_of_births (H : Births ban free x i O B g k f z) (hg : ∀ s, 0 ≤ g s)
    (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hℓ : 0 ≤ ℓ) (h1 : ∀ s, k s ≤ ℓ) (h2 : ∀ s, ∀ b ∈ B, 0 < f s b → ℓ ≤ f s b)
    (hcount : livesSaved C i k ≤ birthsLost C B f) : C.Prefers free ban := by
  classical
  obtain ⟨d1, d2, d3, d4⟩ := data H hg hf h1 h2
  exact (FiniteLots.prefersP_iff (BareAnyTwo.onLots (insert x (insert i O)) H.case.same)).2
    (weak_of_count (z := z) (β := z + ℓ) savedSet_sub (lostSet_sub H.sub) BareAnyTwo.wt_nonneg (by linarith) d1 d2 d3
      (fun j _ h3 _ => d4 j h3) (by rw [sum_savedSet]; exact hcount))

theorem prefers_iff (H : Births ban free x i O B g k f z) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s)
    (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hx : ∀ s, 0 < g s → z < C.welfare ban s x)
    (hO : ∀ s, ∀ o ∈ O, o ∉ B → 0 < f s o → z < C.welfare ban s o) (hℓ : 0 ≤ ℓ) (h1 : ∀ s, k s ≤ ℓ)
    (h2 : ∀ s, ∀ b ∈ B, 0 < f s b → ℓ ≤ f s b) : C.Prefers free ban ↔ livesSaved C i k ≤ birthsLost C B f :=
  ⟨births_of_prefers H hg hk hf hx hO, prefers_of_births H hg hf hℓ h1 h2⟩

theorem rejected (H : Births ban free x i O B g k f z) (hg : ∀ s, 0 ≤ g s)
    (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hℓ : 0 ≤ ℓ) (h1 : ∀ s, k s ≤ ℓ) (h2 : ∀ s, ∀ b ∈ B, 0 < f s b → ℓ ≤ f s b)
    (hcount : livesSaved C i k ≤ birthsLost C B f) (hloss : ∃ s, 0 < g s) (hfr : free ∈ C.feasible) :
    C.Superior free ban ∧ ¬ C.Justified ban := by
  classical
  obtain ⟨d1, d2, d3, d4⟩ := data H hg hf h1 h2
  obtain ⟨s, hs⟩ := hloss
  have : C.Superior free ban := (FiniteLots.superior_iff (BareAnyTwo.onLots (insert x (insert i O)) H.case.same)).2
    (sup_of_count (z := z) (β := z + ℓ) savedSet_sub (lostSet_sub H.sub) BareAnyTwo.wt_nonneg (by linarith) d1 d2 d3
      (fun j _ h3 _ => d4 j h3) (by rw [sum_savedSet]; exact hcount)
      ⟨(s, x), Finset.mem_product.2 ⟨C.mem_states s, Finset.mem_insert_self _ _⟩,
        fun h3 => H.case.two (mem_savedSet.1 h3).2, fun h3 => H.case.xO (H.sub (mem_lostSet.1 h3).1), C.weight_pos _ _, by
          dsimp only; rw [H.case.her]; linarith⟩)
  exact ⟨this, not_justified_of_superior hfr this⟩

end Every

namespace Table

open Lex.Checks.TwoOffices (world)
open SmallTable (mk)

noncomputable def w (ℓ : ℝ) (e : Fin 3 → ℝ) (c : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (![80, 0, 80, ℓ, 0] : Fin 5 → ℝ) b else (![80 - c, 0, 30, ℓ - e s, 80] : Fin 5 → ℝ) b

noncomputable abbrev cT (ℓ : ℝ) (e : Fin 3 → ℝ) (c : ℝ) : Contract world := mk (w ℓ e c) Fear.fr

variable {ℓ c : ℝ} {e : Fin 3 → ℝ}

theorem births (he : ∀ s, e s = 0 ∨ e s = ℓ) : Births (C := cT ℓ e c) false true (2 : Fin 5) (4 : Fin 5)
    ({0, 3} : Finset (Fin 5)) ({3} : Finset (Fin 5)) (fun _ => 50) (fun _ => 80)
    (fun s (b : Fin 5) => if b = 3 then e s else c) 0 where
  case := by
    refine ⟨by decide, by decide, by decide, fun s => ?_, fun s => ?_, fun s o ho => ?_, fun s b h1 h2 h3 => ?_⟩
    · show (80 : ℝ) = 30 + 50; norm_num
    · show (0 : ℝ) = 80 - 80; norm_num
    · rcases Finset.mem_insert.1 ho with rfl | ho
      · show (80 : ℝ) = 80 - c + if (0 : Fin 5) = 3 then e s else c; rw [ite_eq_right (by decide)]; ring
      · rw [Finset.mem_singleton.1 ho]
        show ℓ = ℓ - e s + if (3 : Fin 5) = 3 then e s else c; rw [ite_eq_left rfl]; ring
    · change Fin 5 at b
      fin_cases b
      · exact absurd (by decide) h3
      · rfl
      · exact absurd rfl h1
      · exact absurd (by decide) h3
      · exact absurd rfl h2
  sub := by decide
  unborn s b hb h0 := by
    rw [Finset.mem_singleton.1 hb] at h0 ⊢
    change 0 < (if (3 : Fin 5) = 3 then e s else c) at h0
    rw [ite_eq_left rfl] at h0
    show ℓ - e s = 0
    rcases he s with h | h
    · rw [h] at h0; exact absurd h0 (lt_irrefl _)
    · rw [h, sub_self]
  ended _ _ := rfl

theorem saved_eq : saved (cT ℓ e c) (4 : Fin 5) (fun _ => 80) = 240 := by
  show ∑ _s : Fin 3, (1 : ℝ) * (1 * 80) = 240; norm_num

theorem taken_eq : taken (cT ℓ e c) (2 : Fin 5) (fun _ => 50) = 150 := by
  show ∑ _s : Fin 3, (1 : ℝ) * (1 * max 50 0) = 150; norm_num

theorem feared_eq : feared (cT ℓ e c) ({0, 3} : Finset (Fin 5)) (fun s (b : Fin 5) => if b = 3 then e s else c) =
    3 * c + ∑ s, e s := by
  show ∑ s : Fin 3, (1 : ℝ) * ∑ b ∈ ({0, 3} : Finset (Fin 5)), (1 : ℝ) * (if b = 3 then e s else c) = _
  simp only [Finset.sum_pair (show (0 : Fin 5) ≠ 3 by decide), Fin.sum_univ_three]
  norm_num; ring

theorem w_nonneg (hℓ : 0 ≤ ℓ) (hc : c ≤ 80) (he : ∀ s, e s ≤ ℓ) (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ w ℓ e c l s b := by
  have := he s
  cases l <;> fin_cases b <;> simp [w] <;> linarith

theorem suffering (hℓ : 0 ≤ ℓ) (hc : c ≤ 80) (he : ∀ s, e s ≤ ℓ) (S : Set (cT ℓ e c).Law) (l : Bool) :
    SufferingTest (cT ℓ e c) id S l := by
  have h0 : ∀ l : Bool, negS (cT ℓ e c) l = fun _ _ => 0 := fun l => SmallTable.negS_zero (w_nonneg hℓ hc he l)
  intro m _ hs
  rw [show negS (cT ℓ e c) m = fun _ _ => 0 from h0 m, show negS (cT ℓ e c) l = fun _ _ => 0 from h0 l] at hs
  exact absurd hs (CoreOD.superiorP_irrefl _)

theorem floor_iff (hℓ : 0 ≤ ℓ) (hc : c ≤ 80) (he : ∀ s, e s ≤ ℓ) {t : ℝ} (l : Bool) : Floor (cT ℓ e c) t l ↔ t ≤ 0 := by
  refine ⟨fun h => ?_, fun h s b => h.trans (w_nonneg hℓ hc he l s b)⟩
  have := h (0 : Fin 3) (1 : Fin 5)
  change t ≤ w ℓ e c l 0 1 at this
  cases l <;> simpa [w] using this

theorem lift : ExactLift (cT ℓ e c) false (2 : Fin 5) () true :=
  ⟨Or.inl rfl, fun _ _ hn => iff_of_true (Or.inl rfl) (Or.inr fun e => hn ⟨e, rfl⟩), fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem binds : ¬ (cT ℓ e c).free false (2 : Fin 5) () := by
  rintro (h | h)
  · exact Bool.noConfusion h
  · exact h rfl

theorem kept_iff (hc0 : 0 ≤ c) (hc : c ≤ 80) (he : ∀ s, e s = 0 ∨ e s = 80) (hne : 150 + 3 * c + ∑ s, e s ≠ 240)
    (compt : (cT 80 e c).State → world.Being → Prop) (hcomp : ∀ s, compt s (2 : Fin 5)) (t : ℝ) :
    (false : (cT 80 e c).Law) ∈ OrderOfDecision (cT 80 e c) id {l | (cT 80 e c).Justified l} compt t ↔
      150 + 3 * c + ∑ s, e s < 240 := by
  let _ : DecidableEq world.Being := inferInstanceAs (DecidableEq (Fin 5))
  have he' : ∀ s, e s ≤ 80 := fun s => by rcases he s with h | h <;> rw [h]; norm_num
  have he0 : ∀ s, 0 ≤ e s := fun s => by rcases he s with h | h <;> rw [h]; norm_num
  have H := births (c := c) he
  have hsum : taken (cT 80 e c) (2 : Fin 5) (fun _ => 50) +
      feared (cT 80 e c) (({0, 3} : Finset (Fin 5)) \ {3}) (fun s (b : Fin 5) => if b = 3 then e s else c) +
      feared (cT 80 e c) ({3} : Finset (Fin 5)) (fun s (b : Fin 5) => if b = 3 then e s else c) =
      150 + 3 * c + ∑ s, e s := by
    rw [add_assoc, ← feared_split (C := cT 80 e c) H.sub, taken_eq, feared_eq]; ring
  have h := ban_kept_iff (t := t) (y := ()) H (fun _ => by norm_num) (fun _ => by norm_num)
    (fun s o _ => by split_ifs; exacts [he0 s, hc0])
    (H.lowest (fun _ _ _ _ => ⟨show (0 : ℝ) ≤ 30 by norm_num, show (80 : ℝ) ≤ 80 from le_rfl⟩)
      (fun _ _ _ o ho hB _ => by
        rcases Finset.mem_insert.1 ho with rfl | ho
        · exact ⟨show (0 : ℝ) ≤ 80 - c by linarith, show (80 : ℝ) ≤ 80 from le_rfl⟩
        · exact absurd ho hB)
      fun _ s b hb _ h0 => by
        rw [Finset.mem_singleton.1 hb] at h0 ⊢
        change 0 < (if (3 : Fin 5) = 3 then e s else c) at h0
        show (80 : ℝ) ≤ if (3 : Fin 5) = 3 then e s else c
        rw [ite_eq_left rfl] at h0 ⊢
        rcases he s with h | h
        · rw [h] at h0; exact absurd h0 (lt_irrefl _)
        · exact h.ge)
    (Set.mem_univ _) (Set.mem_univ _) (fun l _ => by cases l; exacts [Or.inl rfl, Or.inr rfl])
    (by rw [hsum, saved_eq]; exact hne.symm) hcomp (binds (ℓ := 80) (e := e) (c := c)) (lift (ℓ := 80) (e := e) (c := c)) (freedomTest_of_free _ fun _ _ => Or.inl rfl)
    (SmallTable.rights _) (suffering (by norm_num) hc he' _ true)
    fun hfl => (floor_iff (by norm_num) hc he' true).2 ((floor_iff (by norm_num) hc he' false).1 hfl)
  rw [hsum, saved_eq] at h
  exact h

theorem one_birth : (cT 80 (fun _ => 80) 1).Superior true false ∧ ¬ (cT 80 (fun _ => 80) 1).Justified false := by
  refine rejected (ℓ := 80) (births fun _ => Or.inr rfl) (fun _ => by norm_num)
    (fun s o _ => by split_ifs <;> norm_num) (by norm_num) (fun _ => le_rfl) (fun s b hb _ => ?_) ?_
    ⟨(0 : Fin 3), by norm_num⟩ (Set.mem_univ _)
  · rw [Finset.mem_singleton.1 hb]; show (80 : ℝ) ≤ if (3 : Fin 5) = 3 then 80 else 1; norm_num
  · rw [← sum_savedSet]
    unfold birthsLost savedSet
    refine le_of_eq ?_
    rw [Finset.sum_product, Finset.filter_true_of_mem fun _ _ => by norm_num, Finset.filter_true_of_mem fun j hj => by
      rw [Finset.mem_singleton.1 (Finset.mem_product.1 hj).2]
      show (0 : ℝ) < if (3 : Fin 5) = 3 then 80 else 1; norm_num, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_singleton, Finset.sum_singleton]

theorem ew_eq (ζ c : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) :
    (⟨fun (l : Bool) (b : Fin 5) => l = true ∨ b ≠ 3, ζ⟩ : CoreExtPopulation.Pop (cT 80 (fun _ => 0) c)).ew l s b =
      w 80 (fun _ => 80 - ζ) c l s b := by
  show (@ite ℝ (l = true ∨ b ≠ 3) (Classical.propDecidable _) (w 80 (fun _ => 0) c l s b) ζ) = _
  cases l <;> fin_cases b <;> simp [w]

theorem ban_stays (compt : (cT 80 (fun _ => 0) 1).State → world.Being → Prop) (hcomp : ∀ s, compt s (2 : Fin 5)) (t : ℝ) :
    (false : (cT 80 (fun _ => 0) 1).Law) ∈
      OrderOfDecision (cT 80 (fun _ => 0) 1) id {l | (cT 80 (fun _ => 0) 1).Justified l} compt t :=
  (kept_iff (by norm_num) (by norm_num) (fun _ => Or.inl rfl) (by norm_num) compt hcomp t).2 (by norm_num)

theorem thirty (hc0 : 0 ≤ c) (hc : c ≤ 80) (hne : c ≠ 30) (compt : (cT 80 (fun _ => 0) c).State → world.Being → Prop)
    (hcomp : ∀ s, compt s (2 : Fin 5)) (t : ℝ) : (false : (cT 80 (fun _ => 0) c).Law) ∈
      OrderOfDecision (cT 80 (fun _ => 0) c) id {l | (cT 80 (fun _ => 0) c).Justified l} compt t ↔ c < 30 := by
  rw [kept_iff hc0 hc (fun _ => Or.inl rfl)
    (by rw [Finset.sum_const_zero]; intro h; exact hne (by linarith)) compt hcomp t, Finset.sum_const_zero]
  constructor <;> intro h <;> linarith

theorem two_for_three (compt : (cT 80 (fun s => if s = 0 then 0 else 80) 1).State → world.Being → Prop)
    (hcomp : ∀ s, compt s (2 : Fin 5)) (t : ℝ) :
    (false : (cT 80 (fun s => if s = 0 then 0 else 80) 1).Law) ∉ OrderOfDecision (cT 80 (fun s => if s = 0 then 0 else 80) 1)
      id {l | (cT 80 (fun s => if s = 0 then 0 else 80) 1).Justified l} compt t ∧
    ¬ (cT 80 (fun s => if s = 0 then 0 else 80) 1).Prefers true false := by
  have he : ∀ s : Fin 3, (if s = 0 then (0 : ℝ) else 80) = 0 ∨ (if s = 0 then (0 : ℝ) else 80) = 80 := fun s => by
    split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  have hs : ∑ s : Fin 3, (if s = 0 then (0 : ℝ) else 80) = 160 := by norm_num [Fin.sum_univ_three]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (kept_iff (by norm_num) (by norm_num) he (by rw [hs]; norm_num) compt hcomp t).1 h
    rw [hs] at this; norm_num at this
  · have hx := births_of_prefers (births (c := 1) he) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun s o _ => by split_ifs <;> norm_num) (fun _ _ => show (0 : ℝ) < 30 by norm_num)
      (fun s o ho hB _ => by
        rcases Finset.mem_insert.1 ho with rfl | ho
        · exact show (0 : ℝ) < 80 - 1 by norm_num
        · exact absurd ho hB) h
    have e1 : livesSaved (cT 80 (fun s => if s = 0 then 0 else 80) 1) (4 : Fin 5) (fun _ => 80) = 3 := by
      show ∑ _s ∈ (univ : Finset (Fin 3)) with (0 : ℝ) < 80, (1 : ℝ) * 1 = 3
      rw [Finset.filter_true_of_mem fun _ _ => by norm_num]; norm_num
    have e2 : birthsLost (cT 80 (fun s => if s = 0 then 0 else 80) 1) ({3} : Finset (Fin 5))
        (fun s (b : Fin 5) => if b = 3 then (if (s : Fin 3) = 0 then 0 else 80) else 1) = 2 := by
      show ∑ j ∈ (univ : Finset (Fin 3)) ×ˢ ({3} : Finset (Fin 5)) with
        (0 : ℝ) < (if j.2 = 3 then (if j.1 = 0 then (0 : ℝ) else 80) else 1), (1 : ℝ) * 1 = 2
      rw [Finset.sum_filter, Finset.sum_product]
      simp only [Finset.sum_singleton, Fin.sum_univ_three]
      norm_num
    rw [e1, e2] at hx; norm_num at hx

theorem short_lives (compt : (cT 20 (fun _ => 20) 1).State → world.Being → Prop) (hcomp : ∀ s, compt s (2 : Fin 5)) {t : ℝ} :
    (false : (cT 20 (fun _ => 20) 1).Law) ∈
      OrderOfDecision (cT 20 (fun _ => 20) 1) id {l | (cT 20 (fun _ => 20) 1).Justified l} compt t := by
  refine kept_of_more (births fun _ => Or.inr rfl).case (fun _ => by norm_num) (Set.mem_univ _)
    (fun l _ => by cases l; exacts [Or.inl rfl, Or.inr rfl]) hcomp (fun b _ hy => ?_)
    (suffering (by norm_num) (by norm_num) (fun _ => le_rfl) _ false) (SmallTable.rights _) (fun h => ?_) ?_
  · by_contra hb; exact hy (Or.inr hb)
  · exact (floor_iff (by norm_num) (by norm_num) (fun _ => le_rfl) false).2
      ((floor_iff (by norm_num) (by norm_num) (fun _ => le_rfl) true).1 h)
  · rw [taken_eq, feared_eq, saved_eq]; norm_num

end Table

#print axioms ban_passes_iff
#print axioms ban_not_kept
#print axioms ban_kept_iff
#print axioms kept_of_more
#print axioms births_of_prefers
#print axioms prefers_of_births
#print axioms prefers_iff
#print axioms rejected
#print axioms Table.kept_iff
#print axioms Table.one_birth
#print axioms Table.ew_eq
#print axioms Table.ban_stays
#print axioms Table.thirty
#print axioms Table.two_for_three
#print axioms Table.short_lives

end Lex.BareBirths
