import Lex.BareProperty

namespace Lex.BarePregnancy

open Finset Contract Filter

variable {W : World} {C : Contract W}

structure Case (ban free : C.Law) (x i : W.Being) (O : Finset W.Being) (g k : C.State → ℝ) (f : C.State → W.Being → ℝ) :
    Prop where
  two : x ≠ i
  xO : x ∉ O
  iO : i ∉ O
  her : ∀ s, C.welfare free s x = C.welfare ban s x + g s
  inside : ∀ s, C.welfare free s i = C.welfare ban s i - k s
  others : ∀ s, ∀ o ∈ O, C.welfare free s o = C.welfare ban s o + f s o
  rest : ∀ s b, b ≠ x → b ≠ i → b ∉ O → C.welfare free s b = C.welfare ban s b

variable {ban free : C.Law} {x i : W.Being} {O : Finset W.Being} {g k : C.State → ℝ} {f : C.State → W.Being → ℝ}

noncomputable def saved (C : Contract W) (i : W.Being) (k : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.chance i * k s)

noncomputable def taken (C : Contract W) (x : W.Being) (g : C.State → ℝ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.chance x * max (g s) 0)

noncomputable def feared (C : Contract W) (O : Finset W.Being) (f : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * ∑ o ∈ O, C.chance o * f s o

open Classical in
theorem Case.same (H : Case ban free x i O g k f) (s : C.State) (b : W.Being) (hb : b ∉ insert x (insert i O)) :
    C.welfare free s b = C.welfare ban s b := by
  simp only [Finset.mem_insert, not_or] at hb; exact H.rest s b hb.1 hb.2.1 hb.2.2

open Classical in

theorem Case.part (H : Case ban free x i O g k f) {mid : C.Law} {A : C.State → Prop}
    (hm : ∀ s b, C.welfare mid s b = if A s then C.welfare free s b else C.welfare ban s b) :
    Case ban mid x i O (fun s => if A s then g s else 0) (fun s => if A s then k s else 0)
      fun s b => if A s then f s b else 0 where
  two := H.two
  xO := H.xO
  iO := H.iO
  her s := by rw [hm]; split_ifs <;> simp [H.her]
  inside s := by rw [hm]; split_ifs <;> simp [H.inside]
  others s o ho := by rw [hm]; split_ifs <;> simp [H.others s o ho]
  rest s b h1 h2 h3 := by rw [hm]; split_ifs <;> simp [H.rest s b h1 h2 h3]

open Classical in

theorem ban_passes_iff {compt : C.State → W.Being → Prop} (H : Case ban free x i O g k f) (hc : ∀ s, compt s x) :
    (∀ᶠ T in atTop, valueP C T id (judged C compt ban free x) < C.value T id ban) ↔
      taken C x g + feared C O f < saved C i k := by
  have hxi : x ∉ insert i O := by simp only [Finset.mem_insert, not_or]; exact ⟨H.two, H.xO⟩
  rw [BareProperty.freedom_clause_iff (Finset.mem_insert_self x (insert i O)) H.same hc, Finset.erase_insert hxi]
  have e1 : ∑ s ∈ C.states, C.prob s * (C.chance x * max (C.welfare free s x - C.welfare ban s x) 0) = taken C x g :=
    Finset.sum_congr rfl fun s _ => by rw [H.her, add_sub_cancel_left]
  have e2 : ∑ s ∈ C.states, C.prob s * ∑ b ∈ insert i O, C.chance b * (C.welfare ban s b - C.welfare free s b) =
      saved C i k - feared C O f := by
    unfold saved feared
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_insert H.iO, H.inside, ← mul_sub]
    congr 1
    have : ∑ b ∈ O, C.chance b * (C.welfare ban s b - C.welfare free s b) = - ∑ o ∈ O, C.chance o * f s o := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun o ho => by rw [H.others s o ho]; ring
    rw [this]; ring
  rw [e1, e2, lt_sub_iff_add_lt]

theorem floor_of_low {t : ℝ} (h : ∀ s b, C.welfare free s b < C.welfare ban s b → ∃ s' b', C.welfare ban s' b' ≤ C.welfare free s b)
    (hf : Floor C t ban) : Floor C t free := fun s b => by
  rcases le_or_gt (C.welfare ban s b) (C.welfare free s b) with hle | hlt
  · exact (hf s b).trans hle
  · obtain ⟨s', b', h'⟩ := h s b hlt; exact (hf s' b').trans h'

theorem suffering_of_least {S : Set C.Law} (h : ∀ l ∈ S, ∀ s b, C.suffering free s b ≤ C.suffering l s b) :
    SufferingTest C id S free := by
  rintro l hl ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, hT⟩ := hlt.exists
  exact absurd hT (not_lt.2 (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg (h l hl s b))) (C.weight_pos s b).le))

theorem ban_not_kept {compt : C.State → W.Being → Prop} {t : ℝ} {ℓ : W.Liberty} (H : Case ban free x i O g k f)
    (hc : ∀ s, compt s x) (hx : ¬ C.free ban x ℓ) (he : ExactLift C ban x ℓ free) (hj : C.Justified free)
    (hF : FreedomTest C compt free) (hR : RightsTest C free) (hS : SufferingTest C id {l | C.Justified l} free)
    (hfl : Floor C t ban → Floor C t free) (hcount : saved C i k ≤ taken C x g + feared C O f) :
    ban ∉ OrderOfDecision C id {l | C.Justified l} compt t := by
  have hno : ¬ FreedomTest C compt ban := fun h =>
    absurd ((ban_passes_iff H hc).1 (h x ℓ hx free hj.1 he)) (not_lt.2 hcount)
  rintro ⟨-, hd⟩
  refine hd free hj ⟨?_, FreedomTest C compt, by simp [odTests], hF, hno⟩
  intro Q hQ
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  exacts [fun _ => hS, fun _ => hF, fun _ => hR, hfl]

def Lowest (ban free : C.Law) (x i : W.Being) (O : Finset W.Being) (g k : C.State → ℝ) (f : C.State → W.Being → ℝ) : Prop :=
  ∀ s s', 0 < k s → (0 < g s' → C.welfare free s i ≤ C.welfare ban s' x ∧ C.welfare ban s i ≤ C.welfare free s' x) ∧
    ∀ o ∈ O, 0 < f s' o → C.welfare free s i ≤ C.welfare ban s' o ∧ C.welfare ban s i ≤ C.welfare free s' o

open Classical in
theorem Case.net (H : Case ban free x i O g k f) (hg : ∀ s, 0 ≤ g s) :
    BareAnyTwo.net C (insert x (insert i O)) (C.welfare ban) (C.welfare free) =
      saved C i k - (taken C x g + feared C O f) := by
  have hxi : x ∉ insert i O := by simp only [Finset.mem_insert, not_or]; exact ⟨H.two, H.xO⟩
  unfold BareAnyTwo.net saved taken feared
  rw [Finset.sum_product, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [Finset.sum_insert hxi, Finset.sum_insert H.iO, H.her, H.inside, max_eq_left (hg s), Finset.mul_sum]
  have : ∑ b ∈ O, C.prob s * C.chance b * (C.welfare ban s b - C.welfare free s b) =
      - ∑ o ∈ O, C.prob s * (C.chance o * f s o) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun o ho => by rw [H.others s o ho]; ring
  rw [this]; ring

theorem Case.borne (H : Case ban free x i O g k f) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s) (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o)
    (hl : Lowest ban free x i O g k f) : BareAnyTwo.Borne (C := C) (C.welfare ban) (C.welfare free) := by
  intro s b s' b' h1 h2
  have hb : b = i ∧ 0 < k s := by
    by_cases ex : b = x
    · subst ex; rw [H.her] at h1; linarith [hg s]
    by_cases ei : b = i
    · subst ei; rw [H.inside] at h1; exact ⟨rfl, by linarith⟩
    by_cases eO : b ∈ O
    · rw [H.others s b eO] at h1; linarith [hf s b eO]
    · rw [H.rest s b ex ei eO] at h1; exact absurd h1 (lt_irrefl _)
  obtain ⟨rfl, hks⟩ := hb
  by_cases ex : b' = x
  · subst ex; exact (hl s s' hks).1 (by rw [H.her] at h2; linarith)
  by_cases ei : b' = b
  · subst ei; rw [H.inside] at h2; linarith [hk s']
  by_cases eO : b' ∈ O
  · exact (hl s s' hks).2 b' eO (by rw [H.others s' b' eO] at h2; linarith)
  · rw [H.rest s' b' ex ei eO] at h2; exact absurd h2 (lt_irrefl _)

theorem ban_prefers_iff (H : Case ban free x i O g k f) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s)
    (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hl : Lowest ban free x i O g k f) :
    C.Prefers ban free ↔ taken C x g + feared C O f ≤ saved C i k := by
  classical
  rw [BareAnyTwo.prefers_iff_net (S := insert x (insert i O)) (fun s b hb => (H.same s b hb).symm) (H.borne hg hk hf hl),
    H.net hg, sub_nonneg]

theorem permission_rejected (H : Case ban free x i O g k f) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s)
    (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hl : Lowest ban free x i O g k f) (hb : ban ∈ C.feasible)
    (h : taken C x g + feared C O f < saved C i k) : ¬ C.Justified free := by
  classical
  refine not_justified_of_superior hb (BareAnyTwo.superior_of_net (S := insert x (insert i O))
    (fun s b hb => (H.same s b hb).symm) (H.borne hg hk hf hl) ?_)
  rw [H.net hg]; linarith

theorem permission_justified (H : Case ban free x i O g k f) (hg : ∀ s, 0 ≤ g s) (hf : free ∈ C.feasible)
    (hmenu : ∀ l ∈ C.feasible, l = ban ∨ l = free) (h : saved C i k < taken C x g + feared C O f) : C.Justified free := by
  classical
  refine ⟨hf, fun l hl hs => ?_⟩
  rcases hmenu l hl with rfl | rfl
  · refine BareAnyTwo.not_superior_of_net_neg (S := insert x (insert i O)) (fun s b hb => (H.same s b hb).symm) ?_ hs
    rw [H.net hg]; linarith
  · exact superior_irrefl _ hs

theorem ban_kept_iff {compt : C.State → W.Being → Prop} {t : ℝ} {ℓ : W.Liberty} (H : Case ban free x i O g k f)
    (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, 0 ≤ k s) (hf : ∀ s, ∀ o ∈ O, 0 ≤ f s o) (hl : Lowest ban free x i O g k f)
    (hb : ban ∈ C.feasible) (hfr : free ∈ C.feasible) (hmenu : ∀ l ∈ C.feasible, l = ban ∨ l = free)
    (hne : saved C i k ≠ taken C x g + feared C O f)
    (hc : ∀ s, compt s x) (hx : ¬ C.free ban x ℓ) (he : ExactLift C ban x ℓ free) (hF : FreedomTest C compt free)
    (hR : RightsTest C free) (hS : SufferingTest C id {l | C.Justified l} free) (hfl : Floor C t ban → Floor C t free) :
    ban ∈ OrderOfDecision C id {l | C.Justified l} compt t ↔ taken C x g + feared C O f < saved C i k := by
  classical
  constructor
  · intro h
    by_contra hn
    have hlt := lt_of_le_of_ne (not_lt.1 hn) hne
    exact ban_not_kept H hc hx he (permission_justified H hg hfr hmenu hlt) hF hR hS hfl hlt.le h
  · intro h
    have hs : C.Superior ban free := BareAnyTwo.superior_of_net (S := insert x (insert i O))
      (fun s b hb => (H.same s b hb).symm) (H.borne hg hk hf hl) (by rw [H.net hg]; linarith)
    have hset : ({l | C.Justified l} : Set C.Law) = {ban} := by
      ext l
      constructor
      · intro hj
        rcases hmenu l hj.1 with rfl | rfl
        · rfl
        · exact absurd hs (hj.2 _ hb)
      · rintro rfl
        refine ⟨hb, fun l' hl' hs' => ?_⟩
        rcases hmenu l' hl' with rfl | rfl
        · exact superior_irrefl _ hs'
        · exact CoreOD.superiorP_irrefl (C := C) _ (CoreOD.superiorP_trans hs' hs)
    rw [hset, FiniteLots.od_singleton]; rfl

theorem multiple_iff {m : ℝ} (hm : feared C O f = m * taken C x g) :
    saved C i k ≤ taken C x g + feared C O f ↔ saved C i k ≤ (1 + m) * taken C x g := by
  rw [hm, one_add_mul]

example : ((80 : ℝ) ≤ (1 + 3 / 5) * 50 ∧ ∀ m : ℝ, m < 3 / 5 → (1 + m) * 50 < 80) ∧
    ((17 / 20 * 80 : ℝ) ≤ (1 + 29 / 5) * (1 / 5 * 50) ∧ ∀ m : ℝ, m < 29 / 5 → (1 + m) * (1 / 5 * 50) < 17 / 20 * 80) := by
  refine ⟨⟨by norm_num, fun m hm => by linarith⟩, by norm_num, fun m hm => by linarith⟩

theorem delivery_prefers_iff {deliver ending : C.Law} {up d : C.State → ℝ}
    (H : BareProperty.Relief ending deliver {x} i up fun s _ => d s) :
    C.Prefers deliver ending ↔ ∑ s ∈ C.states, C.prob s * (C.chance x * d s) ≤ ∑ s ∈ C.states, C.prob s * (C.chance i * up s) := by
  rw [BareProperty.relief_prefers_iff H]; simp only [Finset.sum_singleton]

theorem levels_weak_iff {ι : Type*} {P : Finset ι} {w u v : ι → ℝ} {z β : ℝ} (hw : ∀ j ∈ P, 0 ≤ w j) (hz : z < β)
    (hcase : ∀ j ∈ P, (v j = z ∧ u j = β) ∨ (v j = β ∧ u j = z) ∨ (z < v j ∧ v j ≤ u j)) :
    FiniteLots.Weak P w u v ↔ ∑ j ∈ P with v j = β ∧ u j = z, w j ≤ ∑ j ∈ P with v j = z ∧ u j = β, w j := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  constructor
  · intro h
    obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, z < c ∧ c ≤ β ∧ ∀ j ∈ P, z < v j → c ≤ v j := by
      by_cases hQ : (P.filter fun j => z < v j).Nonempty
      · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ v hQ
        exact ⟨min β (v m), lt_min hz (Finset.mem_filter.1 hm).2, min_le_left _ _, fun j hj hlt =>
          (min_le_right _ _).trans (hmin j (Finset.mem_filter.2 ⟨hj, hlt⟩))⟩
      · exact ⟨β, hz, le_rfl, fun j hj hlt => absurd ⟨j, Finset.mem_filter.2 ⟨hj, hlt⟩⟩ hQ⟩
    have key := h _ (chooser_min c)
    have e : ∀ j ∈ P, w j * min (u j) c - w j * min (v j) c =
        (c - z) * ((if v j = z ∧ u j = β then w j else 0) - if v j = β ∧ u j = z then w j else 0) := by
      intro j hj
      rcases hcase j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h : z = β ∧ β = z => hz.ne h.1), min_eq_right hc2,
          min_eq_left hc1.le]; ring
      · rw [h1, h2, ite_eq_right (fun h : β = z ∧ z = β => hz.ne' h.1), ite_eq_left ⟨rfl, rfl⟩, min_eq_right hc2,
          min_eq_left hc1.le]; ring
      · have h3 := hc3 j hj h1
        rw [min_eq_right h3, min_eq_right (h3.trans h2), ite_eq_right (fun h : v j = z ∧ u j = β => h1.ne' h.1),
          ite_eq_right (fun h : v j = β ∧ u j = z => by linarith [h.1, h.2])]; ring
    have h2 : 0 ≤ ∑ j ∈ P, (w j * min (u j) c - w j * min (v j) c) := by rw [Finset.sum_sub_distrib]; linarith
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib] at h2
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 (sub_pos.2 hc1))
  · intro h φ hφ
    have hφz : 0 ≤ φ β - φ z := sub_nonneg.2 (hφ.1 hz.le)
    have e : ∀ j ∈ P, (φ β - φ z) * ((if v j = z ∧ u j = β then w j else 0) - if v j = β ∧ u j = z then w j else 0) ≤
        w j * φ (u j) - w j * φ (v j) := by
      intro j hj
      rcases hcase j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h : z = β ∧ β = z => hz.ne h.1)]; linarith
      · rw [h1, h2, ite_eq_right (fun h : β = z ∧ z = β => hz.ne' h.1), ite_eq_left ⟨rfl, rfl⟩]; linarith
      · rw [ite_eq_right (fun h : v j = z ∧ u j = β => h1.ne' h.1),
          ite_eq_right (fun h : v j = β ∧ u j = z => by linarith [h.1, h.2])]
        nlinarith [mul_nonneg (hw j hj) (sub_nonneg.2 (hφ.1 h2))]
    have := Finset.sum_le_sum e
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
    have := mul_nonneg hφz (sub_nonneg.2 h)
    linarith

theorem lives_prefers_iff {S : Finset W.Being} {u v : C.State → W.Being → ℝ} {z β : ℝ} (hz : z < β)
    (ho : ∀ s b, b ∉ S → u s b = v s b)
    (hcase : ∀ s, ∀ b ∈ S, (v s b = z ∧ u s b = β) ∨ (v s b = β ∧ u s b = z) ∨ (z < v s b ∧ v s b ≤ u s b)) :
    PrefersP C u v ↔
      ∑ j ∈ C.states ×ˢ S with v j.1 j.2 = β ∧ u j.1 j.2 = z, C.prob j.1 * C.chance j.2 ≤
        ∑ j ∈ C.states ×ˢ S with v j.1 j.2 = z ∧ u j.1 j.2 = β, C.prob j.1 * C.chance j.2 := by
  rw [FiniteLots.prefersP_iff (BareAnyTwo.onLots S ho)]
  exact levels_weak_iff BareAnyTwo.wt_nonneg hz fun j hj => hcase j.1 j.2 (Finset.mem_product.1 hj).2

theorem lives_superiorP {S : Finset W.Being} {u v : C.State → W.Being → ℝ} {z β : ℝ} (hz : z < β)
    (ho : ∀ s b, b ∉ S → u s b = v s b)
    (hcase : ∀ s, ∀ b ∈ S, (v s b = z ∧ u s b = β) ∨ (v s b = β ∧ u s b = z) ∨ (z < v s b ∧ v s b ≤ u s b))
    (hcount : ∑ j ∈ C.states ×ˢ S with v j.1 j.2 = β ∧ u j.1 j.2 = z, C.prob j.1 * C.chance j.2 ≤
      ∑ j ∈ C.states ×ˢ S with v j.1 j.2 = z ∧ u j.1 j.2 = β, C.prob j.1 * C.chance j.2)
    (hgain : ∃ s, ∃ b ∈ S, z < v s b ∧ v s b < u s b) : SuperiorP C u v := by
  classical
  have hO := BareAnyTwo.onLots (C := C) S ho
  rw [FiniteLots.superiorP_iff hO]
  refine ⟨(levels_weak_iff BareAnyTwo.wt_nonneg hz fun j hj => hcase j.1 j.2 (Finset.mem_product.1 hj).2).2 hcount,
    id, chooser_id, ?_⟩
  rw [Finset.sum_filter, Finset.sum_filter] at hcount
  obtain ⟨s, b, hb, h1, h2⟩ := hgain
  have e : ∀ j ∈ C.states ×ˢ S, (β - z) * ((if v j.1 j.2 = z ∧ u j.1 j.2 = β then C.prob j.1 * C.chance j.2 else 0) -
      if v j.1 j.2 = β ∧ u j.1 j.2 = z then C.prob j.1 * C.chance j.2 else 0) ≤
      C.prob j.1 * C.chance j.2 * u j.1 j.2 - C.prob j.1 * C.chance j.2 * v j.1 j.2 := by
    intro j hj
    have hw : 0 < C.prob j.1 * C.chance j.2 := C.weight_pos _ _
    rcases hcase j.1 j.2 (Finset.mem_product.1 hj).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h : z = β ∧ β = z => hz.ne h.1)]; linarith
    · rw [h1, h2, ite_eq_right (fun h : β = z ∧ z = β => hz.ne' h.1), ite_eq_left ⟨rfl, rfl⟩]; linarith
    · rw [ite_eq_right (fun h : v j.1 j.2 = z ∧ u j.1 j.2 = β => h1.ne' h.1),
        ite_eq_right (fun h : v j.1 j.2 = β ∧ u j.1 j.2 = z => by linarith [h.1, h.2])]
      nlinarith [mul_nonneg hw.le (sub_nonneg.2 h2)]
  have hlt := Finset.sum_lt_sum e ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, by
    have hw : 0 < C.prob s * C.chance b := C.weight_pos _ _
    dsimp only
    rw [ite_eq_right (fun h : v s b = z ∧ u s b = β => h1.ne' h.1),
      ite_eq_right (fun h : v s b = β ∧ u s b = z => by linarith [h.1, h.2])]
    nlinarith [mul_pos hw (sub_pos.2 h2)]⟩
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hlt
  have := mul_nonneg (sub_pos.2 hz).le (sub_nonneg.2 hcount)
  simp only [id]
  linarith

theorem ban_vs_permission_iff {h r s q m g a L b z : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (ha : z < a - r * L) (hb : z < b) :
    (∀ φ : ℝ → ℝ, Chooser φ →
      h * φ (a - r * L) + h * s * φ b + h * (1 - s) * φ z + h * r * m * φ z + h * (1 - r) * m * φ b + g * φ z
        ≤ h * φ a + h * q * φ b + h * (1 - q) * φ z + h * m * φ b + g * φ b)
      ↔ h * (s - q) ≤ g + h * r * m := by
  constructor
  · intro H
    obtain ⟨c, h1, h2⟩ := exists_between (lt_min ha hb)
    have h3 := H _ (chooser_min c)
    have h4 : c ≤ a - r * L := h2.le.trans (min_le_left _ _)
    rw [min_eq_right h4, min_eq_right (h2.le.trans (min_le_right _ _)), min_eq_left h1.le,
      min_eq_right (h4.trans (by nlinarith [mul_nonneg hr hL]))] at h3
    have h5 : 0 ≤ (g + h * r * m - h * (s - q)) * (c - z) := by nlinarith
    linarith [nonneg_of_mul_nonneg_left h5 (sub_pos.2 h1)]
  · intro H φ hφ
    have h1 : 0 ≤ h * (φ a - φ (a - r * L)) :=
      mul_nonneg hh.le (sub_nonneg.2 (hφ.1 (by nlinarith [mul_nonneg hr hL])))
    have h2 : 0 ≤ (g + h * r * m - h * (s - q)) * (φ b - φ z) :=
      mul_nonneg (by linarith) (sub_nonneg.2 (hφ.1 hb.le))
    nlinarith

theorem ban_total_iff {h r s q m g a L b : ℝ} :
    h * (a - r * L) + h * s * b + h * (1 - r) * m * b ≤ h * a + h * q * b + h * m * b + g * b
      ↔ 0 ≤ h * r * L + (g + h * r * m - h * (s - q)) * b := by
  constructor <;> intro H <;> nlinarith

theorem third_payer_beats_duty_iff {a u x C k : ℝ} (hC : 0 < C) (hk : 0 < k) (hx : a ≤ x - k) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (a - C) + φ u + φ x ≤ φ a + φ u + φ (x - k)) ↔ k ≤ C := by
  constructor
  · intro H; have := H id chooser_id; simp only [id] at this; linarith
  · intro H φ hφ
    have := (General.Thresholds.pair_iff (a := a - C) (b := x) (a' := a) (b' := x - k)).2
      ⟨by rw [min_eq_left (by linarith), min_eq_left hx]; linarith, by linarith⟩ φ hφ
    linarith

theorem third_payer_beats_liberty_iff {a u z x k : ℝ} (hk : 0 < k) (hz : z < u) (hx : z ≤ x - k) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ a + φ z + φ x ≤ φ a + φ u + φ (x - k)) ↔ k ≤ u - z := by
  constructor
  · intro H; have := H id chooser_id; simp only [id] at this; linarith
  · intro H φ hφ
    have := (General.Thresholds.pair_iff (a := z) (b := x) (a' := u) (b' := x - k)).2
      ⟨by rw [min_eq_left (by linarith : z ≤ x)]; exact le_min hz.le hx, by linarith⟩ φ hφ
    linarith

theorem continue_iff {a b c e σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hb : e < b) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ a + φ e ≤ φ (a - c) + (σ * φ b + (1 - σ) * φ e)) ↔
      e ≤ a - c ∧ c ≤ σ * (min a b - e) := by
  constructor
  · intro H
    have h1 : e ≤ a - c := by
      by_contra hlt
      rw [not_le] at hlt
      have := H _ (chooser_min e)
      rw [min_eq_left hlt.le, min_eq_right hb.le, min_self] at this
      have : a - c < min a e := lt_min (by linarith) hlt
      linarith
    refine ⟨h1, ?_⟩
    have := H _ (chooser_min a)
    rw [min_self, min_eq_left (by linarith : e ≤ a), min_eq_left (by linarith : a - c ≤ a), min_comm b a] at this
    linarith
  · rintro ⟨h1, h2⟩ φ hφ
    have key : FiniteLots.Weak (univ : Finset (Fin 3)) ![1, σ, 1 - σ] ![a - c, b, e] ![a, e, e] := by
      refine FiniteLots.weak_iff_caps.2 fun t => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
      suffices min a t - min (a - c) t ≤ σ * (min b t - min e t) by linarith
      rcases le_total t (a - c) with h | h
      · rw [min_eq_right h, min_eq_right (h.trans (by linarith)), sub_self]
        exact mul_nonneg hσ.le (sub_nonneg.2 (min_le_min_right _ hb.le))
      · rw [min_eq_left h, min_eq_left (h1.trans h)]
        rcases le_total t (min a b) with h3 | h3
        · rw [min_eq_right (h3.trans (min_le_left _ _)), min_eq_right (h3.trans (min_le_right _ _))]
          have h4 : min a b ≤ a := min_le_left _ _
          nlinarith [mul_nonneg (sub_nonneg.2 hσ1) (sub_nonneg.2 h3)]
        · have h4 : min a b ≤ min b t := le_min (min_le_right _ _) h3
          have h5 : min a t ≤ a := min_le_left _ _
          nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right h4 e) hσ.le]
    have := key φ hφ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul] at this
    linarith

theorem end_iff {a b c e σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hb : e < b) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (a - c) + (σ * φ b + (1 - σ) * φ e) ≤ φ a + φ e) ↔ a - c ≤ e ∧ σ * (b - e) ≤ c := by
  constructor
  · intro H
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : e < min (a - c) b := lt_min hlt hb
      have := H _ (chooser_min (min (a - c) b))
      rw [min_eq_right (min_le_left _ _), min_eq_right (min_le_right _ _), min_eq_left h1.le] at this
      have h2 : min a (min (a - c) b) ≤ min (a - c) b := min_le_right _ _
      nlinarith [mul_pos hσ (sub_pos.2 h1)]
    · have := H id chooser_id; simp only [id] at this; linarith
  · rintro ⟨h1, h2⟩ φ hφ
    have key : FiniteLots.Weak (univ : Finset (Fin 3)) ![1, σ, 1 - σ] ![a, e, e] ![a - c, b, e] := by
      refine FiniteLots.weak_iff_caps.2 fun t => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
      suffices σ * (min b t - min e t) ≤ min a t - min (a - c) t by linarith
      have hc : 0 ≤ c := (mul_nonneg hσ.le (sub_pos.2 hb).le).trans h2
      rcases le_total t e with h | h
      · rw [min_eq_right h, min_eq_right (h.trans hb.le), sub_self, mul_zero]
        exact sub_nonneg.2 (min_le_min_right _ (by linarith))
      · rw [min_eq_left h, min_eq_left (h1.trans h)]
        rcases le_total t a with h3 | h3
        · rw [min_eq_right h3]
          have h4 : min b t ≤ t := min_le_right _ _
          nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right h4 e) hσ.le,
            mul_nonneg (sub_nonneg.2 hσ1) (sub_nonneg.2 h)]
        · rw [min_eq_left h3]
          have h4 : min b t ≤ b := min_le_left _ _
          nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right h4 e) hσ.le]
    have := key φ hφ
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul] at this
    linarith

theorem lot_iff {a b c e σ q : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hb : e < b) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ (a - (1 - q) * c) + ((1 - q) * σ * φ b + (1 - (1 - q) * σ) * φ e) ≤
      φ (a - c) + (σ * φ b + (1 - σ) * φ e)) ↔ e ≤ a - c ∧ c ≤ σ * (min (a - (1 - q) * c) b - e) := by
  have h := continue_iff (a := a - (1 - q) * c) (b := b) (c := q * c) (e := e) (σ := q * σ) (mul_pos hq hc) (mul_pos hq hσ)
    (by nlinarith) hb
  have e1 : a - (1 - q) * c - q * c = a - c := by ring
  rw [e1, mul_assoc, mul_le_mul_iff_right₀ hq] at h
  rw [← h]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  constructor <;> intro h1 <;> linarith

example : (∀ φ : ℝ → ℝ, Chooser φ → φ 80 + φ 0 ≤ φ (80 - 20) + (9 / 10 * φ 80 + (1 - 9 / 10) * φ 0)) ∧
    ¬ ∀ φ : ℝ → ℝ, Chooser φ → φ (80 - 20) + (9 / 10 * φ 80 + (1 - 9 / 10) * φ 0) ≤ φ 80 + φ 0 :=
  ⟨(continue_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ⟨by norm_num, by rw [min_self]; norm_num⟩,
    fun h => absurd ((end_iff (by norm_num) (by norm_num) (by norm_num)).1 h).1 (by norm_num)⟩

example : (∀ φ : ℝ → ℝ, Chooser φ → 1 * φ (80 - 1 * 50) + 1 * 1 * φ 80 + 1 * (1 - 1) * φ 0 + 1 * 1 * (7 / 10) * φ 0 +
      1 * (1 - 1) * (7 / 10) * φ 80 + 3 / 10 * φ 0 ≤
      1 * φ 80 + 1 * 0 * φ 80 + 1 * (1 - 0) * φ 0 + 1 * (7 / 10) * φ 80 + 3 / 10 * φ 80) ∧
    ¬ ∀ φ : ℝ → ℝ, Chooser φ → 1 * φ (80 - 1 * 50) + 1 * 1 * φ 80 + 1 * (1 - 1) * φ 0 + 1 * 1 * (7 / 10) * φ 0 +
      1 * (1 - 1) * (7 / 10) * φ 80 + 2 / 10 * φ 0 ≤
      1 * φ 80 + 1 * 0 * φ 80 + 1 * (1 - 0) * φ 0 + 1 * (7 / 10) * φ 80 + 2 / 10 * φ 80 :=
  ⟨(ban_vs_permission_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((ban_vs_permission_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h)
      (by norm_num)⟩

open Lex.Checks.TwoOffices (world)
open SmallTable (mk)

inductive L4 | ban | permit | deliver | lot
  deriving DecidableEq

namespace Certain

noncomputable def w (l : L4) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .ban => (![79, 70, 30, 70, 80] : Fin 5 → ℝ) b
  | .permit => (![80, 70, 80, 70, 0] : Fin 5 → ℝ) b
  | .deliver => (![80, 70, 80, 70, if s = 0 then 80 else 0] : Fin 5 → ℝ) b
  | .lot => (![80, 70, if s = 1 then 80 else 30, 70, if s = 1 then 0 else 80] : Fin 5 → ℝ) b

def fr (l : L4) (b : Fin 5) : Prop := (l = .permit ∨ l = .deliver) ∨ b ≠ 2

noncomputable abbrev cP : Contract world := mk w fr

theorem ban_superior {l : L4} (hl : l ≠ .ban) : cP.Superior L4.ban l := by
  refine BareProperty.table_superior (fun c => ?_) ?_
  · cases l
    · exact absurd rfl hl
    all_goals
      simp [w, Fin.sum_univ_three, Fin.sum_univ_five]
      simp only [min_def]
      split_ifs <;> linarith
  · cases l
    · exact absurd rfl hl
    all_goals norm_num [w, Fin.sum_univ_three, Fin.sum_univ_five]

theorem justified_iff (l : L4) : cP.Justified l ↔ l = .ban := by
  constructor
  · intro h
    by_contra hl
    exact h.2 L4.ban (Set.mem_univ _) (ban_superior hl)
  · rintro rfl
    refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
    by_cases hk : (k : L4) = .ban
    · exact superior_irrefl _ (hk ▸ hs)
    · exact CoreOD.superiorP_irrefl (C := cP) _ (CoreOD.superiorP_trans hs (ban_superior hk))

theorem kept (compt : cP.State → world.Being → Prop) (t : ℝ) :
    OrderOfDecision cP id {l | cP.Justified l} compt t = {L4.ban} := by
  have : ({l | cP.Justified l} : Set cP.Law) = {L4.ban} := by ext l; exact justified_iff l
  rw [this]; exact FiniteLots.od_singleton _

theorem case_ : Case (C := cP) L4.ban L4.permit (2 : Fin 5) (4 : Fin 5) {(0 : Fin 5)} (fun _ => 50) (fun _ => 80) fun _ _ => 1 where
  two := by decide
  xO := by decide
  iO := by decide
  her s := by show w .permit s 2 = w .ban s 2 + 50; norm_num [w]
  inside s := by show w .permit s 4 = w .ban s 4 - 80; norm_num [w]
  others s o ho := by
    rw [Finset.mem_singleton.1 ho]; show w .permit s 0 = w .ban s 0 + 1; norm_num [w]
  rest s b h1 h2 h3 := by
    change Fin 5 at b
    show w .permit s b = w .ban s b
    fin_cases b
    · exact absurd (Finset.mem_singleton_self _) h3
    · norm_num [w]
    · exact absurd rfl h1
    · norm_num [w]
    · exact absurd rfl h2

theorem low : Lowest (C := cP) L4.ban L4.permit (2 : Fin 5) (4 : Fin 5) {(0 : Fin 5)} (fun _ => 50) (fun _ => 80)
    fun _ _ => 1 := by
  intro s s' _
  have h1 : w .permit s 4 = 0 := by norm_num [w]
  have h2 : w .ban s 4 = 80 := by norm_num [w]
  refine ⟨fun _ => ⟨?_, ?_⟩, fun o ho _ => ?_⟩
  · show w .permit s 4 ≤ w .ban s' 2; norm_num [w]
  · show w .ban s 4 ≤ w .permit s' 2; norm_num [w]
  · rw [Finset.mem_singleton.1 ho]
    exact ⟨show w .permit s 4 ≤ w .ban s' 0 by norm_num [w], show w .ban s 4 ≤ w .permit s' 0 by norm_num [w]⟩

theorem count : taken cP (2 : Fin 5) (fun _ => 50) + feared cP {(0 : Fin 5)} (fun _ _ => 1) <
    saved cP (4 : Fin 5) fun _ => 80 := by
  show ∑ _s : Fin 3, (1 : ℝ) * (1 * max 50 0) + ∑ _s : Fin 3, (1 : ℝ) * ∑ _o ∈ ({0} : Finset (Fin 5)), (1 : ℝ) * 1 <
    ∑ _s : Fin 3, (1 : ℝ) * (1 * 80)
  norm_num

example : cP.Prefers L4.ban L4.permit ∧ ¬ cP.Justified L4.permit :=
  ⟨(ban_prefers_iff case_ (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ _ => by norm_num) low).2 count.le,
    permission_rejected case_ (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ _ => by norm_num) low
      (Set.mem_univ _) count⟩

end Certain

namespace Two

noncomputable abbrev cT (u v : Fin 3 → Fin 5 → ℝ) : Contract world := mk (fun l : Bool => if l then u else v) fun _ _ => True

example : (cT (fun s => ![70, 70, 78, 70, if s = 0 then 80 else 0]) fun _ => ![70, 70, 80, 70, 0]).Prefers true false := by
  refine (delivery_prefers_iff (x := (2 : Fin 5)) (i := (4 : Fin 5)) (up := fun s : Fin 3 => if s = 0 then 80 else 0)
    (d := fun _ => 2) ⟨by decide, fun s => ?_, fun s b hb => ?_, fun s b h1 h2 => ?_, fun s => ?_, fun s b _ => by norm_num,
      fun s s' b hb _ _ => ?_⟩).2 ?_
  · show (if (s : Fin 3) = 0 then (80 : ℝ) else 0) = 0 + if (s : Fin 3) = 0 then 80 else 0; rw [zero_add]
  · rw [Finset.mem_singleton.1 hb]; show (78 : ℝ) = 80 - 2; norm_num
  · change Fin 5 at b
    fin_cases b
    · rfl
    · rfl
    · exact absurd (Finset.mem_singleton_self _) h2
    · rfl
    · exact absurd rfl h1
  · change Fin 3 at s; split_ifs <;> norm_num
  · rw [Finset.mem_singleton.1 hb]
    refine ⟨show (0 : ℝ) ≤ 80 - 2 by norm_num, ?_⟩
    show (0 : ℝ) + (if (s : Fin 3) = 0 then 80 else 0) ≤ 80
    split_ifs <;> norm_num
  · show ∑ _s : Fin 3, (1 : ℝ) * (1 * 2) ≤ ∑ s : Fin 3, (1 : ℝ) * (1 * if s = 0 then 80 else 0)
    norm_num [Fin.sum_univ_three]

example : SuperiorP (cT (fun _ => ![70, 70, 80, 80, 0]) fun _ => ![70, 70, 30, 0, 80])
    (fun _ => ![70, 70, 80, 80, 0]) fun _ => ![70, 70, 30, 0, 80] := by
  refine lives_superiorP (S := ({2, 3, 4} : Finset (Fin 5))) (z := 0) (β := 80) (by norm_num) (fun s b hb => ?_)
    (fun s b hb => ?_) ?_ ⟨(0 : Fin 3), (2 : Fin 5), by decide, show (0 : ℝ) < 30 by norm_num, show (30 : ℝ) < 80 by norm_num⟩
  · change Fin 5 at b
    fin_cases b
    · rfl
    · rfl
    · exact absurd (by decide) hb
    · exact absurd (by decide) hb
    · exact absurd (by decide) hb
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨show (0 : ℝ) < 30 by norm_num, show (30 : ℝ) ≤ 80 by norm_num⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    show (if (30 : ℝ) = 80 ∧ (80 : ℝ) = 0 then (1 : ℝ) * 1 else 0) + ((if (0 : ℝ) = 80 ∧ (80 : ℝ) = 0 then (1 : ℝ) * 1 else 0) +
        if (80 : ℝ) = 80 ∧ (0 : ℝ) = 0 then (1 : ℝ) * 1 else 0) ≤
      (if (30 : ℝ) = 0 ∧ (80 : ℝ) = 80 then (1 : ℝ) * 1 else 0) + ((if (0 : ℝ) = 0 ∧ (80 : ℝ) = 80 then (1 : ℝ) * 1 else 0) +
        if (80 : ℝ) = 0 ∧ (0 : ℝ) = 80 then (1 : ℝ) * 1 else 0)
    norm_num

end Two

theorem pl_not_derivable : ∃ C : Contract world, ∃ ban permit deliver lot : C.Law,
    ({ban, permit, deliver, lot} : Set C.Law) ⊆ C.feasible ∧ (∀ l, C.Justified l ↔ l = ban) ∧
      (∀ compt t, OrderOfDecision C id {l | C.Justified l} compt t = {ban}) ∧ ¬ C.free ban (2 : Fin 5) () ∧
      (∀ s, C.welfare ban s (2 : Fin 5) + 50 = C.welfare permit s (2 : Fin 5) ∧
        C.welfare ban s (2 : Fin 5) + 50 = C.welfare deliver s (2 : Fin 5)) ∧
      ∀ s, C.welfare ban s (0 : Fin 5) < C.welfare permit s (0 : Fin 5) := by
  refine ⟨Certain.cP, L4.ban, L4.permit, L4.deliver, L4.lot, Set.subset_univ _, Certain.justified_iff, Certain.kept, ?_,
    fun s => ⟨?_, ?_⟩, fun s => ?_⟩
  · rintro ((h | h) | h)
    · exact L4.noConfusion h
    · exact L4.noConfusion h
    · exact h rfl
  · show Certain.w .ban s 2 + 50 = Certain.w .permit s 2; norm_num [Certain.w]
  · show Certain.w .ban s 2 + 50 = Certain.w .deliver s 2; norm_num [Certain.w]
  · show Certain.w .ban s 0 < Certain.w .permit s 0; norm_num [Certain.w]

namespace Fear

noncomputable def w (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (![81, 81, 80, if s = 0 then 11 else 81, 0] : Fin 5 → ℝ) b
  else (![70, 70, 30, if s = 0 then 0 else 70, 80] : Fin 5 → ℝ) b

def fr (l : Bool) (b : Fin 5) : Prop := l = true ∨ b ≠ 2

noncomputable abbrev cF : Contract world := mk w fr

theorem case_ : Case (C := cF) false true (2 : Fin 5) (4 : Fin 5) {(0 : Fin 5), (1 : Fin 5), (3 : Fin 5)} (fun _ => 50)
    (fun _ => 80) fun _ _ => 11 where
  two := by decide
  xO := by decide
  iO := by decide
  her s := by show w true s 2 = w false s 2 + 50; norm_num [w]
  inside s := by show w true s 4 = w false s 4 - 80; norm_num [w]
  others s o ho := by
    change Fin 3 at s
    simp only [Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with rfl | rfl | rfl
    · show w true s 0 = w false s 0 + 11; norm_num [w]
    · show w true s 1 = w false s 1 + 11; norm_num [w]
    · show w true s 3 = w false s 3 + 11; fin_cases s <;> norm_num [w]
  rest s b h1 h2 h3 := by
    change Fin 5 at b
    fin_cases b
    · exact absurd (by decide) h3
    · exact absurd (by decide) h3
    · exact absurd rfl h1
    · exact absurd (by decide) h3
    · exact absurd rfl h2

theorem count : saved cF (4 : Fin 5) (fun _ => 80) < taken cF (2 : Fin 5) (fun _ => 50) +
    feared cF {(0 : Fin 5), (1 : Fin 5), (3 : Fin 5)} (fun _ _ => 11) := by
  have e1 : saved cF (4 : Fin 5) (fun _ => 80) = ∑ _s : Fin 3, (1 : ℝ) * (1 * 80) := rfl
  have e2 : taken cF (2 : Fin 5) (fun _ => 50) = ∑ _s : Fin 3, (1 : ℝ) * (1 * max 50 0) := rfl
  have e3 : feared cF {(0 : Fin 5), (1 : Fin 5), (3 : Fin 5)} (fun _ _ => 11) =
      ∑ _s : Fin 3, (1 : ℝ) * ∑ _o ∈ ({0, 1, 3} : Finset (Fin 5)), (1 : ℝ) * 11 := rfl
  rw [e1, e2, e3]
  norm_num [Fin.sum_univ_three, Finset.sum_const]

theorem not_kept (compt : cF.State → world.Being → Prop) (hc : ∀ s, compt s (2 : Fin 5)) (t : ℝ) :
    (false : cF.Law) ∉ OrderOfDecision cF id {l | cF.Justified l} compt t := by
  refine ban_not_kept (ℓ := ()) case_ hc ?_ ?_ ?_ (freedomTest_of_free _ fun _ _ => Or.inl rfl) (SmallTable.rights _) ?_ ?_
    count.le
  · rintro (h | h)
    · exact Bool.noConfusion h
    · exact h rfl
  · refine ⟨Or.inl rfl, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
      fun _ => Iff.rfl⟩
    exact iff_of_true (Or.inl rfl) (Or.inr fun e => hn ⟨e, rfl⟩)
  · exact permission_justified case_ (fun _ => by norm_num) (Set.mem_univ _)
      (fun l _ => by cases l <;> simp) count
  · have h0 : ∀ l : Bool, negS cF l = fun _ _ => 0 := fun l => SmallTable.negS_zero fun s b => by
      cases l <;> fin_cases s <;> fin_cases b <;> norm_num [w]
    intro l _ hs
    rw [show negS cF l = fun _ _ => 0 from h0 l, show negS cF true = fun _ _ => 0 from h0 true] at hs
    exact absurd hs (CoreOD.superiorP_irrefl _)
  · refine floor_of_low fun s b hlt => ⟨(0 : Fin 3), (3 : Fin 5), ?_⟩
    have : ∀ (s : Fin 3) (b : Fin 5), w false 0 3 ≤ w true s b := fun s b => by
      fin_cases s <;> fin_cases b <;> norm_num [w]
    exact this s b

end Fear

#print axioms ban_passes_iff
#print axioms ban_not_kept
#print axioms floor_of_low
#print axioms ban_prefers_iff
#print axioms permission_rejected
#print axioms permission_justified
#print axioms ban_kept_iff
#print axioms delivery_prefers_iff
#print axioms lives_prefers_iff
#print axioms lives_superiorP
#print axioms Case.part
#print axioms multiple_iff
#print axioms ban_vs_permission_iff
#print axioms ban_total_iff
#print axioms third_payer_beats_duty_iff
#print axioms third_payer_beats_liberty_iff
#print axioms continue_iff
#print axioms end_iff
#print axioms lot_iff
#print axioms pl_not_derivable
#print axioms Fear.not_kept

end Lex.BarePregnancy
