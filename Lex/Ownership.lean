import Lex.WithheldPower
import Lex.CopiesPair

open Filter

namespace Lex.Ownership

open Contract MinCascade

variable {W : World} {C : Contract W}

structure WorstInBadHands (C : Contract W) (owned : C.Law → Prop) (freed : C.Law → C.Law) (c : ℝ) : Prop where
  feasible : ∀ l ∈ C.feasible, owned l → freed l ∈ C.feasible
  relieves_none : ∀ l ∈ C.feasible, owned l → ∀ s b, min (C.welfare l s b) c ≤ min (C.welfare (freed l) s b) c
  worst : ∀ l ∈ C.feasible, owned l →
    ∃ s y z, C.bad s y ∧ C.welfare l s z < c ∧ C.welfare l s z < C.welfare (freed l) s z

def DeepIsSuffering (C : Contract W) (c : ℝ) : Prop :=
  ∃ k, ∀ l ∈ C.feasible, ∀ s b, min (C.welfare l s b) c = min (k - C.suffering l s b) c

theorem chooser_shift (k c : ℝ) : Chooser fun x => min (k + x) c := by
  refine ⟨fun _ _ h => min_le_min_right c (by linarith), ?_⟩
  have h : ConcaveOn ℝ Set.univ fun x : ℝ => k + x := (concaveOn_const k convex_univ).add (concaveOn_id convex_univ)
  exact h.inf (concaveOn_const c convex_univ)

theorem guarantee_of_cautious {w w' : C.State → W.Being → ℝ} {t : ℝ}
    (h : ∀ᶠ T in atTop, valueP C T (fun x => min x t) w ≤ valueP C T (fun x => min x t) w') (hf : ∀ s b, t ≤ w s b)
    (s₀ : C.State) (b₀ : W.Being) : t ≤ w' s₀ b₀ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, hg⟩ := (h.and (eventually_ge_atTop (W.gen b₀))).exists
  refine absurd hT (not_le.2 ?_)
  unfold valueP
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.prob_pos s) (C.chance_pos b)).le
    show min (w' s b) t ≤ min (w s b) t
    rw [min_eq_right (hf s b)]; exact min_le_right _ _
  · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, W.mem_upto.2 hg, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.prob_pos s₀) (C.chance_pos b)).le
      show min (w' s₀ b) t ≤ min (w s₀ b) t
      rw [min_eq_right (hf s₀ b)]; exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ (mul_pos (C.prob_pos s₀) (C.chance_pos b₀))
      show min (w' s₀ b₀) t < min (w s₀ b₀) t
      rw [min_eq_right (hf s₀ b₀), min_eq_left hlt.le]; exact hlt

theorem floor_of_superior {l l' : C.Law} {t : ℝ} (h : C.Superior l' l) (hf : Floor C t l) : Floor C t l' := by
  have h' : ∀ᶠ T in atTop, C.value T (fun x => min x t) l ≤ C.value T (fun x => min x t) l' :=
    h.1.apply (fun x => min x t) (chooser_min t)
  intro s b
  exact guarantee_of_cautious (w := C.welfare l) (w' := C.welfare l') h' hf s b

theorem prefers_shift {l l' : C.Law} {c k : ℝ}
    (hk : ∀ l ∈ C.feasible, ∀ s b, min (C.welfare l s b) c = min (k - C.suffering l s b) c)
    (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible) (T : ℕ)
    (h : ∀ φ, Chooser φ → valueP C T φ (negS C l) ≤ valueP C T φ (negS C l')) {t : ℝ} (htc : t ≤ c) :
    C.value T (fun x => min x t) l ≤ C.value T (fun x => min x t) l' := by
  have key : ∀ m ∈ C.feasible, valueP C T (fun x => min (k + x) t) (negS C m) = C.value T (fun x => min x t) m := by
    intro m hm
    unfold valueP value
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    show min (k + -C.suffering m s b) t = min (C.welfare m s b) t
    rw [← min_eq_right htc, ← min_assoc, ← min_assoc, hk m hm s b, sub_eq_add_neg]
  have := h _ (chooser_shift k t)
  rwa [key l hl, key l' hl'] at this

theorem floor_of_suffering {l l' : C.Law} {c t : ℝ} (hD : DeepIsSuffering C c) (htc : t ≤ c)
    (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible) (h : SuperiorP C (negS C l') (negS C l)) (hf : Floor C t l) :
    Floor C t l' := by
  obtain ⟨k, hk⟩ := hD
  exact fun s b => guarantee_of_cautious (C := C) (w := C.welfare l) (w' := C.welfare l')
    (h.1.mono fun T hT => prefers_shift hk hl hl' T hT htc) hf s b

theorem exists_good {owned : C.Law → Prop} {freed : C.Law → C.Law} {c t : ℝ} (hfin : C.feasible.Finite)
    (hB : WorstInBadHands C owned freed c) (hD : DeepIsSuffering C c) (P : Prop) (hP : P → t ≤ c)
    (hne : ∃ l, C.Justified l ∧ (P → Floor C t l)) :
    ∃ N, C.Justified N ∧ ¬ owned N ∧ (P → Floor C t N) ∧ SufferingTest C id {l | C.Justified l} N := by
  obtain ⟨k, hk⟩ := id hD

  have h1 : ∀ᶠ T in atTop, ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, C.Superior l' l →
      C.value T (fun x => min x c) l ≤ C.value T (fun x => min x c) l' :=
    (eventually_all_finite hfin).2 fun l _ => (eventually_all_finite hfin).2 fun l' _ => by
      by_cases h : C.Superior l' l
      · exact (h.1.apply _ (chooser_min c)).mono fun _ hT _ => hT
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ T in atTop, ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, SuperiorP C (negS C l') (negS C l) →
      C.value T (fun x => min x c) l ≤ C.value T (fun x => min x c) l' :=
    (eventually_all_finite hfin).2 fun l hl => (eventually_all_finite hfin).2 fun l' hl' => by
      by_cases h : SuperiorP C (negS C l') (negS C l)
      · exact h.1.mono fun T hT _ => prefers_shift hk hl hl' T hT le_rfl
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have h3 : ∀ᶠ T in atTop, ∀ l ∈ C.feasible, owned l →
      C.value T (fun x => min x c) l < C.value T (fun x => min x c) (freed l) :=
    (eventually_all_finite hfin).2 fun l hl => by
      by_cases ho : owned l
      · obtain ⟨s₀, -, z, -, hz1, hz2⟩ := hB.worst l hl ho
        refine (eventually_ge_atTop (W.gen z)).mono fun T hg _ => ?_
        have hle : ∀ s b, C.prob s * C.chance b * min (C.welfare l s b) c ≤
            C.prob s * C.chance b * min (C.welfare (freed l) s b) c := fun s b =>
          mul_le_mul_of_nonneg_left (hB.relieves_none l hl ho s b) (mul_pos (C.prob_pos s) (C.chance_pos b)).le
        refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => hle s b) ⟨s₀, C.mem_states s₀, ?_⟩
        refine Finset.sum_lt_sum (fun b _ => hle s₀ b) ⟨z, W.mem_upto.2 hg, ?_⟩
        refine mul_lt_mul_of_pos_left ?_ (mul_pos (C.prob_pos s₀) (C.chance_pos z))
        show min (C.welfare l s₀ z) c < min (C.welfare (freed l) s₀ z) c
        rw [min_eq_left hz1.le]; exact lt_min hz2 hz1
      · exact Eventually.of_forall fun _ h' => absurd h' ho
  obtain ⟨T, hT1, hT2, hT3⟩ := (h1.and (h2.and h3)).exists

  let J' : Set C.Law := {l | C.Justified l ∧ (P → Floor C t l)}
  have hJ' : J'.Finite := hfin.subset fun l hl => hl.1.1
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image J' (C.value T fun x => min x c) hJ' hne
  let M : Set C.Law := {l | l ∈ J' ∧ C.value T (fun x => min x c) m ≤ C.value T (fun x => min x c) l}
  obtain ⟨N, hN, hS⟩ := CoreOD.exists_sufferingTest (C := C) id (S := M) (hJ'.subset fun l hl => hl.1) ⟨m, hm, le_rfl⟩
  refine ⟨N, hN.1.1, fun ho => ?_, hN.1.2, fun l' hl' hs => ?_⟩
  ·
    have hNf := hN.1.1.1
    have hfr := hB.feasible N hNf ho
    obtain ⟨m', hm', hor⟩ := exists_justified_above hfin hfr
    have hv : C.value T (fun x => min x c) (freed N) ≤ C.value T (fun x => min x c) m' := by
      rcases hor with rfl | h
      · exact le_rfl
      · exact hT1 _ hfr _ hm'.1 h
    have hfl : P → Floor C t m' := by
      intro p
      have hfree : Floor C t (freed N) := fun s b => by
        have h := hB.relieves_none N hNf ho s b
        exact ((le_min (hN.1.2 p s b) (hP p)).trans h).trans (min_le_left _ _)
      rcases hor with rfl | h
      · exact hfree
      · exact floor_of_superior h hfree
    have := hmax m' ⟨hm', hfl⟩
    linarith [hT3 N hNf ho, hN.2]
  · refine hS l' ⟨⟨hl', fun p => ?_⟩, ?_⟩ hs
    · exact floor_of_suffering hD (hP p) hN.1.1.1 hl'.1 hs (hN.1.2 p)
    · exact hN.2.trans (hT2 N hN.1.1.1 l' hl'.1 hs)

theorem good_of_owned {owned : C.Law → Prop} {freed : C.Law → C.Law} {c : ℝ} (hfin : C.feasible.Finite)
    (hB : WorstInBadHands C owned freed c) (hD : DeepIsSuffering C c) (t : ℝ) {L : C.Law} (hL : C.Justified L)
    (ho : owned L) : ∃ N, C.Justified N ∧ ¬ owned N ∧ (Floor C t L → Floor C t N) ∧
      SufferingTest C id {l | C.Justified l} N := by
  refine exists_good hfin hB hD (Floor C t L) (fun h => ?_) ⟨L, hL, id⟩
  obtain ⟨s, -, z, -, hz, -⟩ := hB.worst L hL.1 ho
  exact (h s z).trans hz.le

section Order

variable {owned : C.Law → Prop} {freed : C.Law → C.Law} {c t : ℝ} {f r : C.Law → Prop}

theorem beside_only (hfin : C.feasible.Finite) (hB : WorstInBadHands C owned freed c) (hD : DeepIsSuffering C c)
    (hN : ∀ N, C.Justified N → ¬ owned N → f N ∧ r N) {L : C.Law} (ho : owned L)
    (hL : L ∈ undom [SufferingTest C id {l | C.Justified l}, f, r, Floor C t] {l | C.Justified l}) :
    (f L ∧ r L) ∧ ∃ N, ¬ owned N ∧ C.Justified N ∧
      ∀ Q ∈ [SufferingTest C id {l | C.Justified l}, f, r, Floor C t], Q L → Q N := by
  obtain ⟨N, hNJ, hNo, hNf, hNs⟩ := good_of_owned hfin hB hD t hL.1 ho
  obtain ⟨hf, hr⟩ := hN N hNJ hNo
  have hall : ∀ Q ∈ [SufferingTest C id {l | C.Justified l}, f, r, Floor C t], Q L → Q N := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun _ => hNs, fun _ => hf, fun _ => hr, hNf⟩
  refine ⟨?_, N, hNo, hNJ, hall⟩
  by_contra hfr
  refine hL.2 N hNJ ⟨hall, ?_⟩
  by_cases h : f L
  · exact ⟨r, by simp, hr, fun h' => hfr ⟨h, h'⟩⟩
  · exact ⟨f, by simp, hf, h⟩

theorem not_kept (hfin : C.feasible.Finite) (hB : WorstInBadHands C owned freed c) (hD : DeepIsSuffering C c)
    (hN : ∀ N, C.Justified N → ¬ owned N → f N ∧ r N) (hO : ∀ L, C.Justified L → owned L → ¬ (f L ∧ r L)) {L : C.Law}
    (hL : L ∈ undom [SufferingTest C id {l | C.Justified l}, f, r, Floor C t] {l | C.Justified l}) : ¬ owned L :=
  fun ho => hO L hL.1 ho (beside_only hfin hB hD hN ho hL).1

theorem not_kept_of_floor (hfin : C.feasible.Finite) (hB : WorstInBadHands C owned freed c) (hD : DeepIsSuffering C c)
    (hN : ∀ N, C.Justified N → ¬ owned N → f N ∧ r N) (htc : t ≤ c) (hmeet : ∃ l, C.Justified l ∧ Floor C t l)
    {L : C.Law} (hLt : ¬ Floor C t L) :
    L ∉ undom [SufferingTest C id {l | C.Justified l}, f, r, Floor C t] {l | C.Justified l} := by
  intro hL
  obtain ⟨l, hl, hlt⟩ := hmeet
  obtain ⟨N, hNJ, hNo, hNf, hNs⟩ := exists_good hfin hB hD (t := t) True (fun _ => htc) ⟨l, hl, fun _ => hlt⟩
  obtain ⟨hf, hr⟩ := hN N hNJ hNo
  refine hL.2 N hNJ ⟨?_, Floor C t, by simp, hNf trivial, hLt⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨fun _ => hNs, fun _ => hf, fun _ => hr, fun _ => hNf trivial⟩

theorem order_not_kept {compt : C.State → W.Being → Prop} (hfin : C.feasible.Finite)
    (hB : WorstInBadHands C owned freed c) (hD : DeepIsSuffering C c)
    (hN : ∀ N, C.Justified N → ¬ owned N → FreedomTest C compt N ∧ RightsTest C N)
    (hO : ∀ L, C.Justified L → owned L → ¬ (FreedomTest C compt L ∧ RightsTest C L)) {L : C.Law}
    (hL : L ∈ OrderOfDecision C id {l | C.Justified l} compt t) : ¬ owned L :=
  not_kept hfin hB hD hN hO hL

end Order

theorem fails_freedom {compt : C.State → W.Being → Prop} {L l' : C.Law} {z : W.Being} {x : W.Liberty}
    (hx : ¬ C.free L z x) (hl' : l' ∈ C.feasible) (he : ExactLift C L z x l')
    (h : ∀ᶠ T in atTop, C.value T id L ≤ C.value T id l') : ¬ FreedomTest C compt L := by
  intro hF
  obtain ⟨T, hT, hT'⟩ := ((hF z x hx l' hl' he).and h).exists
  have : C.value T id l' ≤ valueP C T id (judged C compt L l' z) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.prob_pos s) (C.chance_pos b)).le
    show C.welfare l' s b ≤ judged C compt L l' z s b
    unfold judged
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  linarith

open Classical in

theorem fails_freedom_of_pair {compt : C.State → W.Being → Prop} {L l' : C.Law} {z a y : W.Being} {x : W.Liberty}
    (hx : ¬ C.free L z x) (hl' : l' ∈ C.feasible) (he : ExactLift C L z x l') (hay : a ≠ y)
    (hpair : ∀ s, C.chance a * C.welfare L s a + C.chance y * C.welfare L s y ≤
      C.chance a * C.welfare l' s a + C.chance y * C.welfare l' s y)
    (hrest : ∀ s b, b ≠ a → b ≠ y → C.welfare L s b ≤ C.welfare l' s b) : ¬ FreedomTest C compt L := by
  refine fails_freedom hx hl' he ?_
  filter_upwards [eventually_ge_atTop (W.gen a), eventually_ge_atTop (W.gen y)] with T ha hy
  unfold value
  refine Finset.sum_le_sum fun s _ => ?_
  refine CopiesPair.sum_pair_le_w (W.mem_upto.2 ha) (W.mem_upto.2 hy) hay (fun b => C.prob s * C.chance b)
    (C.welfare L s) (C.welfare l' s) (fun b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le) ?_
    (fun b _ => hrest s b)
  have := mul_le_mul_of_nonneg_left (hpair s) (C.prob_pos s).le
  nlinarith

theorem weighed_no_gain {wa wy wz p v h : ℝ} (ha : 0 ≤ wa) (hy : 0 ≤ wy) (haz : wa ≤ wz) (hyz : wy ≤ wz) (hp : 0 ≤ p)
    (hph : p ≤ h) (hvh : v ≤ h) : wa * p + wy * (v - p) - wz * h ≤ 0 := by
  rcases le_total p v with h1 | h1
  · nlinarith [mul_nonneg (sub_nonneg.2 haz) hp, mul_nonneg (sub_nonneg.2 hyz) (sub_nonneg.2 h1),
      mul_nonneg (ha.trans haz) (sub_nonneg.2 hvh)]
  · nlinarith [mul_nonneg (sub_nonneg.2 haz) hp, mul_nonneg hy (sub_nonneg.2 h1),
      mul_nonneg (ha.trans haz) (sub_nonneg.2 hph)]

open Classical in

theorem sale_fails_freedom {compt : C.State → W.Being → Prop} {L l' : C.Law} {z a y : W.Being} {x : W.Liberty}
    (hx : ¬ C.free L z x) (hl' : l' ∈ C.feasible) (he : ExactLift C L z x l') (hay : a ≠ y) (haz : a ≠ z) (hyz : y ≠ z)
    {p v h : C.State → ℝ} (hp : ∀ s, 0 ≤ p s)
    (wa : ∀ s, C.welfare L s a = C.welfare l' s a + p s) (wy : ∀ s, C.welfare L s y = C.welfare l' s y + (v s - p s))
    (wz : ∀ s, C.welfare L s z = C.welfare l' s z - h s)
    (hrest : ∀ s b, b ≠ a → b ≠ y → b ≠ z → C.welfare L s b ≤ C.welfare l' s b)
    (hca : C.chance a ≤ C.chance z) (hcy : C.chance y ≤ C.chance z)
    (hph : ∑ s ∈ C.states, C.prob s * p s ≤ ∑ s ∈ C.states, C.prob s * h s)
    (hvh : ∑ s ∈ C.states, C.prob s * v s ≤ ∑ s ∈ C.states, C.prob s * h s) : ¬ FreedomTest C compt L := by
  refine fails_freedom hx hl' he ?_
  filter_upwards [eventually_ge_atTop (W.gen a), eventually_ge_atTop (W.gen y), eventually_ge_atTop (W.gen z)]
    with T ha hy hz
  have hstate : ∀ s, ∑ b ∈ W.upto T, C.chance b * (C.welfare L s b - C.welfare l' s b) ≤
      C.chance a * p s + C.chance y * (v s - p s) - C.chance z * h s := by
    intro s
    have hsub : ({a, y, z} : Finset W.Being) ⊆ W.upto T := by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> exact W.mem_upto.2 (by assumption)
    rw [← Finset.sum_sdiff hsub]
    have h0 : ∑ b ∈ W.upto T \ {a, y, z}, C.chance b * (C.welfare L s b - C.welfare l' s b) ≤ 0 := by
      refine Finset.sum_nonpos fun b hb => ?_
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le
        (sub_nonpos.2 (hrest s b hb.2.1 hb.2.2.1 hb.2.2.2))
    have h1 : ∑ b ∈ ({a, y, z} : Finset W.Being), C.chance b * (C.welfare L s b - C.welfare l' s b) =
        C.chance a * p s + C.chance y * (v s - p s) - C.chance z * h s := by
      rw [Finset.sum_insert (by simp [hay, haz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton,
        wa, wy, wz]
      ring
    linarith
  have hsum : C.value T id L - C.value T id l' ≤
      C.chance a * (∑ s ∈ C.states, C.prob s * p s) +
        C.chance y * (∑ s ∈ C.states, C.prob s * v s - ∑ s ∈ C.states, C.prob s * p s) -
        C.chance z * ∑ s ∈ C.states, C.prob s * h s := by
    have e1 : C.value T id L - C.value T id l' =
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * (C.welfare L s b - C.welfare l' s b) := by
      unfold value
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [id]; ring
    rw [e1]
    refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hstate s) (C.prob_pos s).le).trans (le_of_eq ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have := weighed_no_gain (C.chance_pos a).le (C.chance_pos y).le hca hcy
    (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (hp s)) hph hvh
  linarith

theorem fails_rights {R : W.Being → W.Being → Prop} {L : C.Law} {z b : W.Being} {ρ : W.Right} (hR : R b z)
    (hb : W.capable b ρ) (hz : W.capable z ρ) (h : C.holds L b ρ) (h' : ¬ C.holds L z ρ) : ¬ EqualRightsAmong C R L :=
  fun hE => h' ((hE ρ b z hb hz hR).1 h)

theorem rights_silent {R : W.Being → W.Being → Prop} {L : C.Law}
    (h : ∀ ρ, (∀ b, W.capable b ρ → C.holds L b ρ) ∨ ∀ b, ¬ C.holds L b ρ) : EqualRightsAmong C R L :=
  fun ρ b b' hb hb' _ => (h ρ).elim (fun H => iff_of_true (H b hb) (H b' hb')) fun H => iff_of_false (H b) (H b')

theorem below_of_self_interest {l : C.Law} {s : C.State} {y z : W.Being} {c : ℝ} {keeps : C.Action → Prop}
    (hy : W.actor y) (hs : C.selfish s y) (hk : c ≤ C.welfare l s z → keeps (C.act l s y))
    (h : ∀ a, keeps a → ∃ a', C.payoffIf l s y a < C.payoffIf l s y a') : C.welfare l s z < c := by
  by_contra hc
  obtain ⟨a', ha'⟩ := h _ (hk (not_lt.1 hc))
  exact absurd (C.self_interest l s y hy hs a') (not_le.2 ha')

section Models

open Lex.Checks.TwoOffices (world)
open SmallTable (mk rights)

theorem table_deep {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop} {c : ℝ} (hc : c ≤ 0) :
    DeepIsSuffering (mk w free) c := by
  refine ⟨0, fun l _ s b => ?_⟩
  show min (w l s b) c = min (0 - max (-(w l s b)) 0) c
  rcases le_total 0 (w l s b) with h | h
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
  · rw [max_eq_left (by linarith)]; simp

def fr (l : Bool) (b : Fin 5) : Prop := l = true ∨ b ≠ 2

theorem fr_lift {w : Bool → Fin 3 → Fin 5 → ℝ} : ExactLift (mk w fr) false (2 : Fin 5) () true := by
  refine ⟨Or.inl rfl, fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl⟩
  exact iff_of_true (Or.inl rfl) (Or.inr fun e => hn ⟨e, rfl⟩)

theorem fr_free (w : Bool → Fin 3 → Fin 5 → ℝ) (compt : (mk w fr).State → world.Being → Prop) :
    FreedomTest (mk w fr) compt true := freedomTest_of_free _ fun _ _ => Or.inl rfl

namespace Example

noncomputable def w (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 1 then -1 else 9)
  else if b = 0 then 5 else if b = 1 then 3 else if b = 2 then (if s = 0 then -5 else 8) else 9

noncomputable abbrev cO : Contract world := mk w fr

theorem premise : WorstInBadHands cO (fun l => l = false) (fun _ => true) (-1) where
  feasible _ _ _ := Set.mem_univ _
  relieves_none l _ hl s b := by
    subst hl
    show min (w false s b) (-1) ≤ min (w true s b) (-1)
    refine (min_le_right _ _).trans (le_min ?_ le_rfl)
    fin_cases b <;> norm_num [w]
  worst l _ hl := by
    subst hl
    refine ⟨(0 : Fin 3), (0 : Fin 5), (2 : Fin 5), ?_, ?_, ?_⟩
    · show GroupLift.Example.badE 0 0
      decide
    · show w false 0 2 < -1
      norm_num [w]
    · show w false 0 2 < w true 0 2
      norm_num [w]

theorem fin : cO.feasible.Finite := (Set.finite_univ : (Set.univ : Set Bool).Finite)

theorem util (T : ℕ) : cO.value T id false ≤ cO.value T id true := by
  rw [SmallTable.value_eq, SmallTable.value_eq]
  simp [w, Fin.sum_univ_five, Fin.sum_univ_three]; norm_num

theorem both_justified : cO.Justified true ∧ cO.Justified false := by
  have h1 : ¬ cO.Superior false true := by
    rintro ⟨h, -⟩
    obtain ⟨T, hT⟩ := h.exists
    have := hT _ chooser_id
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp [w, Fin.sum_univ_five, Fin.sum_univ_three] at this; norm_num at this
  have h2 : ¬ cO.Superior true false := by
    rintro ⟨h, -⟩
    obtain ⟨T, hT⟩ := h.exists
    have := hT _ (chooser_min 3)
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp [w, Fin.sum_univ_five, Fin.sum_univ_three] at this; norm_num at this
  constructor
  · refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact h1
    · exact superior_irrefl _
  · refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact superior_irrefl _
    · exact h2

theorem sale_fails (compt : cO.State → world.Being → Prop) : ¬ FreedomTest cO compt false := by
  have hx : ¬ cO.free false (2 : Fin 5) () := by
    rintro (h | h)
    · exact Bool.noConfusion h
    · exact h rfl
  have he : ExactLift cO false (2 : Fin 5) () true := fr_lift (w := w)
  exact fails_freedom hx (Set.mem_univ _) he (Eventually.of_forall util)

theorem kept (compt : cO.State → world.Being → Prop) (t : ℝ) {L : Bool}
    (hL : L ∈ OrderOfDecision cO id {l | cO.Justified l} compt t) : L = true := by
  have h := order_not_kept (owned := fun l => l = false) fin premise (table_deep (by norm_num))
    (fun N _ hN => ⟨by obtain rfl : N = true := by simpa using hN
                       exact fr_free w compt, rights N⟩)
    (fun L _ hL h => by
      subst hL
      exact sale_fails compt h.1) hL
  simpa using h

end Example

namespace Needed

noncomputable def w (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 1 then 0 else 9) else if b = 0 then 7 else if b = 1 then 2 else if b = 2 then 35 / 4 else 9

noncomputable abbrev cN : Contract world := mk w fr

theorem sale_kept (compt : cN.State → world.Being → Prop) :
    false ∈ OrderOfDecision cN id {l | cN.Justified l} compt 2 := by
  have hj : cN.Justified false := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact superior_irrefl _
    · rintro ⟨h, -⟩
      obtain ⟨T, hT⟩ := h.exists
      have := hT _ (chooser_min 2)
      rw [SmallTable.value_eq, SmallTable.value_eq] at this
      simp [w, Fin.sum_univ_five] at this; norm_num at this
  refine ⟨hj, fun b _ hd => ?_⟩
  cases b
  · obtain ⟨-, Q, -, h1, h2⟩ := hd
    exact h2 h1
  · have h := hd.1 (Floor cN 2) (by simp [odTests]) (fun s b => by
      show (2 : ℝ) ≤ w false s b
      fin_cases b <;> norm_num [w])
    have h' : (2 : ℝ) ≤ w true 0 1 := h (0 : Fin 3) (1 : Fin 5)
    norm_num [w] at h'

end Needed

end Models

end Lex.Ownership
