import Lex.Population

open Finset Filter

namespace Lex.BareCounting

open Contract

variable {W : World} {C : Contract W}

noncomputable def worth (C : Contract W) (S : Finset W.Being) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ b ∈ S, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b)

theorem value_eq_worth (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : C.value T φ l = worth C (W.upto T) φ l := by
  unfold Contract.value worth
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

def Every (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ S₀ : Finset W.Being, (∀ S, S₀ ⊆ S → ∀ φ, Chooser φ → worth C S φ l' ≤ worth C S φ l) ∧
    ∃ φ, Chooser φ ∧ ∀ S, S₀ ⊆ S → worth C S φ l' < worth C S φ l

theorem eventually_upto (S₀ : Finset W.Being) : ∀ᶠ T in atTop, S₀ ⊆ W.upto T :=
  (eventually_ge_atTop (S₀.sup W.gen)).mono fun _ hT _ hb => W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)

theorem superior_of_every {l l' : C.Law} (h : Every C l l') : C.Superior l l' := by
  obtain ⟨S₀, h1, φ, hφ, h2⟩ := h
  refine ⟨(eventually_upto S₀).mono fun T hT ψ hψ => ?_, φ, hφ, (eventually_upto S₀).mono fun T hT => ?_⟩
  · rw [value_eq_worth, value_eq_worth]; exact h1 _ hT ψ hψ
  · rw [value_eq_worth, value_eq_worth]; exact h2 _ hT

theorem every_along {l l' : C.Law} (h : Every C l l') {E : ℕ → Finset W.Being} (hE : ∀ S₀, ∀ᶠ n in atTop, S₀ ⊆ E n) :
    (∀ᶠ n in atTop, ∀ φ, Chooser φ → worth C (E n) φ l' ≤ worth C (E n) φ l) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ n in atTop, worth C (E n) φ l' < worth C (E n) φ l := by
  obtain ⟨S₀, h1, φ, hφ, h2⟩ := h
  exact ⟨(hE S₀).mono fun n hn => h1 _ hn, φ, hφ, (hE S₀).mono fun n hn => h2 _ hn⟩

theorem every_irrefl (l : C.Law) : ¬ Every C l l := fun ⟨S₀, _, _, _, h⟩ => lt_irrefl _ (h S₀ subset_rfl)

theorem every_trans {l₁ l₂ l₃ : C.Law} (h : Every C l₁ l₂) (h' : Every C l₂ l₃) : Every C l₁ l₃ := by
  classical
  obtain ⟨S, h1, φ, hφ, h2⟩ := h
  obtain ⟨S', h1', -⟩ := h'
  refine ⟨S ∪ S', fun R hR ψ hψ => (h1' R (Finset.union_subset_right hR) ψ hψ).trans (h1 R (Finset.union_subset_left hR) ψ hψ),
    φ, hφ, fun R hR => ?_⟩
  exact (h1' R (Finset.union_subset_right hR) φ hφ).trans_lt (h2 R (Finset.union_subset_left hR))

theorem exists_left {F : Set C.Law} (hfin : F.Finite) (hne : F.Nonempty) : ∃ l ∈ F, ∀ l' ∈ F, ¬ Every C l' l := by
  classical
  have : ∀ G : Finset C.Law, G.Nonempty → ∃ l ∈ G, ∀ l' ∈ G, ¬ Every C l' l := fun G hG => by
    induction hG using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, Finset.mem_singleton_self a, fun l' hl' => by rw [Finset.mem_singleton.1 hl']; exact every_irrefl a⟩
    | cons a G ha hG ih =>
      obtain ⟨l, hl, hbest⟩ := ih
      by_cases hal : Every C a l
      · refine ⟨a, Finset.mem_cons_self a G, fun l' hl' => ?_⟩
        rcases Finset.mem_cons.1 hl' with rfl | h
        · exact every_irrefl l'
        · exact fun h' => hbest l' h (every_trans h' hal)
      · refine ⟨l, Finset.mem_cons_of_mem hl, fun l' hl' => ?_⟩
        rcases Finset.mem_cons.1 hl' with rfl | h
        · exact hal
        · exact hbest l' h
  obtain ⟨l, hl, h⟩ := this hfin.toFinset (hfin.toFinset_nonempty.2 hne)
  exact ⟨l, hfin.mem_toFinset.1 hl, fun l' hl' => h l' (hfin.mem_toFinset.2 hl')⟩

def NoWorseOutside (C : Contract W) (S₀ : Finset W.Being) (l l' : C.Law) : Prop :=
  ∀ b ∉ S₀, ∀ φ, Chooser φ → ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b)

theorem noWorse_of_le {S₀ : Finset W.Being} {l l' : C.Law} (h : ∀ b ∉ S₀, ∀ s, C.welfare l' s b ≤ C.welfare l s b) :
    NoWorseOutside C S₀ l l' := fun b hb _ hφ =>
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h b hb s)) (C.prob_pos s).le

theorem worth_gap_mono {S₀ S : Finset W.Being} (hS : S₀ ⊆ S) {l l' : C.Law} (h : NoWorseOutside C S₀ l l') {φ : ℝ → ℝ}
    (hφ : Chooser φ) : worth C S₀ φ l - worth C S₀ φ l' ≤ worth C S φ l - worth C S φ l' := by
  classical
  unfold worth
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun b _ hb => ?_
  rw [← mul_sub]
  exact mul_nonneg (C.chance_pos b).le (sub_nonneg.2 (h b hb φ hφ))

theorem every_of_span {S₀ : Finset W.Being} {l l' : C.Law} (h : ∀ φ, Chooser φ → worth C S₀ φ l' ≤ worth C S₀ φ l)
    (hs : ∃ φ, Chooser φ ∧ worth C S₀ φ l' < worth C S₀ φ l) (ho : NoWorseOutside C S₀ l l') : Every C l l' := by
  obtain ⟨φ, hφ, hlt⟩ := hs
  exact ⟨S₀, fun S hS ψ hψ => by linarith [worth_gap_mono hS ho hψ, h ψ hψ], φ, hφ,
    fun S hS => by linarith [worth_gap_mono hS ho hφ]⟩

theorem every_of_superior {l l' : C.Law} (h : C.Superior l l') {N : ℕ} (hN : NoWorseOutside C (W.upto N) l l') : Every C l l' := by
  obtain ⟨hp, φ, hφ, hs⟩ := h
  obtain ⟨T, ⟨h1, h2⟩, hT⟩ := ((hp.and hs).and (eventually_ge_atTop N)).exists
  have hsub : W.upto N ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
  refine every_of_span (S₀ := W.upto T) (fun ψ hψ => ?_) ⟨φ, hφ, ?_⟩ fun b hb => hN b fun hb' => hb (hsub hb')
  · rw [← value_eq_worth, ← value_eq_worth]; exact h1 ψ hψ
  · rw [← value_eq_worth, ← value_eq_worth]; exact h2

theorem worth_gap_eq {S₀ S : Finset W.Being} (hS : S₀ ⊆ S) {l l' : C.Law} (h : ∀ b ∉ S₀, ∀ s, C.welfare l s b = C.welfare l' s b)
    (φ : ℝ → ℝ) : worth C S φ l - worth C S φ l' = worth C S₀ φ l - worth C S₀ φ l' := by
  classical
  unfold worth
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_subset hS fun b _ hb => ?_).symm
  rw [Finset.sum_congr rfl fun s _ => by rw [h b hb s], sub_self]

theorem superior_iff_of_finite {S₀ : Finset W.Being} {l l' : C.Law} (h : ∀ b ∉ S₀, ∀ s, C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔ (∀ φ, Chooser φ → worth C S₀ φ l' ≤ worth C S₀ φ l) ∧ ∃ φ, Chooser φ ∧ worth C S₀ φ l' < worth C S₀ φ l := by
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    obtain ⟨T, ⟨h1, h2⟩, hT⟩ := ((hp.and hs).and (eventually_upto S₀)).exists
    refine ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
    · have := h1 ψ hψ
      rw [value_eq_worth, value_eq_worth] at this
      linarith [worth_gap_eq hT h ψ]
    · rw [value_eq_worth, value_eq_worth] at h2
      linarith [worth_gap_eq hT h φ]
  · rintro ⟨h1, φ, hφ, h2⟩
    exact superior_of_every (every_of_span h1 ⟨φ, hφ, h2⟩ (noWorse_of_le fun b hb s => (h b hb s).ge))

theorem every_iff_of_finite {S₀ : Finset W.Being} {l l' : C.Law} (h : ∀ b ∉ S₀, ∀ s, C.welfare l s b = C.welfare l' s b) :
    Every C l l' ↔ C.Superior l l' := by
  refine ⟨superior_of_every, fun hs => ?_⟩
  obtain ⟨h1, φ, hφ, h2⟩ := (superior_iff_of_finite h).1 hs
  exact every_of_span h1 ⟨φ, hφ, h2⟩ (noWorse_of_le fun b hb s => (h b hb s).ge)

def Ends (W : World) (N : ℕ) : Prop := ∀ b : W.Being, W.gen b ≤ N

theorem superior_iff_of_ends {N : ℕ} (hN : Ends W N) {l l' : C.Law} :
    C.Superior l l' ↔ (∀ φ, Chooser φ → C.value N φ l' ≤ C.value N φ l) ∧ ∃ φ, Chooser φ ∧ C.value N φ l' < C.value N φ l := by
  simp only [value_eq_worth]
  exact superior_iff_of_finite fun b hb => absurd (W.mem_upto.2 (hN b)) hb

theorem every_iff_of_ends {N : ℕ} (hN : Ends W N) {l l' : C.Law} : Every C l l' ↔ C.Superior l l' :=
  every_iff_of_finite (S₀ := W.upto N) fun b hb => absurd (W.mem_upto.2 (hN b)) hb

theorem value_lineage_of_ends [DecidableEq W.Lineage] {N : ℕ} (hN : Ends W N) (φ : ℝ → ℝ) (l : C.Law) :
    C.value N φ l = ∑ s ∈ C.states, C.prob s *
      ∑ L ∈ (W.upto N).image W.lineage, C.standing L * lmean (fun b => φ (C.welfare l s b)) L := by
  unfold Contract.value
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_chance_lineage C _ (fun _ _ b' _ => W.mem_upto.2 (hN b')), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

noncomputable def copiesIn (W : World) (F : Finset W.Lineage) : Finset W.Being := by
  classical exact F.biUnion fun L => copiesOf L

theorem mem_copiesIn {F : Finset W.Lineage} {b : W.Being} : b ∈ copiesIn W F ↔ W.lineage b ∈ F := by
  classical
  unfold copiesIn
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨L, hL, hb⟩ => by rwa [mem_copiesOf.1 hb], fun h => ⟨_, h, mem_copiesOf.2 rfl⟩⟩

theorem worth_lineages (F : Finset W.Lineage) (φ : ℝ → ℝ) (l : C.Law) (u : C.State → W.Lineage → ℝ)
    (hu : ∀ s b, C.welfare l s b = u s (W.lineage b)) :
    worth C (copiesIn W F) φ l = ∑ L ∈ F, C.standing L * ∑ s ∈ C.states, C.prob s * φ (u s L) := by
  classical
  unfold worth copiesIn
  rw [Finset.sum_biUnion fun L _ L' _ hne => Finset.disjoint_left.2 fun b h1 h2 =>
    hne ((mem_copiesOf.1 h1).symm.trans (mem_copiesOf.1 h2))]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [← C.standing_split L, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.sum_congr rfl fun s _ => by rw [hu s b, mem_copiesOf.1 hb]]

structure Recounted {W₁ W₂ : World} (C₁ : Contract W₁) (C₂ : Contract W₂) where
  law : C₁.Law ≃ C₂.Law
  state : C₁.State ≃ C₂.State
  prob_eq : ∀ s, C₂.prob (state s) = C₁.prob s
  lin : W₁.Lineage ≃ W₂.Lineage
  standing_eq : ∀ L, C₂.standing (lin L) = C₁.standing L
  u : C₁.Law → C₁.State → W₁.Lineage → ℝ
  uniform₁ : ∀ l s b, C₁.welfare l s b = u l s (W₁.lineage b)
  uniform₂ : ∀ l s b, C₂.welfare (law l) s b = u l (state.symm s) (lin.symm (W₂.lineage b))

def Recounted.ofRecount {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (R : Population.Recount C₁ C₂) : Recounted C₁ C₂ where
  law := R.law
  state := R.state
  prob_eq := R.prob_eq
  lin := R.lin
  standing_eq := R.standing_eq
  u := R.u
  uniform₁ := R.uniform₁
  uniform₂ := R.uniform₂

namespace Recounted

variable {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (R : Recounted C₁ C₂)

theorem worth_eq (F : Finset W₁.Lineage) (φ : ℝ → ℝ) (l : C₁.Law) :
    worth C₂ (copiesIn W₂ (F.map R.lin.toEmbedding)) φ (R.law l) = worth C₁ (copiesIn W₁ F) φ l := by
  rw [worth_lineages _ φ _ (fun s L => R.u l (R.state.symm s) (R.lin.symm L)) (R.uniform₂ l),
    worth_lineages F φ l (R.u l) (R.uniform₁ l), Finset.sum_map]
  refine Finset.sum_congr rfl fun L _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, R.standing_eq]
  congr 1
  symm
  refine Finset.sum_equiv R.state (fun s => by simp [C₁.mem_states, C₂.mem_states]) fun s _ => ?_
  rw [R.prob_eq, Equiv.symm_apply_apply]

theorem superior_iff {F : Finset W₁.Lineage} {l l' : C₁.Law} (h : ∀ L ∉ F, ∀ s, R.u l s L = R.u l' s L) :
    C₂.Superior (R.law l) (R.law l') ↔ C₁.Superior l l' := by
  rw [superior_iff_of_finite (C := C₁) (S₀ := copiesIn W₁ F) fun b hb s => by
      rw [R.uniform₁, R.uniform₁, h _ fun hL => hb (mem_copiesIn.2 hL)],
    superior_iff_of_finite (C := C₂) (S₀ := copiesIn W₂ (F.map R.lin.toEmbedding)) fun b hb s => by
      rw [R.uniform₂, R.uniform₂]
      refine h _ (fun hL => hb (mem_copiesIn.2 ?_)) _
      exact Finset.mem_map.2 ⟨_, hL, by simp⟩]
  simp only [R.worth_eq]

theorem justified_iff (hf : ∀ l, R.law l ∈ C₂.feasible ↔ l ∈ C₁.feasible)
    (h : ∀ l ∈ C₁.feasible, ∀ l' ∈ C₁.feasible, ∃ F : Finset W₁.Lineage, ∀ L ∉ F, ∀ s, R.u l s L = R.u l' s L) (l : C₁.Law) :
    C₂.Justified (R.law l) ↔ C₁.Justified l := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hf l).1 h1, fun l' hl' hs => ?_⟩
    obtain ⟨F, hF⟩ := h l' hl' l ((hf l).1 h1)
    exact h2 _ ((hf l').2 hl') ((R.superior_iff hF).2 hs)
  · rintro ⟨h1, h2⟩
    refine ⟨(hf l).2 h1, fun l' hl' hs => ?_⟩
    obtain ⟨m, rfl⟩ := R.law.surjective l'
    obtain ⟨F, hF⟩ := h m ((hf m).1 hl') l h1
    exact h2 _ ((hf m).1 hl') ((R.superior_iff hF).1 hs)

end Recounted

theorem finite_of_ends {W₁ W₂ : World} {C₁ : Contract W₁} {C₂ : Contract W₂} (R : Recounted C₁ C₂) {N : ℕ} (hN : Ends W₁ N)
    (l l' : C₁.Law) (hb : ∀ L, ∃ b, W₁.lineage b = L) : ∃ F : Finset W₁.Lineage, ∀ L ∉ F, ∀ s, R.u l s L = R.u l' s L := by
  classical
  refine ⟨(W₁.upto N).image W₁.lineage, fun L hL => ?_⟩
  obtain ⟨b, rfl⟩ := hb L
  exact absurd (Finset.mem_image_of_mem _ (W₁.mem_upto.2 (hN b))) hL

theorem order_decides (n : ℕ) :
    (∑ k ∈ range (2 * n), (if Even k then (2 : ℝ) else -1)) = n ∧
      (∑ _k ∈ range n, ((2 : ℝ) + ∑ _j ∈ range 4, (-1))) = -(2 * n) := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp
      ring
  · simp
    ring

noncomputable def turn (e : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 + e else if Even n then 2 else -2

theorem turn_whole (e : ℝ) (n : ℕ) : ∑ k ∈ range (n + 1), turn e k = if Even n then 1 + e else -1 + e := by
  induction n with
  | zero => simp [turn]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold turn
    rcases Nat.even_or_odd n with h | h
    · simp [h, Nat.even_add_one]; ring
    · simp [Nat.not_even_iff_odd.2 h, Nat.even_add_one]; ring

theorem whole_or_half {e : ℝ} (n : ℕ) :
    (∑ k ∈ range (n + 1), turn e k = if Even n then 1 + e else -1 + e) ∧
      ∑ k ∈ range (n + 1), turn e k + turn e (n + 1) / 2 = e := by
  refine ⟨turn_whole e n, ?_⟩
  rw [turn_whole]
  unfold turn
  rcases Nat.even_or_odd n with h | h
  · simp [h, Nat.even_add_one]
  · simp [Nat.not_even_iff_odd.2 h, Nat.even_add_one]

example : Population.RecountModel.C₂.Superior false true ↔ Population.RecountModel.C₁.Superior false true :=
  (Recounted.ofRecount Population.RecountModel.recount).superior_iff (F := Finset.univ) (l := false) (l' := true)
    fun L hL => absurd (Finset.mem_univ L) hL

example (l : Bool) : Population.RecountModel.C₂.Justified ((Recounted.ofRecount Population.RecountModel.recount).law l) ↔
    Population.RecountModel.C₁.Justified l :=
  (Recounted.ofRecount Population.RecountModel.recount).justified_iff Population.RecountModel.recount.feasible_iff
    (fun _ _ _ _ => ⟨Finset.univ, fun L hL => absurd (Finset.mem_univ L) hL⟩) l

example : Population.RecountModel.C₁.Superior false true ↔
    (∀ φ, Chooser φ → Population.RecountModel.C₁.value 0 φ true ≤ Population.RecountModel.C₁.value 0 φ false) ∧
      ∃ φ, Chooser φ ∧ Population.RecountModel.C₁.value 0 φ true < Population.RecountModel.C₁.value 0 φ false :=
  superior_iff_of_ends fun _ => le_rfl

end Lex.BareCounting
