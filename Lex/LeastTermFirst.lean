import Lex.VeilAsPrinted

namespace Lex.LeastTermFirst

open Finset Filter Contract OrderInForce

theorem piece_le {φ : ℝ → ℝ} (hφ : Chooser φ) {a b e s : ℝ} (hae : a ≤ e) (hbs : b ≤ s) (hab : a < b) (hes : e < s) :
    (φ s - φ e) * (b - a) ≤ (φ b - φ a) * (s - e) := by
  have has : 0 < s - a := by linarith
  have key : ∀ x, a ≤ x → x ≤ s → (s - x) * φ a + (x - a) * φ s ≤ (s - a) * φ x := fun x h1 h2 => by
    have h := hφ.2.2 (Set.mem_univ a) (Set.mem_univ s) (div_nonneg (sub_nonneg.2 h2) has.le) (div_nonneg (sub_nonneg.2 h1) has.le)
      (by rw [← add_div, div_eq_one_iff_eq has.ne']; ring)
    simp only [smul_eq_mul] at h
    have e1 : (s - x) / (s - a) * a + (x - a) / (s - a) * s = x := by field_simp; ring
    rw [e1] at h
    have h3 := mul_le_mul_of_nonneg_left h has.le
    have e2 : (s - a) * ((s - x) / (s - a) * φ a + (x - a) / (s - a) * φ s) = (s - x) * φ a + (x - a) * φ s := by field_simp
    linarith
  have hb := key b hab.le hbs
  have he := key e hae hes.le
  have h1 : (b - a) * (φ s - φ a) ≤ (s - a) * (φ b - φ a) := by linarith
  have h2 : (s - a) * (φ s - φ e) ≤ (s - e) * (φ s - φ a) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hab.le)
  have h4 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hes.le)
  refine le_of_mul_le_mul_left ?_ has
  calc (s - a) * ((φ s - φ e) * (b - a)) = (s - a) * (φ s - φ e) * (b - a) := by ring
    _ ≤ (s - e) * (φ s - φ a) * (b - a) := h3
    _ = (b - a) * (φ s - φ a) * (s - e) := by ring
    _ ≤ (s - a) * (φ b - φ a) * (s - e) := h4
    _ = (s - a) * ((φ b - φ a) * (s - e)) := by ring

variable {W : World}

section OneAccount

variable (C : Contract W) (S : Finset W.Being) (Vic : C.State → W.Being → Prop) (u v : C.State → W.Being → ℝ) (m : ℝ)

noncomputable def lost : ℝ := ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * max 0 (v s b - u s b)

open Classical in

noncomputable def spared : ℝ := ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (if Vic s b then max 0 (min m (u s b) - v s b) else 0)

structure TwoFacts : Prop where
  others : ∀ s, ∀ b ∉ S, v s b ≤ u s b
  ends : ∀ s, ∀ b ∈ S, u s b < v s b → ∀ s', ∀ b' ∈ S, Vic s' b' → v s' b' ≤ u s b
  stood : ∀ s, ∀ b ∈ S, u s b < v s b → m ≤ v s b
  less : lost C S u v < spared C S Vic u v m

variable {C S Vic u v m}

theorem lost_nonneg : 0 ≤ lost C S u v :=
  sum_nonneg fun s _ => sum_nonneg fun b _ => mul_nonneg (mul_nonneg (C.prob_pos s).le (C.chance_pos b).le) (le_max_left _ _)

theorem exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.2 (sum_nonpos hc))

open Classical in

theorem TwoFacts.gain (h : TwoFacts C S Vic u v m) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∃ L G : ℝ, 0 ≤ G ∧ (StrictMono φ → 0 < G) ∧ L * spared C S Vic u v m ≤ G * lost C S u v ∧
      G - L ≤ ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (u s b) - φ (v s b)) := by

  let l : C.State × W.Being → ℝ := fun p => C.prob p.1 * C.chance p.2 * max 0 (φ (v p.1 p.2) - φ (u p.1 p.2))
  let g : C.State × W.Being → ℝ := fun p => C.prob p.1 * C.chance p.2 *
    (if Vic p.1 p.2 then max 0 (φ (min m (u p.1 p.2)) - φ (v p.1 p.2)) else 0)
  let P := C.states ×ˢ S
  have w0 : ∀ p : C.State × W.Being, 0 ≤ C.prob p.1 * C.chance p.2 := fun p => mul_nonneg (C.prob_pos _).le (C.chance_pos _).le
  refine ⟨∑ p ∈ P, l p, ∑ p ∈ P, g p, sum_nonneg fun p _ => mul_nonneg (w0 p) (by split_ifs; exacts [le_max_left _ _, le_rfl]), fun hs => ?_, ?_, ?_⟩
  ·
    have hp : 0 < spared C S Vic u v m := lost_nonneg.trans_lt h.less
    obtain ⟨s, hs1, hs2⟩ := exists_pos_of_sum_pos hp
    obtain ⟨b, hb1, hb2⟩ := exists_pos_of_sum_pos hs2
    have hw : 0 < C.prob s * C.chance b := mul_pos (C.prob_pos s) (C.chance_pos b)
    have h3 := (mul_pos_iff_of_pos_left hw).1 hb2
    refine sum_pos' (fun p _ => mul_nonneg (w0 p) (by split_ifs; exacts [le_max_left _ _, le_rfl])) ⟨(s, b), mem_product.2 ⟨hs1, hb1⟩, mul_pos hw ?_⟩
    show 0 < (if Vic s b then max 0 (φ (min m (u s b)) - φ (v s b)) else 0)
    by_cases hV : Vic s b
    · rw [ite_eq_left hV] at h3 ⊢
      have h4 : v s b < min m (u s b) := by
        by_contra hc
        rw [max_eq_left (sub_nonpos.2 (not_lt.1 hc))] at h3
        exact lt_irrefl _ h3
      exact lt_max_of_lt_right (sub_pos.2 (hs h4))
    · rw [ite_eq_right hV] at h3
      exact absurd h3 (lt_irrefl _)
  · have e1 : spared C S Vic u v m = ∑ q ∈ P, C.prob q.1 * C.chance q.2 * (if Vic q.1 q.2 then max 0 (min m (u q.1 q.2) - v q.1 q.2) else 0) := by
      unfold spared; rw [sum_product]
    have e2 : lost C S u v = ∑ p ∈ P, C.prob p.1 * C.chance p.2 * max 0 (v p.1 p.2 - u p.1 p.2) := by
      unfold lost; rw [sum_product]
    rw [e1, e2, sum_mul_sum, sum_mul_sum, sum_comm]
    refine sum_le_sum fun q hq => sum_le_sum fun p hp => ?_
    have hq2 := (mem_product.1 hq).2
    have hp2 := (mem_product.1 hp).2
    have hw := mul_nonneg (w0 p) (w0 q)
    show C.prob p.1 * C.chance p.2 * max 0 (φ (v p.1 p.2) - φ (u p.1 p.2)) *
        (C.prob q.1 * C.chance q.2 * (if Vic q.1 q.2 then max 0 (min m (u q.1 q.2) - v q.1 q.2) else 0)) ≤
      C.prob q.1 * C.chance q.2 * (if Vic q.1 q.2 then max 0 (φ (min m (u q.1 q.2)) - φ (v q.1 q.2)) else 0) *
        (C.prob p.1 * C.chance p.2 * max 0 (v p.1 p.2 - u p.1 p.2))
    have main : max 0 (φ (v p.1 p.2) - φ (u p.1 p.2)) * (if Vic q.1 q.2 then max 0 (min m (u q.1 q.2) - v q.1 q.2) else 0) ≤
        (if Vic q.1 q.2 then max 0 (φ (min m (u q.1 q.2)) - φ (v q.1 q.2)) else 0) * max 0 (v p.1 p.2 - u p.1 p.2) := by
      by_cases hV : Vic q.1 q.2
      · rw [ite_eq_left hV, ite_eq_left hV]
        rcases le_or_gt (v p.1 p.2) (u p.1 p.2) with hl | hl
        · rw [max_eq_left (sub_nonpos.2 (hφ.1 hl)), zero_mul]
          exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
        · rcases le_or_gt (min m (u q.1 q.2)) (v q.1 q.2) with hg | hg
          · rw [max_eq_left (sub_nonpos.2 hg), mul_zero]
            exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
          · rw [max_eq_right (sub_nonneg.2 (hφ.1 hl.le)), max_eq_right (sub_nonneg.2 hg.le), max_eq_right (sub_nonneg.2 (hφ.1 hg.le)),
              max_eq_right (sub_nonneg.2 hl.le)]
            exact piece_le hφ (h.ends _ _ hp2 hl _ _ hq2 hV) ((min_le_left _ _).trans (h.stood _ _ hp2 hl)) hg hl
      · rw [ite_eq_right hV, ite_eq_right hV, mul_zero, zero_mul]
    have := mul_le_mul_of_nonneg_left main hw
    linarith
  · rw [← sum_sub_distrib, ← sum_product (f := fun p : C.State × W.Being => C.prob p.1 * C.chance p.2 * (φ (u p.1 p.2) - φ (v p.1 p.2)))]
    refine sum_le_sum fun p hp => ?_
    have hp2 := (mem_product.1 hp).2
    show C.prob p.1 * C.chance p.2 * (if Vic p.1 p.2 then max 0 (φ (min m (u p.1 p.2)) - φ (v p.1 p.2)) else 0) -
      C.prob p.1 * C.chance p.2 * max 0 (φ (v p.1 p.2) - φ (u p.1 p.2)) ≤ _
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (w0 p)
    rcases le_or_gt (v p.1 p.2) (u p.1 p.2) with hl | hl
    · have h1 := hφ.1 hl
      have h2 := hφ.1 (min_le_right m (u p.1 p.2))
      rw [max_eq_left (sub_nonpos.2 h1), sub_zero]
      split_ifs
      · exact max_le (by linarith) (by linarith)
      · linarith
    · have h1 := hφ.1 hl.le
      have h2 := hφ.1 (min_le_right m (u p.1 p.2))
      rw [max_eq_right (sub_nonneg.2 h1)]
      split_ifs
      · rw [max_eq_left (by linarith)]; linarith
      · linarith

theorem TwoFacts.value_ge (h : TwoFacts C S Vic u v m) {φ : ℝ → ℝ} (hφ : Chooser φ) {T : ℕ} (hT : S.sup W.gen ≤ T) :
    ∑ s ∈ C.states, ∑ b ∈ S, C.prob s * C.chance b * (φ (u s b) - φ (v s b)) ≤ valueP C T φ u - valueP C T φ v := by
  unfold valueP
  rw [← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_sub_distrib]
  refine (sum_le_sum_of_subset_of_nonneg (fun b hb => W.mem_upto.2 ((le_sup (f := W.gen) hb).trans hT)) fun b _ hb => ?_).trans
    (sum_le_sum fun b _ => (mul_sub _ _ _).le)
  exact mul_nonneg (mul_nonneg (C.prob_pos s).le (C.chance_pos b).le) (sub_nonneg.2 (hφ.1 (h.others s b hb)))

theorem TwoFacts.value_le (h : TwoFacts C S Vic u v m) {φ : ℝ → ℝ} (hφ : Chooser φ) {T : ℕ} (hT : S.sup W.gen ≤ T) : valueP C T φ v ≤ valueP C T φ u := by
  obtain ⟨L, G, hG, -, h1, h2⟩ := h.gain hφ
  have hp : 0 < spared C S Vic u v m := lost_nonneg.trans_lt h.less
  have h3 : L ≤ G := le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_left h.less.le hG)) hp
  linarith [h.value_ge hφ hT]

theorem TwoFacts.strict (h : TwoFacts C S Vic u v m) {φ : ℝ → ℝ} (hφ : Chooser φ) (hs : StrictMono φ) {T : ℕ} (hT : S.sup W.gen ≤ T) :
    valueP C T φ v < valueP C T φ u := by
  obtain ⟨L, G, -, hG, h1, h2⟩ := h.gain hφ
  have hp : 0 < spared C S Vic u v m := lost_nonneg.trans_lt h.less
  have h3 : L < G := lt_of_mul_lt_mul_right (h1.trans_lt (mul_lt_mul_of_pos_left h.less (hG hs))) hp.le
  linarith [h.value_ge hφ hT]

theorem TwoFacts.prefers (h : TwoFacts C S Vic u v m) : PrefersP C u v :=
  (eventually_ge_atTop (S.sup W.gen)).mono fun _ hT _ hφ => h.value_le hφ hT

theorem TwoFacts.better (h : TwoFacts C S Vic u v m) : SuperiorP C u v :=
  ⟨h.prefers, id, chooser_id, (eventually_ge_atTop (S.sup W.gen)).mono fun _ hT => h.strict chooser_id strictMono_id hT⟩

end OneAccount

section Accounts

variable {L Θ : Type*} {M : Family W L Θ} {A : Set Θ}

theorem beats {u : Family.Prof M} {l l' : L} (hA : A.Nonempty)
    (h : ∀ θ ∈ A, ∃ (S : Finset W.Being) (Vic : (M.C θ).State → W.Being → Prop) (m : ℝ), TwoFacts (M.C θ) S Vic (u θ l) (u θ l') m) :
    Family.Beats A u l l' := by
  refine ⟨fun θ hθ => ?_, ?_⟩
  · obtain ⟨S, Vic, m, h'⟩ := h θ hθ
    exact h'.prefers
  · obtain ⟨θ, hθ⟩ := hA
    obtain ⟨S, Vic, m, h'⟩ := h θ hθ
    exact ⟨θ, hθ, h'.better⟩

theorem release_falls {cap : W.Being → Prop} {l l' : L} (hA : A.Nonempty) (hl : l ∈ M.F)
    (h : ∀ θ ∈ A, ∃ (S : Finset W.Being) (Vic : (M.C θ).State → W.Being → Prop) (m : ℝ), TwoFacts (M.C θ) S Vic (M.welf cap θ l) (M.welf cap θ l') m) :
    l' ∉ M.J A cap := fun hJ => hJ.2 l hl (beats hA h)

end Accounts

namespace Example

open Checks.TwoOffices (world)

noncomputable def release (_ : Fin 3) : Fin 5 → ℝ := ![12, 10, 6, 6, 20]

noncomputable def term (_ : Fin 3) : Fin 5 → ℝ := ![10, 10, 20, 20, 15]

noncomputable def termAlone (_ : Fin 3) : Fin 5 → ℝ := ![10, 5, 20, 20, 20]

noncomputable abbrev soc : Contract world :=
  BareOrderDoubt.Model.tab (fun l => if l then term else release) (fun _ _ _ => 0)
    (fun l s b => by cases l <;> fin_cases b <;> norm_num [term, release]) fun _ _ _ => le_rfl

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (w : Fin 3 → Fin 5 → ℝ) : valueP soc T φ w = ∑ s : Fin 3, ∑ b : Fin 5, φ (w s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

def vic (_ : Fin 3) (b : Fin 5) : Prop := b = 2 ∨ b = 3

open Classical in

theorem facts : TwoFacts soc (univ : Finset (Fin 5)) vic term release 12 where
  others := fun _ b hb => absurd (mem_univ b) hb
  ends := fun s b _ h s' b' _ h' => by
    rcases h' with rfl | rfl <;> fin_cases b <;> first | (exfalso; norm_num [term, release] at h; done) | norm_num [term, release]
  stood := fun s b _ h => by
    fin_cases b <;> first | (exfalso; norm_num [term, release] at h; done) | norm_num [term, release]
  less := by
    unfold lost spared
    show ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * max 0 (release s b - term s b) <
      ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (if vic s b then max 0 (min 12 (term s b) - release s b) else 0)
    simp only [Fin.sum_univ_five, Fin.sum_univ_three]
    simp [term, release, vic]
    norm_num

theorem term_better : SuperiorP soc term release := facts.better

theorem split {a b : Fin 3 → Fin 5 → ℝ} {k : ℝ} (h1 : ∑ s : Fin 3, ∑ x : Fin 5, a s x < ∑ s : Fin 3, ∑ x : Fin 5, b s x)
    (h2 : ∑ s : Fin 3, ∑ x : Fin 5, min k (b s x) < ∑ s : Fin 3, ∑ x : Fin 5, min k (a s x)) : ¬ PrefersP soc a b ∧ ¬ PrefersP soc b a := by
  constructor <;> intro hp <;> obtain ⟨T, hT⟩ := hp.exists
  · have := hT id chooser_id
    rw [value_eq, value_eq] at this
    exact absurd this (not_le.2 h1)
  · have := hT (fun x => min k x) ⟨fun _ _ h => min_le_min le_rfl h, (concaveOn_const k convex_univ).inf (concaveOn_id convex_univ)⟩
    rw [value_eq, value_eq] at this
    exact absurd this (not_le.2 h2)

open Classical in

theorem without_help : (∀ s b, termAlone s b < release s b → 10 ≤ release s b) ∧ lost soc univ termAlone release < spared soc univ vic termAlone release 10 ∧
    termAlone 0 1 < release 0 2 ∧ ¬ PrefersP soc termAlone release ∧ ¬ PrefersP soc release termAlone := by
  have := split (a := release) (b := termAlone) (k := 6)
    (by simp [release, termAlone, Fin.sum_univ_five]; norm_num)
    (by simp only [Fin.sum_univ_five, Fin.sum_univ_three]; simp [release, termAlone]; norm_num)
  refine ⟨fun s b h => ?_, ?_, by norm_num [termAlone, release], this.symm⟩
  · fin_cases b <;> first | (exfalso; norm_num [termAlone, release] at h; done) | norm_num [termAlone, release]
  · unfold lost spared
    show ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * max 0 (release s b - termAlone s b) <
      ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (if vic s b then max 0 (min 10 (termAlone s b) - release s b) else 0)
    simp only [Fin.sum_univ_five, Fin.sum_univ_three]
    simp [termAlone, release, vic]
    norm_num

noncomputable def releaseTwo (_ : Fin 3) : Fin 5 → ℝ := ![3, 3, 1, 5, 5]

noncomputable def termTwo (_ : Fin 3) : Fin 5 → ℝ := ![1, 1, 10, 5, 5]

theorem level_needed : (∀ s s' b, termTwo s b < releaseTwo s b → releaseTwo s' 2 ≤ termTwo s b) ∧
    ∑ b : Fin 5, max 0 (releaseTwo 0 b - termTwo 0 b) = 4 ∧ termTwo 0 2 - releaseTwo 0 2 = 9 ∧
      ¬ PrefersP soc termTwo releaseTwo ∧ ¬ PrefersP soc releaseTwo termTwo := by
  have h := split (a := releaseTwo) (b := termTwo) (k := 3)
    (by simp only [Fin.sum_univ_five, Fin.sum_univ_three]; simp [releaseTwo, termTwo]; norm_num)
    (by simp only [Fin.sum_univ_five, Fin.sum_univ_three]; simp [releaseTwo, termTwo]; norm_num)
  refine ⟨fun s s' b hb => ?_, ?_, ?_, h.symm⟩
  · fin_cases b <;> first | (exfalso; norm_num [releaseTwo, termTwo] at hb; done) | norm_num [releaseTwo, termTwo]
  · simp only [Fin.sum_univ_five]; simp [releaseTwo, termTwo]; norm_num
  · simp [releaseTwo, termTwo]; norm_num

end Example

end Lex.LeastTermFirst
