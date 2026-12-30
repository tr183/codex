import Lex.BareStrikes

open Finset Filter

namespace Lex.BareFresh

open Contract BareHazard BareLeaks BareStrikes

variable {W : World} {C : Contract W} {E E' : C.State → W.Being → Prop} {ε : ℕ → ℝ} {l l' : C.Law}

theorem struck_nonneg (T : ℕ) : 0 ≤ struck C E T := by
  classical
  unfold struck
  refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ => mul_nonneg (C.weight_pos s b).le ?_
  split_ifs <;> norm_num

theorem struck_possible (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε) (hF : C.Continues)
    (hM : 0 < Contract.mass C) : ∃ s b, E s b := by
  obtain ⟨N, hN⟩ := late_chance h0 h1 hns hb (δ := 1 / 2) (by norm_num)
  exact possible_of_late hF hM (q := 1 - 1 / 2) (by norm_num) hN

theorem share_of_fresh (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε)
    (hF : C.Continues) (hM : 0 < Contract.mass C) {a c : ℝ} (hac : a < c) :
    ∀ᶠ T in atTop, a * weight C T ≤ c * struck C E T := by
  rcases le_total 0 a with ha | ha
  · exact (condition_of_fresh h0 h1 hns hb hF hM ha hac).mono fun T hT => hT.le
  · refine Filter.Eventually.of_forall fun T => ?_
    have hS := struck_nonneg (C := C) (E := E) T
    have hSW := struck_le_weight (C := C) (E := E) T
    have e1 : a * weight C T ≤ a * struck C E T := mul_le_mul_of_nonpos_left hSW ha
    have e2 : a * struck C E T ≤ c * struck C E T := mul_le_mul_of_nonneg_right hac.le hS
    linarith

theorem struck_all_of_no_births {cat : C.State → ℕ → Prop} {born : C.State → W.Being → Prop}
    (hE : ∀ s b, E s b ↔ cat s (W.gen b)) (hno : ∀ s b, cat s (W.gen b) → ¬ born s b) (T : ℕ) (b : W.Being) :
    struck C (fun s b => E s b ∧ born s b) T = 0 ∧
      chanceOf C E b = chanceOf C (fun s b => cat s (W.gen b)) b := by
  refine ⟨nobody_left (fun s b h => hno s b ((hE s b).1 h)) T, ?_⟩
  unfold BareHazard.chanceOf
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : cat s (W.gen b)
  · rw [ite_eq_left ((hE s b).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((hE s b).1 h')), ite_eq_right h]

theorem least_cap {grid : Finset ℝ} {law : ℝ → C.Law} {gain harm : ℝ → ℝ} {m : ℝ} (hm : m ∈ grid)
    (hfeas : ∀ l, l ∈ C.feasible ↔ ∃ x ∈ grid, l = law x)
    (hgives : ∀ x ∈ grid, TwoLevels C (law x) E (gain x) (gain x - harm x))
    (hharm : 0 ≤ harm m) (hworse : ∀ x ∈ grid, x ≠ m → gain x - harm x < gain m - harm m)
    (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε)
    (hF : C.Continues) (hM : 0 < Contract.mass C) {x : ℝ} (hx : x ∈ grid) : C.Justified (law x) ↔ x = m :=
  least_cap_only hm hfeas hgives (struck_possible h0 h1 hns hb hF hM) hharm hworse
    (fun y hy hne => share_of_fresh h0 h1 hns hb hF hM (by linarith [hworse y hy hne])) hx

theorem smaller_cap {gx wx gy wy : ℝ} (hx : TwoLevels C l E gx wx) (hy : TwoLevels C l' E gy wy) (hw : wx < wy)
    (hyh : wy ≤ gy) (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε)
    (hF : C.Continues) (hM : 0 < Contract.mass C) : C.Superior l' l := by
  have hpos := struck_possible h0 h1 hns hb hF hM
  rcases le_total gy gx with hg | hg
  · exact (cap_superior_iff hx hy hw hyh hg hpos).2 (share_of_fresh h0 h1 hns hb hF hM (by linarith))
  · refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
    · by_cases hE : E s b
      · rw [(hx s b).1 hE, (hy s b).1 hE]; exact hw.le
      · rw [(hx s b).2 hE, (hy s b).2 hE]; exact hg
    · obtain ⟨s, b, hE⟩ := hpos
      exact ⟨s, b, by rw [(hx s b).1 hE, (hy s b).1 hE]; exact hw⟩

theorem least_cap_over {grid : Finset ℝ} {law : ℝ → C.Law} {gain harm : ℝ → ℝ} {m : ℝ} (hm : m ∈ grid)
    (hgives : ∀ x ∈ grid, TwoLevels C (law x) E (gain x) (gain x - harm x)) (hharm : 0 ≤ harm m) (T : ℕ)
    (hworse : ∀ x ∈ grid, x ≠ m → gain x - harm x ≤ gain m - harm m)
    (hshare : ∀ x ∈ grid, x ≠ m → (gain x - gain m) * weight C T < (harm x - harm m) * struck C E T) {x : ℝ}
    (hx : x ∈ grid) (hne : x ≠ m) :
    (∀ φ, Chooser φ → C.value T φ (law x) ≤ C.value T φ (law m)) ∧ C.value T id (law x) < C.value T id (law m) := by
  have h := hshare x hx hne
  refine ⟨fun φ hφ => ?_, ?_⟩
  · rcases le_total (gain m) (gain x) with hg | hg
    · exact (cap_at_iff (hgives x hx) (hgives m hm) (hworse x hx hne) (by linarith) hg T).2 (by linarith) φ hφ
    · rw [value_two (hgives x hx) T φ, value_two (hgives m hm) T φ]
      have a1 := mul_le_mul_of_nonneg_left (hφ.1 hg) (sub_nonneg.2 (struck_le_weight (C := C) (E := E) T))
      have a2 := mul_le_mul_of_nonneg_left (hφ.1 (hworse x hx hne)) (struck_nonneg (C := C) (E := E) T)
      linarith
  · rw [value_two (hgives x hx) T id, value_two (hgives m hm) T id]
    simp only [id]
    linarith

theorem small {a c r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hr : 0 < r) : ∃ δ, 0 < δ ∧ δ < r ∧ a * δ < c := by
  have hs : 0 < 2 * (a + 1) := by linarith
  have h0 : 0 < min (c / (2 * (a + 1))) (r / 2) := lt_min (div_pos hc hs) (by linarith)
  refine ⟨min (c / (2 * (a + 1))) (r / 2), h0, ?_, ?_⟩
  · have := min_le_right (c / (2 * (a + 1))) (r / 2)
    linarith
  · have h1 := min_le_left (c / (2 * (a + 1))) (r / 2)
    have h2 : min (c / (2 * (a + 1))) (r / 2) * (2 * (a + 1)) ≤ c := (le_div_iff₀ hs).1 h1
    nlinarith

theorem ban_of_fresh {g w z : ℝ} (hg : ∀ s b, C.welfare l s b ≤ g) (hw : ∀ s b, E s b → C.welfare l s b ≤ w)
    (hz : ∀ s b, z ≤ C.welfare l' s b) (hwg : w < g) (hwz : w < z) (hF : C.Continues) (hM : 0 < Contract.mass C)
    (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε) : C.Superior l' l := by
  have hd : 0 < g - w := by linarith
  obtain ⟨δ, hδ0, -, hδ⟩ := small (a := g - w) (c := z - w) (r := 1) hd.le (by linarith) one_pos
  obtain ⟨N, hN⟩ := late_chance h0 h1 hns hb hδ0
  refine ban_from_a_date (q := 1 - δ) (N := N) hg hw hz hwg hF hM ((div_lt_iff₀ hd).2 ?_) hN
  nlinarith

theorem guarded_of_fresh {gR gC w Q : ℝ} {N' : ℕ} (hR : ∀ s b, C.welfare l s b ≤ gR)
    (hRw : ∀ s b, E s b → C.welfare l s b ≤ w) (hC : ∀ s b, ¬ E' s b → gC ≤ C.welfare l' s b)
    (hCw : ∀ s b, E' s b → w ≤ C.welfare l' s b) (hwR : w ≤ gR) (hwC : w < gC) (hF : C.Continues)
    (hM : 0 < Contract.mass C) (hQ1 : Q < 1) (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1) (hns : ¬ Summable ε) (hb : Fresh C E ε)
    (hN' : ∀ b, N' ≤ W.gen b → chanceOf C E' b ≤ Q * Contract.mass C) : C.Superior l' l := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := small (a := gR - w) (c := (gC - w) * (1 - Q)) (r := 1 - Q) (by linarith)
    (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨N, hN⟩ := late_chance h0 h1 hns hb hδ0
  have e : (gR - w) * (1 - (1 - δ)) = (gR - w) * δ := by ring
  exact guarded_from_a_date (q := 1 - δ) (Q := Q) (N := max N N') hR hRw hC hCw hwR hwC.le hF hM (by linarith)
    (fun b hb' => hN b (le_trans (le_max_left _ _) hb')) (fun b hb' => hN' b (le_trans (le_max_right _ _) hb'))
    (by rw [e]; exact hδ)

theorem unverified_of_fresh {lV lP : C.Law} {gR gC w z Q : ℝ} {N' : ℕ} (hR : ∀ s b, C.welfare l s b ≤ gR)
    (hRw : ∀ s b, E s b → C.welfare l s b ≤ w) (hC : ∀ s b, ¬ E' s b → gC ≤ C.welfare lV s b)
    (hCw : ∀ s b, E' s b → w ≤ C.welfare lV s b) (hz : ∀ s b, z ≤ C.welfare lP s b) (hwR : w < gR) (hwC : w < gC)
    (hwz : w < z) (hF : C.Continues) (hM : 0 < Contract.mass C) (hQ1 : Q < 1) (h0 : ∀ k, 0 ≤ ε k) (h1 : ∀ k, ε k ≤ 1)
    (hns : ¬ Summable ε) (hb : Fresh C E ε) (hN' : ∀ b, N' ≤ W.gen b → chanceOf C E' b ≤ Q * Contract.mass C) :
    C.Superior lV l ∧ C.Superior lP l ∧ (lV ∈ C.feasible ∨ lP ∈ C.feasible → ¬ C.Justified l) := by
  have a := guarded_of_fresh hR hRw hC hCw hwR.le hwC hF hM hQ1 h0 h1 hns hb hN'
  have b := ban_of_fresh hR hRw hz hwR hwz hF hM h0 h1 hns hb
  exact ⟨a, b, fun h hj => h.elim (fun h => hj.2 _ h a) fun h => hj.2 _ h b⟩

theorem fewer_struck_superior {g w : ℝ} (hR : TwoLevels C l E g w) (hC : TwoLevels C l' E' g w) (hwg : w < g)
    (hle : ∀ b, chanceOf C E' b ≤ chanceOf C E b) (hlt : ∃ b, chanceOf C E' b < chanceOf C E b) : C.Superior l' l := by
  obtain ⟨b₀, hb₀⟩ := hlt
  refine guarded_superior hR hC hwg.le le_rfl ?_
  refine Filter.eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩
  have hS : struck C E' T < struck C E T := by
    rw [struck_eq, struck_eq]
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hb₀ (C.chance_pos b₀)⟩
  have := mul_lt_mul_of_pos_left hS (sub_pos.2 hwg)
  linarith

theorem chance_le_of_imp (h : ∀ s b, E' s b → E s b) (b : W.Being) : chanceOf C E' b ≤ chanceOf C E b := by
  unfold BareHazard.chanceOf
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  by_cases h' : E' s b
  · rw [ite_eq_left h', ite_eq_left (h s b h')]
  · rw [ite_eq_right h']; split_ifs <;> norm_num

theorem chance_lt_of_spared (h : ∀ s b, E' s b → E s b) {s : C.State} {b : W.Being} (h1 : E s b) (h2 : ¬ E' s b) :
    chanceOf C E' b < chanceOf C E b := by
  unfold BareHazard.chanceOf
  refine Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos t).le)
    ⟨s, C.mem_states s, mul_lt_mul_of_pos_left ?_ (C.prob_pos s)⟩
  · by_cases h' : E' t b
    · rw [ite_eq_left h', ite_eq_left (h t b h')]
    · rw [ite_eq_right h']; split_ifs <;> norm_num
  · rw [ite_eq_left h1, ite_eq_right h2]; norm_num

namespace Models

open LongRun.Models BareLeaks.Models Freedom.Small BareHazard.Models

def soonE (s : Fin 2 × Fin 2) (b : ℕ × Fin 2) : Prop := 1 ≤ b.1 ∨ s.2 = 1

noncomputable abbrev soonC : Contract (world ℕ id finN) :=
  contract ℕ id finN 0 (by norm_num) fun s n => decide (1 ≤ n ∨ s.2 = 1)

theorem soon_two : TwoLevels soonC true soonE 1 0 := fun s b => by
  constructor <;> intro hE
  · show wel 0 (fun s n => decide (1 ≤ n ∨ s.2 = 1)) true s (id b.1) = 0
    unfold soonE at hE
    simp only [wel, id, Bool.cond_true, decide_eq_true hE, ite_true]
  · show wel 0 (fun s n => decide (1 ≤ n ∨ s.2 = 1)) true s (id b.1) = 1
    unfold soonE at hE
    simp only [wel, id, Bool.cond_true, decide_eq_false hE, Bool.false_eq_true, ite_false]

theorem soon_mass : Contract.mass soonC = 1 := sum_quarter

theorem soon_chance (b : ℕ × Fin 2) (h : 1 ≤ b.1) : BareHazard.chanceOf soonC soonE b = 1 := by
  have hs : soonC.states = Finset.univ := rfl
  unfold BareHazard.chanceOf soonE
  rw [hs]
  simp only [h, true_or, ite_true, mul_one]
  exact sum_quarter

theorem soon_chance_nonneg (b : ℕ × Fin 2) : 0 ≤ BareHazard.chanceOf soonC soonE b := by
  unfold BareHazard.chanceOf
  refine Finset.sum_nonneg fun s _ => mul_nonneg (soonC.prob_pos s).le ?_
  split_ifs <;> norm_num

theorem soon_fresh : Fresh soonC soonE εU := fun b => by
  rw [soon_mass]
  by_cases h : 1 ≤ b.1
  · rw [soon_chance b h, sub_self, mul_one]
    exact LongRun.survival_nonneg (fun k => (εU_mem k).2) _
  · have h0 : W0 b = 0 := by unfold W0; omega
    show (1 : ℝ) - _ ≤ LongRun.survival εU (W0 b) * 1
    rw [h0]
    have : LongRun.survival εU 0 = 1 := by simp [LongRun.survival, εU]
    rw [this]
    linarith [soon_chance_nonneg b]

theorem soon_endless : ¬ Summable εU :=
  LongRun.not_summable_of_eventually_ge (σ := 1 / 2) (by norm_num) (n₀ := 1)
    fun k hk => by unfold εU; rw [ite_eq_right (by omega)]

theorem soon_ban : soonC.Superior false true :=
  ban_of_fresh (E := soonE) (g := 1) (w := 0) (z := 1 / 4)
    (fun s b => by
      by_cases hE : soonE s b
      · rw [(soon_two s b).1 hE]; norm_num
      · rw [(soon_two s b).2 hE])
    (fun s b hE => ((soon_two s b).1 hE).le) (fun _ _ => le_rfl) (by norm_num) (by norm_num) (continues_endless _ _ _)
    (by rw [soon_mass]; norm_num) (fun k => (εU_mem k).1) (fun k => (εU_mem k).2) soon_endless soon_fresh

example (x : ℝ) (hx : x ∈ ({1, 2} : Finset ℝ)) : soonC.Justified (if x = 1 then false else true) ↔ x = 1 := by
  refine least_cap (C := soonC) (E := soonE) (grid := {1, 2}) (law := fun x => if x = 1 then false else true)
    (gain := fun x => if x = 1 then 1 / 4 else 1) (harm := fun x => if x = 1 then 0 else 1) (m := 1) (by simp) (fun l => ?_)
    (fun x _ s b => ?_) (by norm_num) (fun x _ h => by simp only [ite_eq_right h, ite_true]; norm_num) (fun k => (εU_mem k).1)
    (fun k => (εU_mem k).2) soon_endless soon_fresh (continues_endless _ _ _) (by rw [soon_mass]; norm_num) hx
  · refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    cases l
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by norm_num⟩
  · by_cases h : x = 1
    · subst h
      simp only [ite_true]
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · show (1 / 4 : ℝ) = 1 / 4 - 0
        norm_num
      · rfl
    · simp only [ite_eq_right h]
      have := soon_two s b
      exact ⟨fun hE => (this.1 hE).trans (by norm_num), this.2⟩

noncomputable def slipW : Bool → S4 → B3 → ℝ
  | true, s, b => if (s.1 = 1 ∧ s.2 = 1) ∧ b ≠ 1 then 0 else 10
  | false, s, b => if s.2 = 1 ∧ b ≠ 1 then 0 else 10

noncomputable abbrev slipM : Contract world3 := mk Bool Set.univ slipW (freeR 0)

example : slipM.Superior true false :=
  fewer_struck_superior (E := hit) (E' := rareHit) (g := 10) (w := 0)
    (fun s b => ⟨fun h => by show slipW false s b = 0; exact ite_eq_left h, fun h => by show slipW false s b = 10; exact ite_eq_right h⟩)
    (fun s b => ⟨fun h => by show slipW true s b = 0; exact ite_eq_left h, fun h => by show slipW true s b = 10; exact ite_eq_right h⟩)
    (by norm_num) (chance_le_of_imp fun _ _ h => ⟨h.1.2, h.2⟩)
    ⟨(0 : Fin 3), chance_lt_of_spared (fun _ _ h => ⟨h.1.2, h.2⟩) (s := ((0 : Fin 2), (1 : Fin 2))) ⟨rfl, by decide⟩
      fun h => absurd h.1.1 (by decide)⟩

noncomputable def lessW : Bool → S4 → B3 → ℝ
  | true, s, b => if s.2 = 1 ∧ b ≠ 1 then 5 else 10
  | false, s, b => if s.2 = 1 ∧ b ≠ 1 then 0 else 9

noncomputable abbrev lessM : Contract world3 := mk Bool Set.univ lessW (freeR 0)

example (T : ℕ) (φ : ℝ → ℝ) (hφ : Chooser φ) : lessM.value T φ false ≤ lessM.value T φ true := by
  have h := (least_cap_over (C := lessM) (E := hit) (grid := {1, 2}) (law := fun x => if x = 1 then true else false)
    (gain := fun x => if x = 1 then 10 else 9) (harm := fun x => if x = 1 then 5 else 9) (m := 1) (by simp)
    (fun x _ s b => ?_) (by norm_num) T (fun x _ h => by simp only [ite_eq_right h, ite_true]; norm_num)
    (fun x _ h => ?_) (x := 2) (by simp) (by norm_num)).1 φ hφ
  · simpa using h
  · by_cases h : x = 1
    · subst h
      simp only [ite_true]
      exact ⟨fun hE => (show lessW true s b = 5 from ite_eq_left hE).trans (by norm_num), fun hE => show lessW true s b = 10 from ite_eq_right hE⟩
    · simp only [ite_eq_right h]
      exact ⟨fun hE => (show lessW false s b = 0 from ite_eq_left hE).trans (by norm_num), fun hE => show lessW false s b = 9 from ite_eq_right hE⟩
  · rw [show weight lessM T = 20 from hit_weight T, show struck lessM hit T = 6 from hit_struck T]
    simp only [ite_eq_right h, ite_true]
    norm_num

end Models

end Lex.BareFresh

#print axioms Lex.BareFresh.struck_nonneg
#print axioms Lex.BareFresh.struck_possible
#print axioms Lex.BareFresh.share_of_fresh
#print axioms Lex.BareFresh.struck_all_of_no_births
#print axioms Lex.BareFresh.least_cap
#print axioms Lex.BareFresh.smaller_cap
#print axioms Lex.BareFresh.least_cap_over
#print axioms Lex.BareFresh.small
#print axioms Lex.BareFresh.ban_of_fresh
#print axioms Lex.BareFresh.guarded_of_fresh
#print axioms Lex.BareFresh.unverified_of_fresh
#print axioms Lex.BareFresh.fewer_struck_superior
#print axioms Lex.BareFresh.chance_le_of_imp
#print axioms Lex.BareFresh.chance_lt_of_spared
#print axioms Lex.BareFresh.Models.soon_ban
