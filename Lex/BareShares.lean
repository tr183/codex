import Lex.BareGoods
import Lex.BareCaseFacts

open Finset

namespace Lex.BareShares

open Contract BareGoods

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem takings_shared [DecidableEq W.Being] {G : Finset W.Being} {target : C.State → W.Being} {m q r : C.State → ℝ}
    (htar : ∀ s, target s ∈ G) (paid : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (owner : ∀ s, C.welfare l s (target s) ≤ m s - r s) (others : ∀ s, ∀ b ∈ G, b ≠ target s → C.welfare l s b ≤ m s + q s)
    (out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (net : ∀ s, q s * ∑ b ∈ G.erase (target s), C.chance b ≤ r s * C.chance (target s)) (hs : ∃ s, 0 < r s) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have key : C.Superior l' l := by
    refine level_superior (S := G) (m := m) out paid (fun s => ?_) ?_
    · rw [← Finset.add_sum_erase G _ (htar s), ← Finset.add_sum_erase G (fun b => C.chance b) (htar s)]
      have h1 := mul_le_mul_of_nonneg_left (owner s) (C.chance_pos (target s)).le
      have h2 : ∑ b ∈ G.erase (target s), C.chance b * C.welfare l s b ≤ ∑ b ∈ G.erase (target s), C.chance b * (m s + q s) :=
        Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
          (others s b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)) (C.chance_pos b).le
      rw [← Finset.sum_mul] at h2
      nlinarith [net s]
    · obtain ⟨s, h⟩ := hs
      exact ⟨s, target s, htar s, (owner s).trans_lt (by linarith)⟩
  exact ⟨key, fun hf hj => hj.2 l' hf key⟩

theorem price_shared [DecidableEq W.Being] {G : Finset W.Being} {target : C.State → W.Being} {m v : C.State → ℝ} {k : ℝ}
    (htar : ∀ s, target s ∈ G) (alike : ∀ b ∈ G, C.chance b = k) (paid : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (owner : ∀ s, C.welfare l s (target s) ≤ m s + v s / G.card - v s)
    (others : ∀ s, ∀ b ∈ G, b ≠ target s → C.welfare l s b ≤ m s + v s / G.card)
    (out : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (two : 2 ≤ G.card) (hs : ∃ s, 0 < v s) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hn : (2 : ℝ) ≤ G.card := by exact_mod_cast two
  have hn0 : (G.card : ℝ) ≠ 0 := by linarith
  refine takings_shared (q := fun s => v s / G.card) (r := fun s => v s - v s / G.card) htar paid
    (fun s => by linarith [owner s]) others out (fun s => ?_) ?_
  · rw [Finset.sum_congr rfl fun b hb => alike b (Finset.mem_of_mem_erase hb), Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (htar s), Nat.cast_sub (by omega), Nat.cast_one, alike _ (htar s)]
    refine le_of_eq ?_
    field_simp
  · obtain ⟨s, h⟩ := hs
    exact ⟨s, sub_pos.2 (div_lt_self h (by linarith))⟩

theorem stock_shared [DecidableEq W.Being] {owner later : W.Being} {u : ℝ → ℝ} {R : ℝ} {x : C.State → ℝ} (hne : owner ≠ later)
    (alike : C.chance owner = C.chance later) (hu : ConcaveOn ℝ (Set.Icc 0 R) u) (hx : ∀ s, 0 ≤ x s ∧ x s ≤ R)
    (first : ∀ s, C.welfare l s owner ≤ u (x s)) (rest : ∀ s, C.welfare l s later ≤ u (R - x s))
    (half₁ : ∀ s, C.welfare l' s owner = u (R / 2)) (half₂ : ∀ s, C.welfare l' s later = u (R / 2))
    (others : ∀ s b, b ≠ owner → b ≠ later → C.welfare l s b ≤ C.welfare l' s b) (hs : ∃ s, u (R - x s) < u (R / 2)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have key : C.Superior l' l := by
    refine level_superior (S := {owner, later}) (m := fun _ => u (R / 2)) (fun s b hb => ?_) (fun s b hb => ?_) (fun s => ?_) ?_
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      exact others s b hb.1 hb.2
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact half₁ s
      · rw [Finset.mem_singleton.1 hb]; exact half₂ s
    · rw [Finset.sum_pair hne, Finset.sum_pair hne, alike]
      have h := hu.2 (x := x s) (y := R - x s) ⟨(hx s).1, (hx s).2⟩ ⟨by linarith [(hx s).2], by linarith [(hx s).1]⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      rw [show 1 / 2 * x s + 1 / 2 * (R - x s) = R / 2 by ring] at h
      nlinarith [C.chance_pos later, first s, rest s]
    · obtain ⟨s, h⟩ := hs
      exact ⟨s, later, by simp, (rest s).trans_lt h⟩
  exact ⟨key, fun hf hj => hj.2 l' hf key⟩

theorem shut_out_superior [DecidableEq W.Being] {I M : Finset W.Being} {g d : C.State → W.Being → ℝ} {mid : C.State → ℝ} (hdis : Disjoint I M)
    (inc : ∀ s, ∀ b ∈ I, C.welfare l s b = C.welfare l' s b + g s b) (mov : ∀ s, ∀ b ∈ M, C.welfare l s b = C.welfare l' s b - d s b)
    (hg : ∀ s, ∀ b ∈ I, 0 ≤ g s b) (hd : ∀ s, ∀ b ∈ M, 0 ≤ d s b) (above : ∀ s, ∀ b ∈ I, mid s ≤ C.welfare l' s b)
    (below : ∀ s, ∀ b ∈ M, C.welfare l' s b ≤ mid s) (out : ∀ s b, b ∉ I ∪ M → C.welfare l s b ≤ C.welfare l' s b)
    (net : ∀ s, ∑ b ∈ I, C.chance b * g s b ≤ ∑ b ∈ M, C.chance b * d s b)
    (hs : ∃ s, ∑ b ∈ I, C.chance b * g s b < ∑ b ∈ M, C.chance b * d s b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have tot : ∀ s, ∑ b ∈ I ∪ M, C.chance b * C.welfare l s b = ∑ b ∈ I ∪ M, C.chance b * C.welfare l' s b +
      (∑ b ∈ I, C.chance b * g s b - ∑ b ∈ M, C.chance b * d s b) := fun s => by
    rw [Finset.sum_union hdis, Finset.sum_union hdis,
      Finset.sum_congr rfl fun b hb => by rw [inc s b hb, mul_add],
      Finset.sum_congr (s₁ := M) rfl fun b hb => by rw [mov s b hb, mul_sub],
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have key : C.Superior l' l := by
    refine superior_of_states (S := I ∪ M) ⟨out, fun s b hb b' hb' h1 h2 => ?_, fun s => by linarith [tot s, net s]⟩ ?_
    · have hbM : b ∈ M := (Finset.mem_union.1 hb).resolve_left fun hI => by rw [inc s b hI] at h1; linarith [hg s b hI]
      have hbI : b' ∈ I := (Finset.mem_union.1 hb').resolve_right fun hM => by rw [mov s b' hM] at h2; linarith [hd s b' hM]
      have e1 := mov s b hbM
      have e2 := inc s b' hbI
      have e3 := below s b hbM
      have e4 := above s b' hbI
      exact ⟨by linarith [hd s b hbM], by linarith [hg s b' hbI]⟩
    · obtain ⟨s, h⟩ := hs
      exact ⟨s, Or.inl (by linarith [tot s])⟩
  exact ⟨key, fun hf hj => hj.2 l' hf key⟩

theorem commons_case {G : Finset W.Being} {A : ℝ → ℝ} {c Xs d : ℝ} {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ}
    (h : Property.Commons C G l l' A c Xs d e κ) : C.ParetoBetter l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ G, 0 < e i := by
    by_contra hno
    push Not at hno
    exact absurd h.used (not_lt.2 (Finset.sum_nonpos hno))
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ G, i ≠ j := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.two
    by_cases hia : i = a
    · exact ⟨b, hb, by rw [hia]; exact hab⟩
    · exact ⟨a, ha, hia⟩
  obtain ⟨s₀, -⟩ := exists_selfish (C := C) (h.actor i hi)
  have hj0 := Property.nash_all_active h.nash hi hpi h.smooth h.crowding hj
  exact BareCaseFacts.quotas_better (e := fun _ => e) h.efficient (fun _ b hb => (h.nash b hb).1) (fun _ => h.used) h.open_welfare h.quota_welfare
    h.outside (s₀ := s₀) hj hj0 (hpi.trans_le (Property.le_others h.nash hi hj hij)) (h.nash j hj).2 h.crowding h.smooth

namespace Models

open Freedom.Small

noncomputable def twoW (x y x' y' : ℝ) (l : Bool) (_ : S4) (b : B3) : ℝ :=
  if b = 0 then (if l then x' else x) else if b = 1 then (if l then y' else y) else 5

noncomputable abbrev twoM (x y x' y' : ℝ) : Contract world3 := mk Bool Set.univ (twoW x y x' y') (freeR 0)

variable {x y x' y' : ℝ}

theorem out2 (l l' : Bool) (s : S4) (b : B3) (h : b ∉ ({0, 1} : Finset B3)) : (twoM x y x' y').welfare l s b ≤ (twoM x y x' y').welfare l' s b := by
  have e : b = 2 := by revert h; revert b; decide
  rw [e]
  show twoW x y x' y' l s 2 ≤ twoW x y x' y' l' s 2
  simp [twoW]

example : (twoM 7 5 6 6).Superior true false ∧ ¬ (twoM 7 5 6 6).Justified false := by
  have h := price_shared (C := twoM 7 5 6 6) (l := false) (l' := true) (G := {0, 1}) (target := fun _ => 1) (m := fun _ => 6) (v := fun _ => 2)
    (k := 2) (fun _ => by decide) (fun b hb => ?_) (fun s b hb => ?_) (fun s => ?_) (fun s b hb h1 => ?_) (fun s b hb => out2 _ _ s b hb)
    (by decide) ⟨(0, 0), by norm_num⟩
  · exact ⟨h.1, h.2 (Set.mem_univ _)⟩
  · show chance3 b = 2
    have e : b = 0 ∨ b = 1 := by revert hb; revert b; decide
    rcases e with e | e <;> simp [e, chance3]
  · show twoW 7 5 6 6 true s b = 6
    have e : b = 0 ∨ b = 1 := by revert hb; revert b; decide
    rcases e with e | e <;> simp [e, twoW]
  · show twoW 7 5 6 6 false s 1 ≤ 6 + 2 / (({0, 1} : Finset B3).card : ℝ) - 2
    rw [show ({0, 1} : Finset B3).card = 2 by decide]
    norm_num [twoW]
  · show twoW 7 5 6 6 false s b ≤ 6 + 2 / (({0, 1} : Finset B3).card : ℝ)
    have e : b = 0 := by revert hb h1; revert b; decide
    rw [e, show ({0, 1} : Finset B3).card = 2 by decide]
    norm_num [twoW]

example : (twoM 10 0 5 5).Superior true false ∧ ¬ (twoM 10 0 5 5).Justified false := by
  have h := stock_shared (C := twoM 10 0 5 5) (l := false) (l' := true) (owner := (0 : Fin 3)) (later := (1 : Fin 3)) (u := id) (R := 10)
    (x := fun _ => 10) (by decide) (by show chance3 0 = chance3 1; simp [chance3]) (concaveOn_id (convex_Icc _ _)) (fun _ => by norm_num)
    (fun s => by show twoW 10 0 5 5 false s 0 ≤ id 10; norm_num [twoW]) (fun s => by show twoW 10 0 5 5 false s 1 ≤ id (10 - 10); norm_num [twoW])
    (fun s => by show twoW 10 0 5 5 true s 0 = id (10 / 2); norm_num [twoW]) (fun s => by show twoW 10 0 5 5 true s 1 = id (10 / 2); norm_num [twoW])
    (fun s b h0 h1 => out2 _ _ s b (by rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h0, h1⟩)) ⟨(0, 0), by norm_num⟩
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

example : (twoM 9 3 8 5).Superior true false ∧ ¬ (twoM 9 3 8 5).Justified false := by
  have h := shut_out_superior (C := twoM 9 3 8 5) (l := false) (l' := true) (I := {0}) (M := {1}) (g := fun _ _ => 1) (d := fun _ _ => 2)
    (mid := fun _ => 6) (by decide) (fun s b hb => ?_) (fun s b hb => ?_) (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) (fun s b hb => ?_)
    (fun s b hb => ?_) (fun s b hb => out2 _ _ s b hb) (fun _ => ?_) ⟨(0, 0), ?_⟩
  · exact ⟨h.1, h.2 (Set.mem_univ _)⟩
  · rw [Finset.mem_singleton.1 hb]; show twoW 9 3 8 5 false s 0 = twoW 9 3 8 5 true s 0 + 1; norm_num [twoW]
  · rw [Finset.mem_singleton.1 hb]; show twoW 9 3 8 5 false s 1 = twoW 9 3 8 5 true s 1 - 2; norm_num [twoW]
  · rw [Finset.mem_singleton.1 hb]; show (6 : ℝ) ≤ twoW 9 3 8 5 true s 0; norm_num [twoW]
  · rw [Finset.mem_singleton.1 hb]; show twoW 9 3 8 5 true s 1 ≤ 6; norm_num [twoW]
  · show ∑ b ∈ ({0} : Finset B3), chance3 b * 1 ≤ ∑ b ∈ ({1} : Finset B3), chance3 b * 2
    rw [Finset.sum_singleton, Finset.sum_singleton]; norm_num [chance3]
  · show ∑ b ∈ ({0} : Finset B3), chance3 b * 1 < ∑ b ∈ ({1} : Finset B3), chance3 b * 2
    rw [Finset.sum_singleton, Finset.sum_singleton]; norm_num [chance3]

end Models

end Lex.BareShares
