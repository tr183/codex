import Lex.BareNeedFacts
import Lex.WithheldPower

open Filter

namespace Lex.BareRelieved

open Contract BareStepOne BareStepOneMore BareNeedFacts
open Lex.Checks.TwoOffices (world)

section General

variable {W : World} {C : Contract W} {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

def Relieved (C : Contract W) (a b : C.Law) : Prop :=
  (∀ s x, C.suffering a s x ≤ C.suffering b s x) ∨ ∃ s1 x1, C.suffering a s1 x1 < C.suffering b s1 x1 ∧
    ∀ s x, C.suffering b s x < C.suffering a s x → C.suffering a s x < C.suffering b s1 x1

def Raised (C : Contract W) (a b : C.Law) : Prop :=
  ∃ s0 x0, C.welfare b s0 x0 < C.welfare a s0 x0 ∧
    ∀ s x, C.welfare a s x < C.welfare b s x → C.welfare b s0 x0 < C.welfare a s x

theorem not_prefersP_of_raised {u v : C.State → W.Being → ℝ} {s0 : C.State} {x0 : W.Being} (h0 : v s0 x0 < u s0 x0)
    (h : ∀ s x, u s x < v s x → v s0 x0 < u s x) : ¬ PrefersP C v u := by
  classical
  intro hp
  obtain ⟨T, hT, hx⟩ := (Eventually.and hp (eventually_ge_atTop (W.gen x0))).exists
  let P : Finset (C.State × W.Being) := insert (s0, x0) ((C.states ×ˢ W.upto T).filter fun c => u c.1 c.2 < v c.1 c.2)
  obtain ⟨m, hm, hmin⟩ := P.exists_min_image (fun c => u c.1 c.2) ⟨_, Finset.mem_insert_self _ _⟩
  have hk : v s0 x0 < u m.1 m.2 := by
    rcases Finset.mem_insert.1 hm with e | e
    · rw [e]; exact h0
    · exact h _ _ (Finset.mem_filter.1 e).2
  refine absurd (hT _ (chooser_min (u m.1 m.2))) (not_le.2 ?_)
  unfold Contract.valueP
  have key : ∀ s x, x ∈ W.upto T → min (v s x) (u m.1 m.2) ≤ min (u s x) (u m.1 m.2) := fun s x hxT => by
    rcases lt_or_ge (u s x) (v s x) with hl | hl
    · have hc : u m.1 m.2 ≤ u s x := hmin (s, x) (Finset.mem_insert_of_mem (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨C.mem_states s, hxT⟩, hl⟩))
      rw [min_eq_right hc]; exact min_le_right _ _
    · exact min_le_min_right _ hl
  have lt : min (v s0 x0) (u m.1 m.2) < min (u s0 x0) (u m.1 m.2) := by
    rw [min_eq_left hk.le]; exact lt_min h0 hk
  have le' : ∀ s x, x ∈ W.upto T → C.prob s * C.chance x * min (v s x) (u m.1 m.2) ≤
      C.prob s * C.chance x * min (u s x) (u m.1 m.2) :=
    fun s x hxT => mul_le_mul_of_nonneg_left (key s x hxT) (mul_pos (C.prob_pos s) (C.chance_pos x)).le
  exact Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun x hxT => le' s x hxT) ⟨s0, C.mem_states s0,
    Finset.sum_lt_sum (fun x hxT => le' s0 x hxT) ⟨x0, W.mem_upto.2 hx,
      mul_lt_mul_of_pos_left lt (mul_pos (C.prob_pos s0) (C.chance_pos x0))⟩⟩

theorem Raised.not_prefers (h : Raised C a b) : ¬ PrefersP C (C.welfare b) (C.welfare a) :=
  let ⟨_, _, h0, h⟩ := h; not_prefersP_of_raised h0 h

theorem Raised.floor_up (h : Raised C a b) (hf : Floor C t b) : Floor C t a := fun s x => by
  obtain ⟨s0, x0, _, h⟩ := h
  rcases lt_or_ge (C.welfare a s x) (C.welfare b s x) with hl | hl
  · exact (hf s0 x0).trans (h s x hl).le
  · exact (hf s x).trans hl

theorem Relieved.not_superior (h : Relieved C a b) : ¬ SuperiorP C (negS C b) (negS C a) := by
  rcases h with h | ⟨s1, x1, h1, h⟩
  · rintro ⟨-, φ, hφ, hlt⟩
    obtain ⟨T, hT⟩ := hlt.exists
    refine absurd hT (not_lt.2 (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg (h s x))) (mul_pos (C.prob_pos s) (C.chance_pos x)).le))
  · exact fun hs => not_prefersP_of_raised (u := negS C a) (v := negS C b) (s0 := s1) (x0 := x1) (neg_lt_neg h1)
      (fun s x hl => neg_lt_neg (h s x (neg_lt_neg_iff.1 hl))) hs.1

theorem kept (hl : Raised C a b) (hs : Relieved C a b) (hF : FreedomTest C compt b → FreedomTest C compt a)
    (hR : RightsTest C b → RightsTest C a) (t : ℝ) : a ∈ OrderOfDecision C id {a, b} compt t :=
  WithheldPower.mem_od_pair_four.2 (Or.inr ⟨fun _ => OrdinalSuffering.suff_pass_not hs.not_superior, hF, hR, hl.floor_up⟩)

theorem kept_menu {A : Set C.Law} (ha : a ∈ A) (h : ∀ b ∈ A, b ≠ a → Raised C a b ∧ Relieved C a b ∧
    (FreedomTest C compt b → FreedomTest C compt a) ∧ (RightsTest C b → RightsTest C a)) (t : ℝ) :
    a ∈ OrderOfDecision C id A compt t := by
  refine ⟨ha, ?_⟩
  rintro b hb ⟨-, P, hP, h2, h3⟩
  by_cases e : b = a
  · rw [e] at h2; exact h3 h2
  · obtain ⟨hl, hs, hF, hR⟩ := h b hb e
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · refine h3 fun c hc hsup => ?_
      by_cases e' : c = a
      · rw [e'] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
      · exact absurd hsup (h c hc e').2.1.not_superior
    · exact h3 (hF h2)
    · exact h3 (hR h2)
    · exact h3 (hl.floor_up h2)

section Exact

variable (hl : Raised C a b) (hF : FreedomTest C compt a ↔ FreedomTest C compt b) (hR : RightsTest C a ↔ RightsTest C b)
include hl hF hR

theorem kept_iff (hx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    a ∈ OrderOfDecision C id {a, b} compt t ↔ (SuperiorP C (negS C b) (negS C a) → Floor C t a ∧ ¬ Floor C t b) := by
  by_cases hs : SuperiorP C (negS C b) (negS C a)
  · have sa : ¬ SufferingTest C id {a, b} a := fun h => hx (h b (Or.inr rfl) hs)
    have sb : SufferingTest C id {a, b} b := by rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_pref hs.1
    constructor
    · intro h _
      rcases WithheldPower.mem_od_pair_four.1 h with (h | h | h | h) | h
      · exact absurd h.1 sa
      · exact absurd (hF.1 h.1) h.2
      · exact absurd (hR.1 h.1) h.2
      · exact h
      · exact absurd (h.1 sb) sa
    · exact fun h => WithheldPower.mem_od_pair_four.2 (Or.inl (Or.inr (Or.inr (Or.inr (h hs)))))
  · exact iff_of_true (WithheldPower.mem_od_pair_four.2 (Or.inr ⟨fun _ => OrdinalSuffering.suff_pass_not hs, hF.2, hR.2,
      hl.floor_up⟩)) fun h => absurd h hs

theorem other_kept_iff (hx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    b ∈ OrderOfDecision C id {a, b} compt t ↔ SuperiorP C (negS C b) (negS C a) ∨
      ¬ SuperiorP C (negS C a) (negS C b) ∧ (Floor C t a → Floor C t b) := by
  by_cases hs : SuperiorP C (negS C b) (negS C a)
  · have sa : ¬ SufferingTest C id {a, b} a := fun h => hx (h b (Or.inr rfl) hs)
    have sb : SufferingTest C id {a, b} b := by rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_pref hs.1
    exact iff_of_true (WithheldPower.mem_od_pair_four'.2 (Or.inl (Or.inl ⟨sb, sa⟩))) (Or.inl hs)
  · have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_not hs
    constructor
    · intro h
      rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
      · exact absurd sa h.2
      · exact absurd (hF.2 h.1) h.2
      · exact absurd (hR.2 h.1) h.2
      · exact absurd (hl.floor_up h.1) h.2
      · exact Or.inr ⟨fun h' => OrdinalSuffering.suff_fail_sup h' hl.not_prefers (h.1 sa), h.2.2.2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact absurd h hs
      · refine WithheldPower.mem_od_pair_four'.2 (Or.inr ⟨fun _ => ?_, hF.1, hR.1, h2⟩)
        rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_not h1

theorem other_beside_iff (hs : Relieved C a b) :
    b ∈ OrderOfDecision C id {a, b} compt t ↔ ¬ SuperiorP C (negS C a) (negS C b) ∧ (Floor C t a → Floor C t b) := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_not hs.not_superior
  constructor
  · intro h
    rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
    · exact absurd sa h.2
    · exact absurd (hF.2 h.1) h.2
    · exact absurd (hR.2 h.1) h.2
    · exact absurd (hl.floor_up h.1) h.2
    · exact ⟨fun h' => OrdinalSuffering.suff_fail_sup h' hl.not_prefers (h.1 sa), h.2.2.2⟩
  · rintro ⟨h1, h2⟩
    refine WithheldPower.mem_od_pair_four'.2 (Or.inr ⟨fun _ => ?_, hF.1, hR.1, h2⟩)
    rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_not h1

end Exact

theorem kept_alone (hl : Raised C a b) (hs : Spares C a b) (hF : FreedomTest C compt b → FreedomTest C compt a)
    (hR : RightsTest C b → RightsTest C a) (t : ℝ) : OrderOfDecision C id {a, b} compt t = {a} := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_pref hs.superior.1
  have sb : ¬ SufferingTest C id {a, b} b := OrdinalSuffering.suff_fail_sup hs.superior hl.not_prefers
  ext l
  constructor
  · intro h
    rcases h.1 with rfl | e
    · rfl
    · rw [Set.mem_singleton_iff.1 e] at h
      rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
      · exact absurd h.1 sb
      · exact absurd (hF h.1) h.2
      · exact absurd (hR h.1) h.2
      · exact absurd (hl.floor_up h.1) h.2
      · exact absurd (h.1 sa) sb
  · intro h; rw [Set.mem_singleton_iff.1 h]
    exact kept hl (Or.inl hs.1) hF hR t

variable {H : Type} [Preorder H] {need : W.Being → ℝ} {F : W.Being → H → ℝ → ℝ} {g : C.Law → C.State → W.Being → ℝ}
  {harm : C.Law → C.State → W.Being → H} {s1 : C.State} {x1 : W.Being}

theorem relieved_of_facts (hN : OwnNeed need F) (ha : ∀ s x, C.suffering a s x = F x (harm a s x) (g a s x))
    (hb : ∀ s x, C.suffering b s x = F x (harm b s x) (g b s x)) (hh : ∀ s x, harm a s x ≤ harm b s x)
    (h1 : C.suffering a s1 x1 < C.suffering b s1 x1)
    (hg : ∀ s x, g a s x < g b s x → need x ≤ g a s x ∨ C.suffering a s x < C.suffering b s1 x1) : Relieved C a b := by
  refine Or.inr ⟨s1, x1, h1, fun s x hlt => ?_⟩
  rcases lt_or_ge (g a s x) (g b s x) with hl | hl
  · rcases hg s x hl with hn | hn
    · refine absurd hlt (not_lt.2 ?_)
      rw [ha, hb]
      exact (hN.enough x _ _ _ hn (hn.trans hl.le)).le.trans (hN.hurt x _ (hh s x))
    · exact hn
  · refine absurd hlt (not_lt.2 ?_)
    rw [ha, hb]
    exact (hN.goods x _ hl).trans (hN.hurt x _ (hh s x))

theorem relieved_of_lacks {f : ℝ → ℝ} (hf : StrictMono f) (ha : ∀ s x, C.suffering a s x = f (max (need x - g a s x) 0))
    (hb : ∀ s x, C.suffering b s x = f (max (need x - g b s x) 0)) (h1 : g b s1 x1 < need x1) (h1' : g b s1 x1 < g a s1 x1)
    (hg : ∀ s x, g a s x < g b s x → need x ≤ g a s x ∨ need x - g a s x < need x1 - g b s1 x1) : Relieved C a b := by
  have pos : 0 < need x1 - g b s1 x1 := by linarith
  refine Or.inr ⟨s1, x1, ?_, fun s x hlt => ?_⟩
  · rw [ha, hb, max_eq_left pos.le]; exact hf (max_lt (by linarith) pos)
  · rw [ha, hb] at hlt
    have hl := hf.lt_iff_lt.1 hlt
    have hgl : g a s x < g b s x := by
      by_contra hc
      exact absurd hl (not_lt.2 (max_le_max (by linarith [not_lt.1 hc]) le_rfl))
    rw [ha, hb, max_eq_left pos.le]
    refine hf (max_lt ?_ pos)
    rcases hg s x hgl with hn | hn
    · linarith
    · exact hn

theorem relieved_of_like_needs {S : ℝ → ℝ} (hS0 : ∀ y, 0 ≤ S y) (hS : Antitone S) (hS' : ∀ x y, x < y → 0 < S x → S y < S x)
    (hs : ∀ s x, C.suffering a s x ≠ C.suffering b s x ∨ C.welfare a s x ≠ C.welfare b s x →
      C.suffering a s x = S (C.welfare a s x) ∧ C.suffering b s x = S (C.welfare b s x)) (hl : Raised C a b) :
    Relieved C a b := by
  obtain ⟨s0, x0, h0, h⟩ := hl
  obtain ⟨e1, e2⟩ := hs s0 x0 (Or.inr h0.ne')
  have low : ∀ s x, C.suffering b s x < C.suffering a s x →
      C.welfare b s0 x0 < C.welfare a s x ∧ C.suffering a s x = S (C.welfare a s x) := fun s x hlt => by
    obtain ⟨f1, f2⟩ := hs s x (Or.inl hlt.ne')
    refine ⟨h s x ?_, f1⟩
    by_contra hc
    rw [f1, f2] at hlt
    exact absurd hlt (not_lt.2 (hS (not_lt.1 hc)))
  rcases eq_or_lt_of_le (hS0 (C.welfare b s0 x0)) with hz | hz
  · refine Or.inl fun s x => ?_
    by_contra hc
    obtain ⟨g1, g2⟩ := low s x (not_le.1 hc)
    have : C.suffering a s x ≤ 0 := by rw [g2, hz]; exact hS g1.le
    exact absurd (lt_of_le_of_lt (C.suffering_nonneg b s x) (not_le.1 hc)) (not_lt.2 this)
  · refine Or.inr ⟨s0, x0, by rw [e1, e2]; exact hS' _ _ h0 hz, fun s x hlt => ?_⟩
    obtain ⟨g1, g2⟩ := low s x hlt
    rw [g2, e2]; exact hS' _ _ g1 hz

end General

def gi (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 0 then 8 else if b = 1 then 6 else if b = 2 then 19 else 9)
  else (if b = 0 then 10 else if b = 1 then 3 else if b = 2 then 20 else 9)

def ui (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then 9 else if l then (if b = 0 then 1 else 0) else (if b = 1 then 2 else 0)

theorem gi0 (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ gi l s b := by unfold gi; split_ifs <;> norm_num
theorem ui0 (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ ui l s b := by unfold ui; split_ifs <;> norm_num

noncomputable abbrev ci : Contract world := gs gi ui gi0 ui0 fun _ _ => True

theorem ill_under_both (compt : Fin 3 → Fin 5 → Prop) :
    Raised ci true false ∧ Relieved ci true false ∧ ∀ t, true ∈ OrderOfDecision ci id {true, false} compt t := by
  have hl : Raised ci true false := by
    refine ⟨(0 : Fin 3), (1 : Fin 5), ?_, fun s x h => ?_⟩
    · show gi false 0 1 - ui false 0 1 < gi true 0 1 - ui true 0 1
      norm_num [gi, ui, Fin.ext_iff]
    · change gi true s x - ui true s x < gi false s x - ui false s x at h
      show gi false 0 1 - ui false 0 1 < gi true s x - ui true s x
      revert h; fin_cases x <;> norm_num [gi, ui, Fin.ext_iff]
  have hs : Relieved ci true false := by
    refine Or.inr ⟨(0 : Fin 3), (1 : Fin 5), ?_, fun s x h => ?_⟩
    · show ui true 0 1 < ui false 0 1
      norm_num [ui, Fin.ext_iff]
    · change ui false s x < ui true s x at h
      show ui true s x < ui false 0 1
      revert h; fin_cases x <;> norm_num [ui, Fin.ext_iff]
  exact ⟨hl, hs, kept hl hs (fun _ => freedomTest_of_free _ fun _ _ => trivial) fun _ => gs_rights _⟩

example : Relieved cn true false := by
  have hF : ∀ l s x, cn.suffering l s x = Fn x () (gn l s x) := fun l s x => by
    show un l s x = Fn x () (gn l s x)
    cases l <;> fin_cases x <;> norm_num [un, Fn, nd, gn, row]
  refine relieved_of_facts (harm := fun _ _ _ => ()) (s1 := (0 : Fin 3)) (x1 := (1 : Fin 5)) own (hF true) (hF false)
    (fun _ _ => le_rfl) ?_ (fun s x _ => Or.inl ?_)
  · show un true 0 1 < un false 0 1
    norm_num [un, row]
  · show nd x ≤ gn true s x
    fin_cases x <;> norm_num [nd, gn, row]

end Lex.BareRelieved
