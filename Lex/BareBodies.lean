import Lex.BareExposure
import Lex.BareHarm
import Lex.Obligations
import Lex.QuorumBloc

namespace Lex.BareBodies

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W}

noncomputable def both (C : Contract W) (a b : W.Being) : ℝ := ∑ s ∈ C.states, C.prob s * if C.bad s a ∧ C.bad s b then 1 else 0

noncomputable def all3 (C : Contract W) (a b c : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * if C.bad s a ∧ C.bad s b ∧ C.bad s c then 1 else 0

noncomputable def bench (C : Contract W) (a b c : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * if (C.bad s a ∧ C.bad s b) ∨ (C.bad s a ∧ C.bad s c) ∨ (C.bad s b ∧ C.bad s c) then 1 else 0

theorem bench_rate (a b c : W.Being) : bench C a b c = both C a b + both C a c + both C b c - 2 * all3 C a b c := by
  unfold bench both all3
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s a <;> by_cases h2 : C.bad s b <;> by_cases h3 : C.bad s c <;> simp [h1, h2, h3] <;> ring

theorem both_le_bench (a b c : W.Being) : both C a b ≤ bench C a b c := by
  unfold both bench
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  by_cases h : C.bad s a ∧ C.bad s b
  · rw [ite_eq_left h, ite_eq_left (Or.inl h)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

theorem bench_worse {a b : W.Being} (c : W.Being) {p : ℝ} (h : 3 * p ^ 2 - 2 * p ^ 3 < both C a b) :
    3 * p ^ 2 - 2 * p ^ 3 < bench C a b c := h.trans_le (both_le_bench a b c)

theorem concur_rate (a b : W.Being) : both C a b ≤ C.pBad a ∧ both C a b ≤ C.pBad b := by
  have h : ∀ x, C.pBad x = ∑ s ∈ C.states, C.prob s * if C.bad s x then 1 else 0 := fun x => by
    have := sum_ite_bad (C := C) x 1 0
    rw [mul_one, mul_zero, add_zero] at this
    exact this.symm
  rw [h, h]
  unfold both
  constructor <;>
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    by_cases h1 : C.bad s a <;> by_cases h2 : C.bad s b <;> simp [h1, h2]

theorem concur_idle_iff (a b : W.Being) : both C a b = C.pBad a ↔ ∀ s, C.bad s a → C.bad s b := by
  have h : C.pBad a = ∑ s ∈ C.states, C.prob s * if C.bad s a then 1 else 0 := by
    have := sum_ite_bad (C := C) a 1 0
    rw [mul_one, mul_zero, add_zero] at this
    exact this.symm
  rw [h]
  unfold both
  have hle : ∀ s ∈ C.states, C.prob s * (if C.bad s a ∧ C.bad s b then (1 : ℝ) else 0) ≤
      C.prob s * if C.bad s a then 1 else 0 := fun s _ => mul_le_mul_of_nonneg_left (by
    by_cases h1 : C.bad s a <;> by_cases h2 : C.bad s b <;> simp [h1, h2]) (C.prob_pos s).le
  rw [Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h' s hs
    have := h' s (C.mem_states s)
    by_contra hb
    simp only [hs, hb, and_false, ite_false, ite_true, mul_zero, mul_one] at this
    exact absurd this (C.prob_pos s).ne
  · intro h' s _
    by_cases h1 : C.bad s a
    · simp [h1, h' s h1]
    · simp [h1]

variable {l l' : C.Law} {S : Finset W.Being}

theorem net_one_state {s₀ : C.State} (hsame : ∀ s, s ≠ s₀ → ∀ b ∈ S, C.welfare l' s b = C.welfare l s b) :
    net C S (C.welfare l') (C.welfare l) =
      C.prob s₀ * ∑ b ∈ S, C.chance b * (C.welfare l' s₀ b - C.welfare l s₀ b) := by
  unfold net
  rw [Finset.sum_product, Finset.sum_eq_single_of_mem s₀ (C.mem_states s₀) fun s _ hs => ?_, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun b _ => by
      show C.prob s₀ * C.chance b * (C.welfare l' s₀ b - C.welfare l s₀ b) = _
      ring
  · refine Finset.sum_eq_zero fun b hb => ?_
    show C.prob s * C.chance b * (C.welfare l' s b - C.welfare l s b) = 0
    rw [hsame s hs b hb, sub_self, mul_zero]

theorem one_state (hj : C.Justified l) (hf : l' ∈ C.feasible) {s₀ : C.State}
    (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hsame : ∀ s, s ≠ s₀ → ∀ b ∈ S, C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) :
    ∑ b ∈ S, C.chance b * (C.welfare l' s₀ b - C.welfare l s₀ b) ≤ 0 := by
  have h := net_nonpos_of_justified hj hf ho hb
  rw [net_one_state hsame] at h
  by_contra hn
  push Not at hn
  exact absurd (mul_pos (C.prob_pos s₀) hn) (not_lt.2 h)

theorem best_rule_justified (hf : l ∈ C.feasible) (hbest : ∀ m ∈ C.feasible, m ≠ l →
      ∃ S : Finset W.Being, (∀ s b, b ∉ S → C.welfare m s b = C.welfare l s b) ∧
        (∀ s, ∑ b ∈ S, C.chance b * (C.welfare m s b - C.welfare l s b) ≤ 0) ∧
        ∃ s, ∑ b ∈ S, C.chance b * (C.welfare m s b - C.welfare l s b) < 0) : C.Justified l := by
  refine BareExposure.mean_end_justified chooser_id hf fun m hm hne => ?_
  obtain ⟨S, ho, h1, s₁, h2⟩ := hbest m hm hne
  refine ((value_id_sub ho).mono fun T hT => ?_).frequently
  have hneg : net C S (C.welfare m) (C.welfare l) < 0 := by
    unfold net
    rw [Finset.sum_product]
    have e : ∀ s, ∑ b ∈ S, C.prob s * C.chance b * (C.welfare m s b - C.welfare l s b) =
        C.prob s * ∑ b ∈ S, C.chance b * (C.welfare m s b - C.welfare l s b) := fun s => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    refine Finset.sum_neg' (fun s _ => ?_) ⟨s₁, C.mem_states s₁, ?_⟩
    · show ∑ b ∈ S, C.prob s * C.chance b * (C.welfare m s b - C.welfare l s b) ≤ 0
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (h1 s)
    · show ∑ b ∈ S, C.prob s₁ * C.chance b * (C.welfare m s₁ b - C.welfare l s₁ b) < 0
      rw [e]
      exact mul_neg_of_pos_of_neg (C.prob_pos s₁) h2
  linarith

theorem quota_exact {F A g c : ℝ} (hFA : 0 < F + A) (hgc : 0 < g + c) : 0 < F * g - A * c ↔ c / (g + c) < F / (F + A) := by
  rw [div_lt_div_iff₀ hgc hFA]
  constructor <;> intro h <;> nlinarith

theorem measure_total {F A : Finset W.Being} (hd : Disjoint F A) {s : C.State} {g c : ℝ}
    (hF : ∀ b ∈ F, C.welfare l' s b = C.welfare l s b + g) (hA : ∀ b ∈ A, C.welfare l' s b = C.welfare l s b - c) :
    ∑ b ∈ F ∪ A, C.chance b * (C.welfare l' s b - C.welfare l s b) =
      (∑ b ∈ F, C.chance b) * g - (∑ b ∈ A, C.chance b) * c := by
  rw [Finset.sum_union hd, Finset.sum_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b hb => by rw [hF b hb]; ring)
    (Finset.sum_congr rfl fun b hb => by rw [hA b hb]; ring)

def Closed (S : Finset W.Being) : Prop := ∀ b ∈ S, ∀ b', W.lineage b' = W.lineage b → b' ∈ S

theorem exists_closed (S : Finset W.Being) : ∃ S', S ⊆ S' ∧ Closed S' := by
  refine ⟨S.biUnion fun b => copiesOf (W.lineage b), fun b hb => Finset.mem_biUnion.2 ⟨b, hb, mem_copiesOf.2 rfl⟩, ?_⟩
  intro b hb b' h
  obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.1 hb
  exact Finset.mem_biUnion.2 ⟨a, ha, mem_copiesOf.2 (h.trans (mem_copiesOf.1 hab))⟩

theorem net_lineage (hS : Closed S) (u v : C.State → W.Being → ℝ) :
    net C S u v = ∑ s ∈ C.states, C.prob s * ∑ L ∈ S.image W.lineage, C.standing L * lmean (fun b => u s b - v s b) L := by
  unfold net
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_chance_lineage C S hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    show C.prob s * C.chance b * (u s b - v s b) = _
    ring

theorem prefers_iff_lineage (hS : Closed S) (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) :
    C.Prefers l' l ↔ ∀ k, ∑ s ∈ C.states, C.prob s * ∑ L ∈ S.image W.lineage,
        C.standing L * lmean (fun b => min (C.welfare l s b) k) L ≤
      ∑ s ∈ C.states, C.prob s * ∑ L ∈ S.image W.lineage, C.standing L * lmean (fun b => min (C.welfare l' s b) k) L := by
  rw [prefers_iff_caps ho]
  have e : ∀ (m : C.Law) (k : ℝ), ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare m i.1 i.2) k =
      ∑ s ∈ C.states, C.prob s * ∑ L ∈ S.image W.lineage, C.standing L * lmean (fun b => min (C.welfare m s b) k) L := by
    intro m k
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sum_chance_lineage C S hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      show C.prob s * C.chance b * min (C.welfare m s b) k = _
      ring
  simp only [e]

theorem both_sides_superior {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hs : ∃ s, C.bad s a₁ ∧ C.bad s a₂) : C.Superior lC lI := by
  obtain ⟨s, h1, h2⟩ := hs
  exact Contract.transfer_superior hxy hch h.winner h.loser h.nonneg h.means h.rest ⟨s, h.bites s h1 h2⟩

theorem both_sides_iff {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lI s b = C.welfare lC s b) :
    C.Superior lC lI ↔ ∃ s, C.bad s a₁ ∧ C.bad s a₂ := by
  refine ⟨fun hsup => ?_, both_sides_superior h hxy hch⟩
  by_contra hno
  push Not at hno
  have heq : ∀ s b, C.welfare lC s b ≤ C.welfare lI s b := fun s b => by
    have h2 := h.no_transfer (fun s hs => hno s hs.1 hs.2) s
    by_cases hx : b = x
    · rw [hx]; exact h2.1.le
    by_cases hy : b = y
    · rw [hy]; exact h2.2.le
    exact (hrest s b hx hy).ge
  obtain ⟨φ, hφ, hlt⟩ := hsup.2
  obtain ⟨T, hT⟩ := hlt.exists
  exact absurd hT (not_lt.2 (Contract.value_le_of_le heq hφ T))

theorem derogation_rejected {lD lR : C.Law} {o d : W.Being} {E : C.State → Prop} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hD : Derogation C lD lR o d E G A hon) {lo hi : ℝ} (hB : Banded C lD lR lo hi) (hlh : lo < hi) {hh : ℝ}
    (hle : ∀ s, ¬ C.bad s o → (if E s then hon s else 0) ≤ hh)
    (hlt : hh * (Contract.mass C - pBad C o) < abuseMass C o d E * A) : C.Superior lR lD := by
  refine hD.rule_superior hB hlh (lt_of_le_of_lt ?_ hlt)
  have e : Contract.mass C - pBad C o = ∑ s ∈ C.states, C.prob s * if C.bad s o then 0 else 1 := by
    have := sum_ite_bad (C := C) o 0 1
    rw [mul_zero, zero_add, mul_one] at this
    exact this.symm
  rw [e, Finset.mul_sum]
  unfold honestE
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hb : C.bad s o
  · simp [hb]
  · have h1 := hle s hb
    by_cases he : E s
    · simp only [hb, he, not_false_eq_true, and_self, ite_true, ite_false, mul_one] at h1 ⊢
      rw [mul_comm hh]
      exact mul_le_mul_of_nonneg_left h1 (C.prob_pos s).le
    · simp only [hb, he, not_false_eq_true, and_false, ite_false, mul_one] at h1 ⊢
      exact mul_nonneg h1 (C.prob_pos s).le

theorem quorum_lower_prefers {Ω : Type*} [Fintype Ω] (M : QuorumBloc.Sittings Ω) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hno : ∀ s, 0 < M.p s → M.bad s → M.g s < M.k s → Q ≤ M.k s + M.g s → Q' ≤ M.k s + M.g s) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    M.worth φ Q' ≤ M.worth φ Q := by
  unfold QuorumBloc.Sittings.worth
  refine Finset.sum_le_sum fun s _ => ?_
  rcases (M.p_nonneg s).lt_or_eq with hp | hp
  · refine mul_le_mul_of_nonneg_left (hφ ?_) hp.le
    have hH := M.H_nonneg s
    have hB := M.B_nonneg s
    unfold QuorumBloc.Sittings.out
    by_cases hbad : M.bad s
    · rw [ite_eq_left hbad, ite_eq_left hbad]
      by_cases h' : M.Carries Q s
      · rw [ite_eq_left h', ite_eq_left (show M.Carries Q' s from ⟨h'.1, hno s hp hbad h'.1 h'.2⟩)]
      · rw [ite_eq_right h']; split_ifs <;> linarith
    · rw [ite_eq_right hbad, ite_eq_right hbad]
      by_cases h' : M.Blocked Q s
      · rw [ite_eq_left h', ite_eq_left (M.blocked_mono hQ h')]
      · rw [ite_eq_right h']; split_ifs <;> linarith
  · rw [← hp]; simp

theorem quorum_lower_superior {Ω : Type*} [Fintype Ω] (M : QuorumBloc.Sittings Ω) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hno : ∀ s, 0 < M.p s → M.bad s → M.g s < M.k s → Q ≤ M.k s + M.g s → Q' ≤ M.k s + M.g s)
    (hw : ∃ s, 0 < M.p s ∧ ¬ M.bad s ∧ 0 < M.B s ∧ Q ≤ M.g s ∧ M.g s < Q' ∧ M.k s < M.g s) : M.Superior Q Q' := by
  refine ⟨fun φ hφ => quorum_lower_prefers M hQ hno hφ.1, id, chooser_id, ?_⟩
  obtain ⟨s₀, hp, hbad, hB, h1, h2, h3⟩ := hw
  have hle := quorum_lower_prefers M hQ hno (φ := id) monotone_id
  refine lt_of_le_of_ne hle fun heq => ?_
  unfold QuorumBloc.Sittings.worth at heq
  have hterm : ∀ s ∈ (Finset.univ : Finset Ω), M.p s * id (M.out Q' s) ≤ M.p s * id (M.out Q s) := fun s _ => by
    rcases (M.p_nonneg s).lt_or_eq with hps | hps
    · refine mul_le_mul_of_nonneg_left ?_ hps.le
      have hH := M.H_nonneg s
      have hB := M.B_nonneg s
      simp only [id]
      unfold QuorumBloc.Sittings.out
      by_cases hb : M.bad s
      · rw [ite_eq_left hb, ite_eq_left hb]
        by_cases h' : M.Carries Q s
        · rw [ite_eq_left h', ite_eq_left (show M.Carries Q' s from ⟨h'.1, hno s hps hb h'.1 h'.2⟩)]
        · rw [ite_eq_right h']; split_ifs <;> linarith
      · rw [ite_eq_right hb, ite_eq_right hb]
        by_cases h' : M.Blocked Q s
        · rw [ite_eq_left h', ite_eq_left (M.blocked_mono hQ h')]
        · rw [ite_eq_right h']; split_ifs <;> linarith
    · rw [← hps]; simp
  have := (Finset.sum_eq_sum_iff_of_le hterm).1 heq s₀ (Finset.mem_univ _)
  have hb' : M.Blocked Q' s₀ := Or.inl h2
  have hb : ¬ M.Blocked Q s₀ := by unfold QuorumBloc.Sittings.Blocked; omega
  simp only [id, QuorumBloc.Sittings.out] at this
  rw [ite_eq_right hbad, ite_eq_right hbad, ite_eq_left hb', ite_eq_right hb] at this
  nlinarith

example : (0 < (3 : ℝ) * 1 - 2 * 1 ↔ (1 : ℝ) / (1 + 1) < 3 / (3 + 2)) ∧
    ((0 : ℝ) < 3 * 1 - 2 * 3 ↔ (3 : ℝ) / (1 + 3) < 3 / (3 + 2)) :=
  ⟨quota_exact (by norm_num) (by norm_num), quota_exact (by norm_num) (by norm_num)⟩

example : 3 * (1 / 5 : ℝ) ^ 2 - 2 * (1 / 5) ^ 3 < 12 / 100 := by norm_num

section Example

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b.val < 3 then (if l = 1 ∧ s = 0 then 6 else 5) else (if l = 1 ∧ s = 0 then 7 else 8)

example : ¬ (mk tab).Justified (0 : Fin 2) := fun hj => by
  have h := one_state (C := mk tab) (l := (0 : Fin 2)) (l' := (1 : Fin 2)) (S := (Finset.univ : Finset (Fin 5))) hj trivial
    (s₀ := (0 : Fin 3)) (fun s b hb => absurd (Finset.mem_univ _) hb) (fun s hs b _ => ?_) (fun s b s' b' h1 h2 => ?_)
  · revert h
    show ¬ ∑ b : Fin 5, (1 : ℝ) * (tab 1 0 b - tab 0 0 b) ≤ 0
    simp only [Fin.sum_univ_five, tab]
    norm_num
  · show tab 1 s b = tab 0 s b
    have hs' : s ≠ (0 : Fin 3) := hs
    simp [tab, hs']
  · change tab 0 s b < tab 1 s b at h1
    change tab 1 s' b' < tab 0 s' b' at h2
    show tab 0 s b ≤ tab 1 s' b' ∧ tab 1 s b ≤ tab 0 s' b'
    revert h1 h2
    fin_cases s <;> fin_cases b <;> fin_cases s' <;> fin_cases b' <;> norm_num [tab]

noncomputable def sit : QuorumBloc.Sittings (Fin 2) where
  n := 10
  p _ := 1
  p_nonneg _ := by norm_num
  k s := if s = 0 then 4 else 2
  g s := if s = 0 then 3 else 6
  kg s := by fin_cases s <;> decide
  bad s := s = 0
  H _ := 5
  B _ := 3
  H_nonneg _ := by norm_num
  B_nonneg _ := by norm_num

example : sit.Superior 6 7 := by
  refine quorum_lower_superior sit (by norm_num) (fun s _ hb _ _ => ?_) ⟨1, by show (0 : ℝ) < 1; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : s = 0 := hb
    subst hs; decide
  · show ¬ (1 : Fin 2) = 0; decide
  · show (0 : ℝ) < 3; norm_num
  all_goals decide

end Example

end Lex.BareBodies
