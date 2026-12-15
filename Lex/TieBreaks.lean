import Lex.MinCascade
import Lex.ChoicesSettled
import Lex.ProcedureContract

open Filter

namespace Lex.TieBreaks

open Contract MinCascade

section Generic

variable {α : Type*}

theorem dom_irrefl (Ps : List (α → Prop)) (a : α) : ¬ Dom Ps a a :=
  fun ⟨_, _, _, h1, h2⟩ => h2 h1

theorem dom_asymm {Ps : List (α → Prop)} {a b : α} (h : Dom Ps a b) : ¬ Dom Ps b a := by
  rintro ⟨h', -⟩
  obtain ⟨-, P, hP, hb, ha⟩ := h
  exact ha (h' P hP hb)

theorem undom_pair_both {Ps : List (α → Prop)} {a b : α} (h1 : ¬ Dom Ps a b) (h2 : ¬ Dom Ps b a) :
    undom Ps {a, b} = {a, b} := by
  refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, fun y hy hd => ?_⟩
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact dom_irrefl Ps _ hd
    · rw [Set.mem_singleton_iff.1 hy] at hd; exact h1 hd
  · rw [Set.mem_singleton_iff.1 hx] at hd
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact h2 hd
    · rw [Set.mem_singleton_iff.1 hy] at hd; exact dom_irrefl Ps _ hd

theorem undom_pair_left {Ps : List (α → Prop)} {a b : α} (h : Dom Ps b a) : undom Ps {a, b} = {a} := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    rcases Set.mem_insert_iff.1 hx with rfl | hx
    · exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff.1 hx] at hd
      exact absurd h (hd a (Set.mem_insert _ _))
  · intro hx
    rw [Set.mem_singleton_iff.1 hx]
    refine ⟨Set.mem_insert _ _, fun y hy hd => ?_⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact dom_irrefl Ps _ hd
    · rw [Set.mem_singleton_iff.1 hy] at hd; exact dom_asymm h hd

theorem dom_of_single {Ps : List (α → Prop)} {P : α → Prop} (hP : P ∈ Ps) {a b : α} (hb : P b) (ha : ¬ P a)
    (hmono : ∀ Q ∈ Ps, Q a → Q b) : Dom Ps a b :=
  ⟨hmono, P, hP, hb, ha⟩

theorem not_dom_of_conflict {Ps : List (α → Prop)} {Q : α → Prop} (hQ : Q ∈ Ps) {a b : α} (ha : Q a) (hb : ¬ Q b) :
    ¬ Dom Ps a b :=
  fun h => hb (h.1 Q hQ ha)

theorem undom_pair_tied {Ps : List (α → Prop)} {a b : α} (h : ∀ P ∈ Ps, (P a ↔ P b)) : undom Ps {a, b} = {a, b} :=
  undom_pair_both (fun ⟨_, P, hP, hb, ha⟩ => ha ((h P hP).2 hb)) fun ⟨_, P, hP, ha, hb⟩ => hb ((h P hP).1 ha)

end Generic

variable {W : World} {C : Contract W}

variable (C) in

def Rights (l : C.Law) : Prop := EqualRightsAmong C (Alike C l) l

variable (C) in

def tests (I : Institutions C) (t : ℝ) : List (C.Law → Prop) :=
  [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, CheckedWorth C I.holder I.toControl, Rights C,
    Floor C t]

theorem rights_of_unalike {l : C.Law}
    (h : ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r) ∨ C.chance b ≠ C.chance b') :
    Rights C l := by
  intro r b b' hb hb' ha
  obtain ⟨hc, -⟩ := ha
  rcases h r b b' hb hb' with h | h
  · exact h
  · exact absurd hc h

theorem rights_const_of_unalike {l l' : C.Law}
    (h : ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r) ∨ C.chance b ≠ C.chance b')
    (h' : ∀ r b b', W.capable b r → W.capable b' r → (C.holds l' b r ↔ C.holds l' b' r) ∨ C.chance b ≠ C.chance b') :
    Rights C l ↔ Rights C l' :=
  iff_of_true (rights_of_unalike h) (rights_of_unalike h')

theorem not_premiseAmong_of_fails {l : C.Law} (hl : C.Justified l) (h : ¬ Rights C l) :
    ¬ EqualRights.PremiseAmong C (Alike C l) :=
  fun hp => h (EqualRights.equalRightsAmong hl hp)

theorem undom_drop_rights (hp : ∀ l, EqualRights.PremiseAmong C (Alike C l)) (Ps : List (C.Law → Prop))
    {S : Set C.Law} (hS : ∀ l ∈ S, C.Justified l) : undom (Rights C :: Ps) S = undom Ps S :=
  undom_cons_const _ _ fun a ha b hb =>
    iff_of_true (EqualRights.equalRightsAmong (hS a ha) (hp a)) (EqualRights.equalRightsAmong (hS b hb) (hp b))

theorem undom_tests_reduced (I : Institutions C) (t : ℝ) (hp : ∀ l, EqualRights.PremiseAmong C (Alike C l))
    {S : Set C.Law} (hS : ∀ l ∈ S, C.Justified l) :
    undom (tests C I t) S = undom [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, Floor C t] S := by
  have e : undom (tests C I t) S =
      undom (CheckedWorth C I.holder I.toControl :: Rights C ::
        [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, Floor C t]) S :=
    undom_congr (fun P => by simp only [tests, List.mem_cons, List.not_mem_nil, or_false]; tauto) S
  rw [e, undom_cons_const (CheckedWorth C I.holder I.toControl)
    (Rights C :: [VeiledProtects C, WeighedFreedomStrict C I.competent I.lift, Floor C t]) fun a ha b hb =>
    iff_of_true (justified_checkedWorth (hS a ha)) (justified_checkedWorth (hS b hb))]
  exact undom_drop_rights hp _ hS

theorem rights_single (I : Institutions C) (t : ℝ) {a b : C.Law} (ha : Rights C a) (hb : ¬ Rights C b)
    (hrest : ∀ P ∈ tests C I t, P b → P a) : undom (tests C I t) {a, b} = {a} :=
  undom_pair_left (dom_of_single (by simp [tests]) ha hb hrest)

theorem freedom_row_single (I : Institutions C) (t : ℝ) {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lK b x) (hl : I.lift lK b x = lF) (hf : lF ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) (hF : WeighedFreedomStrict C I.competent I.lift lF)
    (hmono : ∀ Q ∈ tests C I t, Q lK → Q lF) : undom (tests C I t) {lK, lF} = {lF} := by
  rw [Set.pair_comm]
  exact undom_pair_left (dom_of_single (by simp [tests]) hF
    (ChoicesSettled.weighing_fails (compt := I.competent) hx hl hf hu) hmono)

theorem freedom_row_conflict (I : Institutions C) (t : ℝ) {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lK b x) (hl : I.lift lK b x = lF) (hf : lF ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) (hF : WeighedFreedomStrict C I.competent I.lift lF)
    {Q : C.Law → Prop} (hQ : Q ∈ tests C I t) (hQK : Q lK) (hQF : ¬ Q lF) :
    undom (tests C I t) {lK, lF} = {lK, lF} :=
  undom_pair_both (not_dom_of_conflict hQ hQK hQF)
    (not_dom_of_conflict (by simp [tests]) hF (ChoicesSettled.weighing_fails (compt := I.competent) hx hl hf hu))

theorem not_veiledProtects_of_suffering {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b) (hlt : ∃ s b, C.suffering l' s b < C.suffering l s b)
    (hnc : ¬ ConsentExcused C l l') : ¬ VeiledProtects C l := by
  intro h
  refine hnc (h l' hl' ?_)
  refine superiorP_of_le (fun s b => ?_) ?_
  · simp only [negS]; linarith [hle s b]
  · obtain ⟨s, b, hb⟩ := hlt
    exact ⟨s, b, by simp only [negS]; linarith⟩

theorem cap_conflict (I : Institutions C) (t : ℝ) {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lK b x) (hl : I.lift lK b x = lF) (hf : lF ∈ C.feasible) (hKf : lK ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) (hF : WeighedFreedomStrict C I.competent I.lift lF)
    (hK : VeiledProtects C lK) (hle : ∀ s c, C.suffering lK s c ≤ C.suffering lF s c)
    (hlt : ∃ s c, C.suffering lK s c < C.suffering lF s c) (hnc : ¬ ConsentExcused C lF lK) :
    undom (tests C I t) {lK, lF} = {lK, lF} :=
  freedom_row_conflict I t hx hl hf hu hF (Q := VeiledProtects C) (by simp [tests]) hK
    (not_veiledProtects_of_suffering hKf hle hlt hnc)

theorem cap_conflict_floor (I : Institutions C) (t : ℝ) {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lK b x) (hl : I.lift lK b x = lF) (hf : lF ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) (hF : WeighedFreedomStrict C I.competent I.lift lF)
    (hK : Floor C t lK) (hFl : ¬ Floor C t lF) : undom (tests C I t) {lK, lF} = {lK, lF} :=
  freedom_row_conflict I t hx hl hf hu hF (Q := Floor C t) (by simp [tests]) hK hFl

theorem tied_row (I : Institutions C) (t : ℝ) {a b : C.Law} (h : ∀ P ∈ tests C I t, (P a ↔ P b)) :
    undom (tests C I t) {a, b} = {a, b} :=
  undom_pair_tied h

theorem quota_prefers_iff {sx sy Gx Gy : ℝ} (hx : 0 < Gx) (hy : 0 < Gy) (hs : 0 < sx + sy) :
    0 ≤ sy * Gy - sx * Gx ↔ Gx / (Gx + Gy) ≤ sy / (sx + sy) := by
  rw [div_le_div_iff₀ (by linarith) hs]
  constructor <;> intro h <;> nlinarith

theorem quota_eq_half_iff {Gx Gy : ℝ} (hx : 0 < Gx) (hy : 0 < Gy) : Gx / (Gx + Gy) = 1 / 2 ↔ Gx = Gy := by
  rw [div_eq_iff (by linarith)]
  constructor <;> intro h <;> linarith

section Draw

open ProcedureContract

variable {Ω V Λ Pf : Type*} [Fintype Ω] [Fintype V] [Fintype Pf] [DecidableEq Pf]
variable {μ : Ω → ℝ} {w : V → ℝ} {u : Ω → V → Λ → ℝ} {ballot : Ω → Pf} {rank : Pf → V → Λ → Fin 2}

noncomputable def drawVal (μ : Ω → ℝ) (w : V → ℝ) (u : Ω → V → Λ → ℝ) (ballot : Ω → Pf) (φ : ℝ → ℝ) (q : ℝ)
    (P Q : Pf → Λ) : ℝ :=
  (1 - q) * pval μ w u ballot φ P + q * pval μ w u ballot φ Q

theorem draw_rejected [Nonempty V] (hμ : ∀ ω, 0 ≤ μ ω) (hS : Sincere u ballot rank)
    (hbij : ∀ p v, Function.Bijective (rank p v))
    (hEX : ∀ φ, Chooser φ → ∃ c, Exch μ u ballot rank φ c ∧ Neutral c) (P : Pf → Λ) {p : Pf}
    (hp : 0 < mass μ ballot p) {y : Λ} (hy : stand w rank p y < stand w rank p (P p)) {q : ℝ} (hq : 0 < q) :
    (∀ φ, Chooser φ → drawVal μ w u ballot φ q P (Function.update P p y) ≤ pval μ w u ballot φ P) ∧
      drawVal μ w u ballot id q P (Function.update P p y) < pval μ w u ballot id P := by
  constructor
  · intro φ hφ
    obtain ⟨c, hc, hN⟩ := hEX φ hφ
    have h1 := pval_update (w := w) hc P p y
    rw [gap_neutral hN] at h1
    have h2 := premium_nonneg hμ hS hbij hφ.1 hc hN p (P p)
    have h3 : pval μ w u ballot φ (Function.update P p y) - pval μ w u ballot φ P ≤ 0 := by
      rw [h1]; nlinarith
    unfold drawVal
    nlinarith
  · obtain ⟨c, hc, hN⟩ := hEX id chooser_id
    have h1 := pval_update (w := w) hc P p y
    rw [gap_neutral hN] at h1
    have h2 := premium_pos hμ hS hbij strictMono_id hc hN hp (P p)
    have h3 : pval μ w u ballot id (Function.update P p y) - pval μ w u ballot id P < 0 := by
      rw [h1]; nlinarith
    unfold drawVal
    nlinarith

theorem draw_free_at_tie (P : Pf → Λ) (p : Pf) {y : Λ} (hy : stand w rank p y = stand w rank p (P p)) {φ : ℝ → ℝ}
    {c : Pf → Λ → Fin 2 → ℝ} (hc : Exch μ u ballot rank φ c) (hN : Neutral c) (q : ℝ) :
    drawVal μ w u ballot φ q P (Function.update P p y) = pval μ w u ballot φ P := by
  have h1 := pval_update (w := w) hc P p y
  rw [gap_neutral hN, hy, sub_self, mul_zero] at h1
  unfold drawVal
  have : pval μ w u ballot φ (Function.update P p y) = pval μ w u ballot φ P := by linarith
  rw [this]; ring

end Draw

end Lex.TieBreaks
