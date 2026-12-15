import Lex.International
import Lex.Worlds
import Lex.Cyberspace
import Lex.GlobalGoods
import Lex.Bridges
import Lex.Population

open Finset Filter

namespace Lex.IntlGaps

open Contract

section Affected

variable {W : World} {C : Contract W}

structure TaskVariants (C : Contract W) where
  differ : C.Task → C.Law → C.Law → Prop

def affectedW (V : TaskVariants C) (t : C.Task) : Set W.Being :=
  {b | ∃ l ∈ C.feasible, ∃ l' ∈ C.feasible, V.differ t l l' ∧ ∃ s, C.welfare l s b ≠ C.welfare l' s b}

theorem not_affectedW_iff (V : TaskVariants C) (t : C.Task) (b : W.Being) :
    b ∉ affectedW V t ↔
      ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s, C.welfare l s b = C.welfare l' s b := by
  simp only [affectedW, Set.mem_ofPred_eq, not_exists, not_and, ne_eq, not_not]

theorem mover_affectedW (V : TaskVariants C) {t : C.Task} {lR lF : C.Law} (hR : lR ∈ C.feasible)
    (hF : lF ∈ C.feasible) (hd : V.differ t lR lF) {m : W.Being} {s : C.State}
    (hbind : C.welfare lR s m < C.welfare lF s m) : m ∈ affectedW V t :=
  ⟨lR, hR, lF, hF, hd, s, hbind.ne⟩

theorem colonist_not_affectedW (V : TaskVariants C) {t : C.Task} {b : W.Being}
    (h : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s,
      C.share l s b = C.share l' s b ∧ C.suffering l s b = C.suffering l' s b ∧
      C.env l s (W.place b) 0 = C.env l' s (W.place b) 0 ∧
      ∀ n, C.use l s (W.place b) n = C.use l' s (W.place b) n) : b ∉ affectedW V t := by
  rw [not_affectedW_iff]
  intro l hl l' hl' hd s
  obtain ⟨h1, h2, h3, h4⟩ := h l hl l' hl' hd s
  exact International.colonist_unaffected h1 h2 h3 h4

theorem affectedW_sub_place (V : TaskVariants C) {t : C.Task} {p : Place}
    (hsh : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s b, W.place b ≠ p →
      C.share l s b = C.share l' s b ∧ C.suffering l s b = C.suffering l' s b)
    (henv : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s q, q ≠ p →
      C.env l s q 0 = C.env l' s q 0 ∧ ∀ n, C.use l s q n = C.use l' s q n) :
    affectedW V t ⊆ {b | W.place b = p} := by
  intro b hb
  by_contra hp
  refine colonist_not_affectedW V (fun l hl l' hl' hd s => ?_) hb
  obtain ⟨h1, h2⟩ := hsh l hl l' hl' hd s b hp
  obtain ⟨h3, h4⟩ := henv l hl l' hl' hd s (W.place b) hp
  exact ⟨h1, h2, h3, h4⟩

def Covers (V : TaskVariants C) : Prop := ∀ t, affectedW V t ⊆ C.affected t

def OnlyWelfare (V : TaskVariants C) : Prop := ∀ t, C.affected t ⊆ affectedW V t

theorem movers_in_scope (V : TaskVariants C) (hV : Covers V) (Lv : Levels C) {l : C.Law}
    (hP4 : C.SubsidiaryCapable Lv.move Lv.can l) {t : C.Task} {M : Set W.Being}
    (hM : ∀ m ∈ M, ∃ lR ∈ C.feasible, ∃ lF ∈ C.feasible, V.differ t lR lF ∧
      ∃ s, C.welfare lR s m < C.welfare lF s m) :
    M ⊆ C.scope (C.assigned l t) := by
  refine International.planetary_of_global_v2 Lv hP4 (fun m hm => hV t ?_)
  obtain ⟨lR, hR, lF, hF, hd, s, hs⟩ := hM m hm
  exact mover_affectedW V hR hF hd hs

theorem colony_task_reached (V : TaskVariants C) (hV : OnlyWelfare V) {terr : C.Level → Set Place}
    (hT : International.Territorial C terr) {t : C.Task} {p : Place}
    (hsh : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s b, W.place b ≠ p →
      C.share l s b = C.share l' s b ∧ C.suffering l s b = C.suffering l' s b)
    (henv : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, V.differ t l l' → ∀ s q, q ≠ p →
      C.env l s q 0 = C.env l' s q 0 ∧ ∀ n, C.use l s q n = C.use l' s q n)
    {j : C.Level} (hj : p ∈ terr j) : C.affected t ⊆ C.scope j := by
  intro b hb
  have hp : W.place b = p := affectedW_sub_place V hsh henv (hV t hb)
  rw [hT.scope_eq, hp]
  exact hj

def withAffectedW (C : Contract W) (V : TaskVariants C) : Contract W :=
  { C with
    affected := affectedW V
    able := fun j t => C.able j t ∧ affectedW V t ⊆ C.scope j
    able_scope := fun _ _ h => h.2 }

theorem withAffectedW_affected (V : TaskVariants C) (t : C.Task) :
    (withAffectedW C V).affected t = affectedW V t := rfl

theorem withAffectedW_justified_iff (V : TaskVariants C) (l : C.Law) :
    (withAffectedW C V).Justified l ↔ C.Justified l := Iff.rfl

def TaskVariants.lift (V : TaskVariants C) : TaskVariants (withAffectedW C V) := ⟨V.differ⟩

theorem withAffectedW_covers (V : TaskVariants C) : Covers V.lift := fun _ => subset_rfl

theorem withAffectedW_onlyWelfare (V : TaskVariants C) : OnlyWelfare V.lift := fun _ => subset_rfl

end Affected

section Misattribution

theorem spread_le {ι : Type*} {φ : ℝ → ℝ} (hφ : Chooser φ) {P : Finset ι} {y : ι → ℝ} {x L : ℝ}
    (hn : 0 < P.card) (hL : 0 ≤ L) (hy : ∀ i ∈ P, x + L ≤ y i) :
    ∑ i ∈ P, (φ (y i) - φ (y i - L / P.card)) ≤ φ (x + L) - φ x := by
  have hnpos : (0 : ℝ) < P.card := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ P.card := Nat.one_le_cast.2 hn
  have hLn : L / P.card ≤ L := div_le_self hL hn1
  have hLn0 : 0 ≤ L / P.card := div_nonneg hL hnpos.le
  have key : ∀ i ∈ P, (φ (y i) - φ (y i - L / P.card)) * L ≤ (φ (x + L) - φ x) * (L / P.card) := by
    intro i hi
    have h := Chooser.secant_le' hφ (x₁ := x) (y₁ := x + L) (x₂ := y i - L / P.card) (y₂ := y i) (by linarith)
      (by linarith) (by linarith [hy i hi]) (by linarith [hy i hi])
    have e1 : x + L - x = L := by ring
    have e2 : y i - (y i - L / P.card) = L / P.card := by ring
    rwa [e1, e2] at h
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hs
  rcases hL.eq_or_lt with h0 | hLpos
  · subst h0; simp
  · have e : (P.card : ℝ) * ((φ (x + L) - φ x) * (L / P.card)) = (φ (x + L) - φ x) * L := by
      field_simp
    exact le_of_mul_le_mul_right (hs.trans_eq e) hLpos

variable {W : World} {C : Contract W}

theorem prefers_of_groupState {G : Finset W.Being} {l l' : C.Law}
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hle : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤
      ∑ b ∈ G, C.chance b * φ (C.welfare l' s b)) : C.Prefers l' l := by
  have hsub : ∀ T, G.sup W.gen ≤ T → G ⊆ W.upto T := fun T hT b hb =>
    W.mem_upto.2 ((Finset.le_sup (f := W.gen) hb).trans hT)
  refine Filter.eventually_atTop.2 ⟨G.sup W.gen, fun T hT φ hφ => ?_⟩
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  have hd := Contract.state_compare (hsub T hT) (l := l) (l' := l') s φ (hout s)
  nlinarith [mul_le_mul_of_nonneg_left (hle φ hφ s) (C.prob_pos s).le]

structure Misattributed (C : Contract W) (lN lC : C.Law) (v : W.Being) (P : Finset W.Being) (L : C.State → ℝ) :
    Prop where
  v_not : v ∉ P
  payers : 0 < P.card
  loss_nonneg : ∀ s, 0 ≤ L s
  victim : ∀ s, C.welfare lC s v = C.welfare lN s v + L s
  payer : ∀ s, ∀ b ∈ P, C.welfare lC s b = C.welfare lN s b - L s / P.card
  others : ∀ s b, b ≠ v → b ∉ P → C.welfare lC s b = C.welfare lN s b
  no_overshoot : ∀ s, ∀ b ∈ P, C.welfare lN s v + L s ≤ C.welfare lN s b

open Classical in

theorem Misattributed.state_le {lN lC : C.Law} {v : W.Being} {P : Finset W.Being} {L : C.State → ℝ}
    (h : Misattributed C lN lC v P L) {w0 : ℝ} (hw0 : 0 < w0) (hch : ∀ b ∈ insert v P, C.chance b = w0)
    {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State) :
    ∑ b ∈ insert v P, C.chance b * φ (C.welfare lN s b) ≤ ∑ b ∈ insert v P, C.chance b * φ (C.welfare lC s b) := by
  have eN : ∑ b ∈ P, C.chance b * φ (C.welfare lN s b) = ∑ b ∈ P, w0 * φ (C.welfare lN s b) :=
    Finset.sum_congr rfl fun b hb => by rw [hch b (Finset.mem_insert_of_mem hb)]
  have eC : ∑ b ∈ P, C.chance b * φ (C.welfare lC s b) =
      ∑ b ∈ P, w0 * φ (C.welfare lN s b - L s / P.card) :=
    Finset.sum_congr rfl fun b hb => by rw [hch b (Finset.mem_insert_of_mem hb), h.payer s b hb]
  rw [Finset.sum_insert h.v_not, Finset.sum_insert h.v_not, hch v (Finset.mem_insert_self v P), eN, eC,
    h.victim s]
  have k := spread_le hφ (P := P) (y := fun b => C.welfare lN s b) (x := C.welfare lN s v) (L := L s)
    h.payers (h.loss_nonneg s) (h.no_overshoot s)
  have e : ∑ b ∈ P, w0 * φ (C.welfare lN s b) - ∑ b ∈ P, w0 * φ (C.welfare lN s b - L s / P.card) =
      w0 * ∑ b ∈ P, (φ (C.welfare lN s b) - φ (C.welfare lN s b - L s / P.card)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  nlinarith [mul_le_mul_of_nonneg_left k hw0.le]

open Classical in

theorem Misattributed.prefers {lN lC : C.Law} {v : W.Being} {P : Finset W.Being} {L : C.State → ℝ}
    (h : Misattributed C lN lC v P L) {w0 : ℝ} (hw0 : 0 < w0) (hch : ∀ b ∈ insert v P, C.chance b = w0) :
    C.Prefers lC lN := by
  refine prefers_of_groupState (G := insert v P) (fun s b hb => ?_) fun φ hφ s => h.state_le hw0 hch hφ s
  simp only [Finset.mem_insert, not_or] at hb
  exact h.others s b hb.1 hb.2

open Classical in

theorem Misattributed.superior {lN lC : C.Law} {v : W.Being} {P : Finset W.Being} {L : C.State → ℝ}
    (h : Misattributed C lN lC v P L) {w0 : ℝ} (hw0 : 0 < w0) (hch : ∀ b ∈ insert v P, C.chance b = w0)
    {s₀ : C.State} (hL : 0 < L s₀)
    (hrest : ∀ b ∈ P, C.welfare lN s₀ v + L s₀ ≤ C.welfare lN s₀ b - L s₀ / P.card) :
    C.Superior lC lN := by
  refine superior_of_groupState (G := insert v P) (fun s b hb => ?_)
    (fun φ hφ s => h.state_le hw0 hch hφ s) ⟨fun z => min z (C.welfare lN s₀ v + L s₀), chooser_min _, s₀, ?_⟩
  · simp only [Finset.mem_insert, not_or] at hb
    exact h.others s b hb.1 hb.2
  · show ∑ b ∈ insert v P, C.chance b * min (C.welfare lN s₀ b) (C.welfare lN s₀ v + L s₀) <
      ∑ b ∈ insert v P, C.chance b * min (C.welfare lC s₀ b) (C.welfare lN s₀ v + L s₀)
    rw [Finset.sum_insert h.v_not, Finset.sum_insert h.v_not, h.victim s₀]
    have e : ∀ b ∈ P, C.chance b * min (C.welfare lN s₀ b) (C.welfare lN s₀ v + L s₀) =
        C.chance b * min (C.welfare lC s₀ b) (C.welfare lN s₀ v + L s₀) := by
      intro b hb
      rw [h.payer s₀ b hb, min_eq_right (h.no_overshoot s₀ b hb), min_eq_right (hrest b hb)]
    rw [Finset.sum_congr rfl e, min_self, min_eq_left (by linarith)]
    have := mul_lt_mul_of_pos_left (show C.welfare lN s₀ v < C.welfare lN s₀ v + L s₀ by linarith)
      (C.chance_pos v)
    linarith

theorem liability_aligns {X : Type*} {c p : X → ℝ} {L : ℝ} {xL x₀ : X}
    (hL : ∀ x, c xL + p xL * L ≤ c x + p x * L) :
    (∀ x, c xL + p xL * L ≤ c x + p x * L) ∧ c xL + p xL * L ≤ c x₀ + p x₀ * L ∧
      ((∃ x, c x + p x * L < c x₀ + p x₀ * L) → c xL + p xL * L < c x₀ + p x₀ * L) := by
  refine ⟨hL, hL x₀, fun ⟨x, hx⟩ => lt_of_le_of_lt (hL x) hx⟩

end Misattribution

section FastMover

structure MovingGeo (W : World) where
  Site : Type
  Polity : Type
  hwAt : ℝ → W.Being → Set Site
  terr : Polity → Set Site
  placeOf : Site → Place
  refines : ∀ τ b, ∀ x ∈ hwAt τ b, placeOf x = W.place b

variable {W : World}

def MovingGeo.at (M : MovingGeo W) (τ : ℝ) : Cyberspace.Geography W :=
  ⟨M.Site, M.Polity, M.hwAt τ, M.terr, M.placeOf, M.refines τ⟩

theorem MovingGeo.partition (M : MovingGeo W) {pol : M.Site → M.Polity} (h : ∀ x j, x ∈ M.terr j ↔ pol x = j)
    (τ : ℝ) : (M.at τ).Partition pol := ⟨h⟩

theorem decision_unreached (M : MovingGeo W) {pol : M.Site → M.Polity} (h : ∀ x j, x ∈ M.terr j ↔ pol x = j)
    {k : W.Being} {τ δ : ℝ} {x y : M.Site} (hx : M.hwAt τ k = {x}) (hy : M.hwAt (τ + δ) k = {y})
    (hxy : pol y ≠ pol x) : (∃ x' ∈ M.hwAt τ k, pol x' = pol x) ∧ ¬ (M.at (τ + δ)).Enforceable (pol x) k := by
  refine ⟨⟨x, by rw [hx]; rfl, rfl⟩, fun he => hxy ?_⟩
  exact ((Cyberspace.Geography.enforceable_single_iff (M.partition h (τ + δ)) hy).1 he).symm

theorem no_polity_reaches_every_move (M : MovingGeo W) {pol : M.Site → M.Polity}
    (h : ∀ x j, x ∈ M.terr j ↔ pol x = j) {y₁ y₂ : M.Site} (hd : pol y₁ ≠ pol y₂) (j : M.Polity) :
    ∃ y ∈ ({y₁, y₂} : Set M.Site), ∀ t k, M.hwAt t k = {y} → ¬ (M.at t).Enforceable j k := by
  have key : ∀ y, pol y ≠ j → ∀ t k, M.hwAt t k = {y} → ¬ (M.at t).Enforceable j k := fun y hy t k hk he =>
    hy ((Cyberspace.Geography.enforceable_single_iff (M.partition h t) hk).1 he).symm
  by_cases h1 : pol y₁ = j
  · exact ⟨y₂, Or.inr rfl, key y₂ fun h2 => hd (h1.trans h2.symm)⟩
  · exact ⟨y₁, Or.inl rfl, key y₁ h1⟩

theorem cover_reaches (M : MovingGeo W) {k : W.Being} {t : ℝ} {j : M.Polity} (hne : (M.hwAt t k).Nonempty)
    (hsub : M.hwAt t k ⊆ M.terr j) : (M.at t).Enforceable j k := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, hsub hx⟩

variable {C : Contract W}

theorem hardware_at_decision_rejected (M : MovingGeo W) {pol : M.Site → M.Polity}
    (h : ∀ x j, x ∈ M.terr j ↔ pol x = j) {k t : W.Being} {τ δ : ℝ} {x y : M.Site} (hy : M.hwAt (τ + δ) k = {y})
    (hxy : pol y ≠ pol x) {lU lH : C.Law} {jH : M.Polity} (hreach : (M.at (τ + δ)).Enforceable jH k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU := by
  have hun : ¬ (M.at (τ + δ)).Enforceable (pol x) k := fun he =>
    hxy ((Cyberspace.Geography.enforceable_single_iff (M.partition h (τ + δ)) hy).1 he).symm
  exact (⟨harm, hun, hreach⟩ : Cyberspace.Escape C (M.at (τ + δ)) lU lH (pol x) jH k t).not_justified hf

end FastMover

section Settlement

theorem indivisible_settlement_iff {p cA cB : ℝ} (hA : p < 1 + cA) (hB : 0 < p + cB) :
    (∃ x ∈ ({0, 1} : Set ℝ), p - cA < x ∧ (1 - p) - cB < 1 - x) ↔ (p < cA ∨ 1 < p + cB) := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    rcases hx with rfl | rfl
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨1, Or.inr rfl, by linarith, by linarith⟩

theorem indivisible_no_settlement :
    ¬ ∃ x ∈ ({0, 1} : Set ℝ), (1 / 2 : ℝ) - 1 / 4 < x ∧ (1 - 1 / 2) - 1 / 4 < 1 - x := by
  rw [indivisible_settlement_iff (by norm_num) (by norm_num)]
  norm_num

theorem court_band_iff {p cA cB kA kB : ℝ} :
    (∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p - cA < q - kA ∧ (1 - p) - cB < (1 - q) - kB) ↔
      (p - cA + kA < p + cB - kB ∧ p - cA + kA < 1 ∧ 0 < p + cB - kB) := by
  constructor
  · rintro ⟨q, h0, h1, ha, hb⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    set lo := p - cA + kA
    set hi := p + cB - kB
    have hm : max lo 0 < min hi 1 := by
      rcases le_total lo 0 with a | a <;> rcases le_total hi 1 with b | b
      · rw [max_eq_right a, min_eq_left b]; exact h3
      · rw [max_eq_right a, min_eq_right b]; norm_num
      · rw [max_eq_left a, min_eq_left b]; exact h1
      · rw [max_eq_left a, min_eq_right b]; exact h2
    refine ⟨(max lo 0 + min hi 1) / 2, ?_, ?_, ?_, ?_⟩
    · have := le_max_right lo 0; linarith
    · have := min_le_right hi 1; linarith
    · have := le_max_left lo 0; simp only [lo] at this ⊢; linarith
    · have := min_le_left hi 1; simp only [hi] at this ⊢; linarith

theorem court_exists {p cA cB kA kB : ℝ} (hcost : kA + kB < cA + cB) (h1 : p - cA + kA < 1)
    (h0 : 0 < p + cB - kB) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ p - cA < q - kA ∧ (1 - p) - cB < (1 - q) - kB :=
  court_band_iff.2 ⟨by linarith, h1, h0⟩

theorem bargain_beats_court {q kA kB : ℝ} (hk : 0 < kA + kB) :
    ∃ x, q - kA < x ∧ (1 - q) - kB < 1 - x :=
  ⟨q - kA + (kA + kB) / 2, by linarith, by linarith⟩

theorem court_worth :
    (¬ ∃ x ∈ ({0, 1} : Set ℝ), (1 / 2 : ℝ) - 1 / 4 < x ∧ (1 - 1 / 2) - 1 / 4 < 1 - x) ∧
      (1 / 2 : ℝ) - 1 / 4 < 1 / 2 - 0 ∧ (1 - 1 / 2 : ℝ) - 1 / 4 < (1 - 1 / 2) - 0 :=
  ⟨indivisible_no_settlement, by norm_num, by norm_num⟩

end Settlement

section BorderCoalition

theorem ba_stable_iff {b cD : ℝ} (hbc : b < cD) (k : ℕ) :
    (cD ≤ ((k + 1 : ℕ) : ℝ) * b ∧ GlobalGoods.outsiderPay b cD k ≤ GlobalGoods.memberPay b cD (k + 1)) ↔
      ((k : ℝ) * b < cD ∧ cD ≤ ((k : ℝ) + 1) * b) :=
  GlobalGoods.stable_iff hbc k

theorem ba_large_gain_small {b cD : ℝ} (hbc : b < cD) {k : ℕ}
    (hstable : cD ≤ ((k + 1 : ℕ) : ℝ) * b ∧ GlobalGoods.outsiderPay b cD k ≤ GlobalGoods.memberPay b cD (k + 1)) :
    (((k + 1 : ℕ) : ℝ)) * b - cD < b := by
  obtain ⟨h1, -⟩ := (ba_stable_iff hbc k).1 hstable
  push_cast
  linarith

theorem ba_not_larger {b cD cX : ℝ} (hb : 0 < b) (hcX : 0 ≤ cX) {k k' : ℕ} (hk : (k : ℝ) * b < cD)
    (hk' : cD + cX ≤ ((k' : ℝ) + 1) * b) : k ≤ k' := by
  have : (k : ℝ) * b < ((k' : ℝ) + 1) * b := by linarith
  have h2 : (k : ℝ) < (k' : ℝ) + 1 := lt_of_mul_lt_mul_right this hb.le
  have : (k : ℝ) < ((k' + 1 : ℕ) : ℝ) := by push_cast; exact h2
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

end BorderCoalition

section UnwillingUnable

variable {W : World} {C : Contract W}

open Bridges

open Classical in

theorem Shift.not_prefers_of_low_loser [Nonempty C.State] {l l' : C.Law} (H : Shift C l l') {j : W.Being}
    (hj : j ∈ H.G) (hloss : H.gain j < 0) (hlow : ∀ i ∈ H.G, 0 ≤ H.gain i → H.base j ≤ H.base i) :
    ¬ C.Prefers l l' := by
  intro hp
  have k := (H.thresholds hp).1 (H.base j)
  have hterm : ∀ i ∈ H.G, C.chance i * (min (H.base i + H.gain i) (H.base j) - min (H.base i) (H.base j)) ≤
      if i = j then C.chance j * H.gain j else 0 := by
    intro i hi
    split_ifs with hij
    · subst hij
      rw [min_eq_left (by linarith), min_self]
      ring_nf; exact le_rfl
    · rcases le_or_gt 0 (H.gain i) with hg | hg
      · rw [min_eq_right (by linarith [hlow i hi hg]), min_eq_right (hlow i hi hg), sub_self, mul_zero]
      · have : min (H.base i + H.gain i) (H.base j) - min (H.base i) (H.base j) ≤ 0 :=
          sub_nonpos.2 (min_le_min_right _ (by linarith))
        exact mul_nonpos_of_nonneg_of_nonpos (C.chance_pos i).le this
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_ite_eq' H.G j, ite_eq_left hj] at hsum
  have : C.chance j * H.gain j < 0 := mul_neg_of_pos_of_neg (C.chance_pos j) hloss
  linarith

theorem force_on_host_not_every_chooser [Nonempty C.State] {lF lN : C.Law} (H : Shift C lF lN) {h : W.Being}
    (hh : h ∈ H.G) (harm : H.gain h < 0) (hpoor : ∀ i ∈ H.G, 0 ≤ H.gain i → H.base h ≤ H.base i) :
    ¬ C.Prefers lF lN :=
  Shift.not_prefers_of_low_loser H hh harm hpoor

theorem host_action_preferred {lF lH : C.Law} (hf : lH ∈ C.feasible)
    (hle : ∀ s b, C.welfare lF s b ≤ C.welfare lH s b) (hlt : ∃ s b, C.welfare lF s b < C.welfare lH s b) :
    ¬ C.Justified lF :=
  Contract.not_justified_of_better hf hle hlt

end UnwillingUnable

section Extinction

variable {W : World} {C : Contract W}

open Classical in

theorem extinction_value_sub {z : ℝ} (N : Population.NeverCreated C z) {lK lE : C.Law} {S R : Finset W.Being}
    (hSR : Disjoint S R) (hE : ∀ b ∈ S, ¬ N.created lE b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lK s b = C.welfare lE s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lE =
      ∑ s ∈ C.states, (∑ b ∈ S, C.prob s * C.chance b * (φ (C.welfare lK s b) - φ z) +
        ∑ b ∈ R, C.prob s * C.chance b * (φ (C.welfare lK s b) - φ (C.welfare lE s b))) := by
  refine (RetreatRegion.value_sub_local (fun _ => S ∪ R) hout φ).mono fun T hT => ?_
  rw [hT]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_union hSR]
  congr 1
  exact Finset.sum_congr rfl fun b hb => by rw [N.absent lE s b (hE b hb)]

theorem extinction_rejected {z : ℝ} (N : Population.NeverCreated C z) {lK lE : C.Law} {S : Finset W.Being}
    (hK : lK ∈ C.feasible) (hE : ∀ b ∈ S, ¬ N.created lE b) (hge : ∀ s, ∀ b ∈ S, z ≤ C.welfare lK s b)
    (hgt : ∃ s, ∃ b ∈ S, z < C.welfare lK s b) (hrest : ∀ s b, b ∉ S → C.welfare lE s b ≤ C.welfare lK s b) :
    ¬ C.Justified lE := by
  refine Contract.not_justified_of_better hK (fun s b => ?_) ?_
  · by_cases hb : b ∈ S
    · rw [N.absent lE s b (hE b hb)]; exact hge s b hb
    · exact hrest s b hb
  · obtain ⟨s, b, hb, h⟩ := hgt
    exact ⟨s, b, by rw [N.absent lE s b (hE b hb)]; exact h⟩

end Extinction

namespace Models

open Worlds.Tab3

noncomputable def misW (l : Bool) (_ : Fin 3) (b : Fin 3) : ℝ := if l then -2 else if b = 0 then -4 else -1

theorem misW_nonpos (l : Bool) (s b : Fin 3) : misW l s b ≤ 0 := by
  unfold misW; split_ifs <;> norm_num

noncomputable abbrev misC : Contract (Worlds.humans 3) := mk3 Bool misW misW_nonpos

theorem mis_premise : Misattributed misC false true 0 {1, 2} (fun _ => 2) where
  v_not := by decide
  payers := by decide
  loss_nonneg := fun _ => by norm_num
  victim := fun s => by simp only [misW]; norm_num
  payer := fun s b hb => by
    have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [welfare_mk3, welfare_mk3, hc]
    rcases hb with rfl | rfl <;> norm_num [misW]
  others := fun s b h1 h2 => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
    fin_cases b <;> simp_all
  no_overshoot := fun s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [welfare_mk3, welfare_mk3]
    rcases hb with rfl | rfl <;> norm_num [misW]

open Classical in

theorem mis_superior : misC.Superior true false := by
  refine Misattributed.superior mis_premise one_pos (fun b _ => chance_mk3 b) (s₀ := 0) (by norm_num) ?_
  intro b hb
  have hc : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rw [welfare_mk3, welfare_mk3, hc]
  rcases hb with rfl | rfl <;> norm_num [misW]

end Models

end Lex.IntlGaps
