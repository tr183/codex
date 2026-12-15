import Lex.Transitions

open Finset

namespace Lex.Rectification

open Contract

section Restitution

noncomputable def ruleTotal (vo vh : ℝ) : ℝ := max vo vh

theorem rule_total (vo vh : ℝ) : vo ≤ ruleTotal vo vh ∧ vh ≤ ruleTotal vo vh :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem restitution_wastes {vo vh : ℝ} (h : vo < vh) : vo < ruleTotal vo vh := by
  unfold ruleTotal; rw [max_eq_right h.le]; exact h

theorem compensation_owner_same {φ : ℝ → ℝ} (hφ : Chooser φ) {vo vh o h : ℝ} (hle : vo ≤ vh) :
    φ (o + vo) + φ h ≤ φ (o + vo) + φ (h + (vh - vo)) := by
  have : φ h ≤ φ (h + (vh - vo)) := hφ.1 (by linarith)
  linarith

theorem restitution_window {vo vh : ℕ → ℝ} (ho : Antitone vo) (hh : Monotone vh) {t t' : ℕ} (htt : t' ≤ t)
    (h : vh t ≤ vo t) : vh t' ≤ vo t' :=
  (hh htt).trans (h.trans (ho htt))

theorem supersession {vo vh : ℕ → ℝ} (ho : Antitone vo) (hh : Monotone vh) {t0 : ℕ} (h : vo t0 < vh t0) :
    ∀ t, t0 ≤ t → vo t < vh t :=
  fun _ ht => lt_of_le_of_lt (ho ht) (lt_of_lt_of_le h (hh ht))

end Restitution

section Receivers

theorem need_beats_descent {φ : ℝ → ℝ} (hφ : Chooser φ) {wP wR x : ℝ} (hx : 0 ≤ x) (hPR : wP ≤ wR) :
    φ (wP + x) + φ (wR + x) + φ wP + φ wR ≤ φ (wP + x) + φ wR + φ (wP + x) + φ wR := by
  have := chooser_incr hφ (a := wP) (b := wP + x) (c := wR) (d := wR + x) hPR (by linarith) (by ring)
  linarith

theorem estate_split (c : ℝ) {n : ℕ} (hn : 0 < n) : ∑ _i : Fin n, c / n = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem perHeir_unbounded {c : ℝ} (hc : 0 < c) {b : ℕ} (hb : 2 ≤ b) (M : ℝ) : ∃ g : ℕ, M < c * (b : ℝ) ^ g := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  obtain ⟨g, hg⟩ := pow_unbounded_of_one_lt (M / c) hb1
  refine ⟨g, ?_⟩
  have := (div_lt_iff₀ hc).1 hg
  linarith

theorem fork_inflates {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 2 ≤ k) : c < k * c := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Receivers

section Payers

def Deterred (g p δ R : ℝ) (T : ℕ) : Prop := g ≤ p * δ ^ T * R

theorem delay_weakens {δ p R : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hp : 0 ≤ p) (hR : 0 ≤ R) {T T' : ℕ} (h : T ≤ T') :
    p * δ ^ T' * R ≤ p * δ ^ T * R := by
  have : δ ^ T' ≤ δ ^ T := pow_le_pow_of_le_one h0 h1 h
  have hpR : 0 ≤ p * R := mul_nonneg hp hR
  nlinarith

theorem deterred_of_later {g δ p R : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hp : 0 ≤ p) (hR : 0 ≤ R) {T T' : ℕ}
    (h : T ≤ T') (hd : Deterred g p δ R T') : Deterred g p δ R T :=
  hd.trans (delay_weakens h0 h1 hp hR h)

theorem never_rectified_undeters {g δ R : ℝ} (hg : 0 < g) (T : ℕ) : ¬ Deterred g 0 δ R T := by
  unfold Deterred; simp; linarith

theorem heir_repays_gain {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} {w g c k : ℝ} (hk : 0 ≤ k)
    (hck : c ≤ (n + 1) * k) (hg : c ≤ g) :
    n * φ (w - k) + φ (w + g - k) ≤ n * φ w + φ (w + g - c) :=
  Transitions.legacy_liability hφ hk hck hg

theorem spread_beats_heir {φ : ℝ → ℝ} (hφ : Chooser φ) {n : ℕ} (hn : 0 < n) {w c : ℝ} (hc : 0 ≤ c) :
    n * φ w + φ (w - c) ≤ (n + 1) * φ (w - c / (n + 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have := Lex.Contract.spread_n hφ hn1 w (c / (n + 1))
  have e : ((n : ℝ) + 1) * (c / (n + 1)) = c := by field_simp
  rw [e] at this
  linarith

theorem heir_burden_dearer {α s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hs : 0 ≤ s) : s ≤ s / α ∧ α * (s / α) = s := by
  refine ⟨(le_div_iff₀ hα0).2 (by nlinarith), by field_simp⟩

theorem heir_sanction_rejected {W : World} {C : Contract W} {l l' : C.Law} {heir : W.Being} (hl' : l' ∈ C.feasible)
    (hc : ∀ s, C.welfare l s heir ≤ C.welfare l' s heir) (hlt : ∃ s, C.welfare l s heir < C.welfare l' s heir)
    (hout : ∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) : ¬ C.Justified l :=
  Lineages.nonsharer_sanction_rejected hl' hc hlt hout

end Payers

section Peoples

theorem membership_level_unable {W : World} {C : Contract W} {j : C.Level} {t : C.Task} {b : W.Being}
    (hb : b ∈ C.affected t) (hn : b ∉ C.scope j) : ¬ C.able j t :=
  fun h => hn (C.able_scope j t h hb)

def Invests (q R k : ℝ) : Prop := k ≤ (1 - q) * R

theorem secure_invests_more {q q' R k : ℝ} (hq : q' ≤ q) (hR : 0 ≤ R) (h : Invests q R k) : Invests q' R k := by
  unfold Invests at *; nlinarith

theorem insecure_chills {q R : ℝ} (hq : 0 < q) (hR : 0 < R) : ∃ k, k ≤ R ∧ ¬ Invests q R k :=
  ⟨R, le_rfl, fun h => by unfold Invests at h; nlinarith⟩

noncomputable def consentSurplus (β V s : ℝ) : ℝ := β * max (V - s) 0

noncomputable def takingSurplus (a V s : ℝ) : ℝ := if a ≤ V then V - s else 0

theorem consent_never_wastes {β V s : ℝ} (hβ : 0 ≤ β) : 0 ≤ consentSurplus β V s :=
  mul_nonneg hβ (le_max_right _ _)

theorem veto_holdout_loss {β V s : ℝ} (hβ : β < 1) (hV : s < V) : consentSurplus β V s < V - s := by
  unfold consentSurplus; rw [max_eq_left (by linarith)]; nlinarith

theorem taking_overtakes {a V s : ℝ} (ha : a ≤ V) (hV : V < s) : takingSurplus a V s < 0 := by
  unfold takingSurplus; simp only [ha, ↓reduceIte]; linarith

theorem taking_people_loss {a s : ℝ} (ha : a < s) : a - s < 0 := by linarith

theorem taking_exact_efficient (V s : ℝ) : takingSurplus s V s = max (V - s) 0 ∧
    consentSurplus 1 V s = max (V - s) 0 := by
  refine ⟨?_, by unfold consentSurplus; ring⟩
  unfold takingSurplus
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

end Peoples

section Transition

def HandsOver (uH uC e : ℝ) : Prop := uC ≤ uH - e

theorem handsOver_iff {uH uC e : ℝ} : HandsOver uH uC e ↔ e ≤ uH - uC := by
  unfold HandsOver; constructor <;> intro h <;> linarith

theorem no_amnesty_needed {uH uC S : ℝ} (h : S ≤ uH - uC) : HandsOver uH uC S := handsOver_iff.2 h

theorem amnesty_buys_nothing {uH uC e : ℝ} (h : uH < uC) (he : 0 ≤ e) : ¬ HandsOver uH uC e := by
  rw [handsOver_iff]; intro h'; linarith

theorem best_sanction {D : ℝ → ℝ} (hD : Monotone D) {uH uC S e : ℝ} (heS : e ≤ S) (hH : HandsOver uH uC e) :
    HandsOver uH uC (min S (uH - uC)) ∧ D e ≤ D (min S (uH - uC)) := by
  rw [handsOver_iff] at hH
  exact ⟨handsOver_iff.2 (min_le_right _ _), hD (le_min heS hH)⟩

theorem blanket_dominated {D : ℝ → ℝ} (hD : StrictMono D) {uH uC S : ℝ} (hS : 0 < S) (hb : 0 < uH - uC) :
    HandsOver uH uC 0 ∧ HandsOver uH uC (min S (uH - uC)) ∧ D 0 < D (min S (uH - uC)) :=
  ⟨handsOver_iff.2 hb.le, handsOver_iff.2 (min_le_right _ _), hD (lt_min hS hb)⟩

theorem discretion_rewards_entrenchment (uH : ℝ) : Antitone fun uC : ℝ => uH - uC :=
  fun _ _ h => by simp only; linarith

theorem discretion_handover_value (uH uC : ℝ) : uH - (uH - uC) = uC := by ring

theorem bar_handover_value (uH eBar uC uC' : ℝ) :
    (fun _ : ℝ => uH - eBar) uC = (fun _ : ℝ => uH - eBar) uC' := rfl

def Discloses (sD r p S : ℝ) : Prop := sD + r ≤ p * S

theorem blanket_no_disclosure {r p : ℝ} (hr : 0 < r) : ¬ Discloses 0 r p 0 := by
  unfold Discloses; simp; linarith

theorem conditional_discloses {sD r p S : ℝ} (hsD : 0 ≤ sD) (h : sD + r ≤ p * S) (hpos : 0 < sD + r) :
    Discloses sD r p S ∧ 0 ≤ sD ∧ 0 < p * S :=
  ⟨h, hsD, by linarith⟩

def lossAll (π c : ℝ) : ℝ := (1 - π) * c

def lossVet (π α β h c v : ℝ) : ℝ := π * α * h + (1 - π) * β * c + v

theorem membership_removes_innocents {π c : ℝ} (hπ : π < 1) (hc : 0 < c) : 0 < lossAll π c := by
  unfold lossAll; nlinarith

theorem vetting_beats_all_iff (π α β h c v : ℝ) :
    lossVet π α β h c v ≤ lossAll π c ↔ π * α * h + v ≤ (1 - π) * (1 - β) * c := by
  unfold lossVet lossAll; constructor <;> intro hh <;> nlinarith

end Transition

namespace Models

open Worlds.Space4 (B4 spaceC spaceC_value spaceC_badMinority)

def row (a b c d : ℝ) (i : B4) : ℝ := if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem sum_row (φ : ℝ → ℝ) (a b c d : ℝ) :
    ∑ _s : Fin 4, ∑ i : B4, φ (row a b c d i) = 4 * (φ a + φ b + φ c + φ d) := by
  simp [row, Fin.sum_univ_four]; ring

theorem sum_row_id (a b c d : ℝ) : ∑ _s : Fin 4, ∑ i : B4, row a b c d i = 4 * (a + b + c + d) := by
  simp [row, Fin.sum_univ_four]; ring

theorem sum_row_min (k a b c d : ℝ) :
    ∑ _s : Fin 4, ∑ i : B4, min (row a b c d i) k = 4 * (min a k + min b k + min c k + min d k) := by
  simp [row, Fin.sum_univ_four]; ring

theorem sup_mk {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {l l' : L}
    (hle : ∀ φ, Chooser φ → ∑ s : Fin 4, ∑ b : B4, φ (w l' s b) ≤ ∑ s : Fin 4, ∑ b : B4, φ (w l s b))
    {φ0 : ℝ → ℝ} (h0 : Chooser φ0)
    (hlt : ∑ s : Fin 4, ∑ b : B4, φ0 (w l' s b) < ∑ s : Fin 4, ∑ b : B4, φ0 (w l s b)) :
    (spaceC L F w fun _ _ => 2).Superior l l' := by
  refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, φ0, h0,
    Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
  · rw [spaceC_value hT, spaceC_value hT]; exact hle φ hφ
  · rw [spaceC_value hT, spaceC_value hT]; exact hlt

theorem notSup_mk {L : Type} {F : Set L} {w : L → Fin 4 → B4 → ℝ} {l l' : L} {φ0 : ℝ → ℝ} (h0 : Chooser φ0)
    (hlt : ∑ s : Fin 4, ∑ b : B4, φ0 (w l' s b) < ∑ s : Fin 4, ∑ b : B4, φ0 (w l s b)) :
    ¬ (spaceC L F w fun _ _ => 2).Superior l' l :=
  not_superior_of_lt h0 (Filter.eventually_atTop.2 ⟨1, fun T hT => by
    rw [spaceC_value hT, spaceC_value hT]; exact hlt⟩)

noncomputable def wC (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 3 3 0 0 else row 3 0 0 0

theorem compensation_consistent :
    (spaceC Bool Set.univ wC fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wC fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wC fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ wC fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wC fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wC, Bool.false_eq_true, ↓reduceIte, sum_row]
      have : φ 0 ≤ φ 3 := hφ.1 (by norm_num)
      linarith
    · simp only [wC, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    spaceC_badMinority⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

noncomputable def wR (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 6 (-3) 0 0 else row 6 0 0 0

theorem restitution_needed :
    (spaceC Bool Set.univ wR fun _ _ => 2).Superior false true ∧
      ¬ (spaceC Bool Set.univ wR fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wR fun _ _ => 2).Superior false true := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wR, Bool.false_eq_true, ↓reduceIte, sum_row]
      have : φ (-3) ≤ φ 0 := hφ.1 (by norm_num)
      linarith
    · simp only [wR, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  exact ⟨hsup, fun hj => hj.2 false (Set.mem_univ _) hsup⟩

noncomputable def wN (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 2 6 2 6 else row 2 8 0 6

theorem need_consistent :
    (spaceC Bool Set.univ wN fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wN fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wN fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wN fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) (chooser_min 3) ?_
    · simp only [wN, Bool.false_eq_true, ↓reduceIte, sum_row]
      have key := need_beats_descent hφ (wP := 0) (wR := 6) (x := 2) (by norm_num) (by norm_num)
      norm_num at key
      linarith
    · simp only [wN, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

noncomputable def wH (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 3 3 3 3 else row 4 4 0 4

theorem heir_consistent :
    (spaceC Bool Set.univ wH fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wH fun _ _ => 2).Justified false ∧
      (spaceC Bool Set.univ wH fun _ _ => 2).Justified true := by
  have hsup : (spaceC Bool Set.univ wH fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) (chooser_min 3) ?_
    · simp only [wH, Bool.false_eq_true, ↓reduceIte, sum_row]
      have key := spread_beats_heir hφ (n := 3) (by norm_num) (w := 4) (c := 4) (by norm_num)
      norm_num at key
      linarith
    · simp only [wH, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num
  refine ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact superior_asymm hsup
  · exact superior_irrefl _

noncomputable def wD (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 5 5 5 5 else row 8 8 0 8

theorem heir_split :
    (spaceC Bool Set.univ wD fun _ _ => 2).Justified true ∧
      (spaceC Bool Set.univ wD fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine notSup_mk (chooser_min 5) ?_
      simp only [wD, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine notSup_mk chooser_id ?_
      simp only [wD, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]
      norm_num

inductive TJ

  | bar

  | deal

  | blanket

noncomputable def wT : TJ → Fin 4 → B4 → ℝ
  | .bar, _ => row 2 0 0 0
  | .deal, _ => row 2 4 4 4
  | .blanket, _ => row 4 4 (-2) 4

theorem deal_consistent :
    (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .bar ∧
      (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .blanket ∧
      (spaceC TJ Set.univ wT fun _ _ => 2).Justified .deal ∧
      ¬ (spaceC TJ Set.univ wT fun _ _ => 2).Justified .bar ∧
      ¬ (spaceC TJ Set.univ wT fun _ _ => 2).Justified .blanket ∧
      BadMinority (spaceC TJ Set.univ wT fun _ _ => 2) := by
  have h1 : (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .bar := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wT, sum_row]
      have : φ 0 ≤ φ 4 := hφ.1 (by norm_num)
      linarith
    · simp only [wT, sum_row_id, id_eq]; norm_num
  have h2 : (spaceC TJ Set.univ wT fun _ _ => 2).Superior .deal .blanket := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wT, sum_row]
      have : φ (-2) ≤ φ 2 := hφ.1 (by norm_num)
      linarith
    · simp only [wT, sum_row_id, id_eq]; norm_num
  refine ⟨h1, h2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun hj => hj.2 .deal (Set.mem_univ _) h1,
    fun hj => hj.2 .deal (Set.mem_univ _) h2, spaceC_badMinority⟩
  cases l'
  · exact superior_asymm h1
  · exact superior_irrefl _
  · exact superior_asymm h2

noncomputable def wA (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 2 0 4 4 else row 2 4 (-2) 4

theorem bar_wins_with_anticipation :
    (spaceC Bool Set.univ wA fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wA fun _ _ => 2).Justified false := by
  have hsup : (spaceC Bool Set.univ wA fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wA, Bool.false_eq_true, ↓reduceIte, sum_row]
      have : φ (-2) ≤ φ 0 := hφ.1 (by norm_num)
      linarith
    · simp only [wA, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wB (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 4 4 3 4 else row 2 4 4 4

theorem blanket_wins_shallow :
    (spaceC Bool Set.univ wB fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wB fun _ _ => 2).Justified false := by
  have hsup : (spaceC Bool Set.univ wB fun _ _ => 2).Superior true false := by
    refine sup_mk (fun φ hφ => ?_) chooser_id ?_
    · simp only [wB, Bool.false_eq_true, ↓reduceIte, sum_row]
      have h1 : φ 2 ≤ φ 3 := hφ.1 (by norm_num)
      have h2 : φ 4 ≤ φ 4 := le_rfl
      linarith
    · simp only [wB, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]; norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wS (l : Bool) (_ : Fin 4) : B4 → ℝ := if l then row 2 0 4 4 else row 2 4 1 1

theorem deal_bar_split :
    (spaceC Bool Set.univ wS fun _ _ => 2).Justified true ∧
      (spaceC Bool Set.univ wS fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine notSup_mk chooser_id ?_
      simp only [wS, Bool.false_eq_true, ↓reduceIte, sum_row_id, id_eq]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine notSup_mk (chooser_min 1) ?_
      simp only [wS, Bool.false_eq_true, ↓reduceIte, sum_row_min]
      norm_num

end Models

end Lex.Rectification
