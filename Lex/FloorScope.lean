import Lex.Sustainable
import Lex.InfoGuarantee
import Lex.BeforeReliance
import Lex.CoreOD

namespace Lex.FloorScope

open Contract MinCascade

section Bystander

variable {W : World} {C : Contract W}

theorem floor_iff_min {l : C.Law} {p q : W.Being} {x y z : ℝ} (s₀ : C.State) (hp : ∀ s, C.welfare l s p = x)
    (hq : ∀ s, C.welfare l s q = y) (hz : ∀ s b, b ≠ p → b ≠ q → z ≤ C.welfare l s b)
    (hza : ∃ s b, b ≠ p ∧ b ≠ q ∧ C.welfare l s b = z) (t : ℝ) :
    Floor C t l ↔ t ≤ min (min x y) z := by
  constructor
  · intro h
    obtain ⟨s, b, hbp, hbq, hb⟩ := hza
    have h1 := h s₀ p; have h2 := h s₀ q; have h3 := h s b
    rw [hp] at h1; rw [hq] at h2; rw [hb] at h3
    exact le_min (le_min h1 h2) h3
  · intro h s b
    by_cases hbp : b = p
    · subst hbp; rw [hp]; exact h.trans ((min_le_left _ _).trans (min_le_left _ _))
    by_cases hbq : b = q
    · subst hbq; rw [hq]; exact h.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact h.trans ((min_le_right _ _).trans (hz s b hbp hbq))

theorem bystander_strict_iff {c e z : ℝ} (h : c < e) : min c z < min e z ↔ c < z := by
  constructor
  · intro hlt
    by_contra hz; push Not at hz
    rw [min_eq_right hz, min_eq_right (hz.trans h.le)] at hlt
    exact lt_irrefl _ hlt
  · intro hz
    rw [min_eq_left hz.le]
    exact lt_min h hz

theorem floor_alike_of_low {c e z : ℝ} (hce : c ≤ e) (hz : z ≤ c) {a b : C.Law}
    (ha : ∀ t, Floor C t a ↔ t ≤ min c z) (hb : ∀ t, Floor C t b ↔ t ≤ min e z) (t : ℝ) :
    Floor C t a ↔ Floor C t b := by
  rw [ha, hb, min_eq_right hz, min_eq_right (hz.trans hce)]

theorem undom_pair_of_alike {α : Type*} {Ps : List (α → Prop)} {a b : α} (h : ∀ Q ∈ Ps, (Q a ↔ Q b)) :
    undom Ps {a, b} = {a, b} := by
  have key : ∀ x ∈ ({a, b} : Set α), ∀ y ∈ ({a, b} : Set α), ∀ Q ∈ Ps, (Q x ↔ Q y) := by
    rintro x (rfl | rfl) y (rfl | rfl) Q hQ
    · exact Iff.rfl
    · exact h Q hQ
    · exact (h Q hQ).symm
    · exact Iff.rfl
  ext x
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun y hy ⟨_, Q, hQ, hQy, hQx⟩ => hQx ((key x hx y hy Q hQ).2 hQy)⟩⟩

theorem od_pair_both_of_alike (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) {t : ℝ} {a b : C.Law}
    (hS : SufferingTest C A {a, b} a ↔ SufferingTest C A {a, b} b)
    (hF : WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b)
    (hR : RightsTest C a ↔ RightsTest C b) (hfl : Floor C t a ↔ Floor C t b) :
    C.OrderOfDecision A {a, b} compt lift t = {a, b} := by
  apply undom_pair_of_alike
  intro Q hQ
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact hS
  · exact hF
  · exact hR
  · exact hfl

theorem od_pair_both_of_bystander (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) {a b : C.Law} {c e z : ℝ}
    (hce : c ≤ e) (hz : z ≤ c) (ha : ∀ t, Floor C t a ↔ t ≤ min c z) (hb : ∀ t, Floor C t b ↔ t ≤ min e z)
    (hS : SufferingTest C A {a, b} a ↔ SufferingTest C A {a, b} b)
    (hF : WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b)
    (hR : RightsTest C a ↔ RightsTest C b) (t : ℝ) :
    C.OrderOfDecision A {a, b} compt lift t = {a, b} :=
  od_pair_both_of_alike A compt lift hS hF hR (floor_alike_of_low hce hz ha hb t)

theorem bystander_separates {a b : C.Law} {c e z : ℝ} (hce : c < e) (hz : c < z)
    (ha : ∀ t, Floor C t a ↔ t ≤ min c z) (hb : ∀ t, Floor C t b ↔ t ≤ min e z) :
    Sustainable.SustainableOn C {a, b} (min e z) ∧ Floor C (min e z) b ∧ ¬ Floor C (min e z) a := by
  have hlt : min c z < min e z := (bystander_strict_iff hce).2 hz
  refine ⟨Sustainable.sustainableOn_pair ha hb hlt.le, (hb _).2 le_rfl, fun h => ?_⟩
  exact absurd ((ha _).1 h) (not_le.2 hlt)

theorem table_rows :
    min (min (0 : ℝ) 3) (1 / 2) < min (min 1 1) (1 / 2) ∧ min (min (0 : ℝ) 3) 0 = min (min 1 1) 0 ∧
      min (min (0 : ℝ) 3) (-1) = min (min 1 1) (-1) := by
  norm_num

end Bystander

section AnySet

theorem exists_undom_of_test_any {α : Type*} {Ps : List (α → Prop)} {P : α → Prop} (hP : P ∈ Ps) {S : Set α}
    (h : ∃ a ∈ S, P a) : ∃ a ∈ undom Ps S, P a := by
  classical
  let f : α → ℕ := fun a => (Finset.univ.filter (fun i : Fin Ps.length => ¬ Ps.get i a)).card
  have hdec : ∀ a b, Dom Ps a b → f b < f a := by
    rintro a b ⟨h1, Q, hQ, hQb, hQa⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hQ
      refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hi]; exact hQa
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; rw [hi]; exact hQb
    · intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hb ha => hb (h1 _ (List.mem_iff_get.2 ⟨i, rfl⟩) ha)
  have hex : ∃ n, ∃ a ∈ S, P a ∧ f a = n := by
    obtain ⟨a₀, ha₀, hPa₀⟩ := h; exact ⟨_, a₀, ha₀, hPa₀, rfl⟩
  obtain ⟨m, hmS, hPm, hm⟩ := Nat.find_spec hex
  refine ⟨m, ⟨hmS, fun b hb hd => ?_⟩, hPm⟩
  have hlt := hdec m b hd
  have hmin := Nat.find_min' hex ⟨b, hb, hd.1 P hP hPm, rfl⟩
  omega

variable {W : World} {C : Contract W}

theorem od_floor_iff (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    (∃ l ∈ C.OrderOfDecision A S compt lift t, Floor C t l) ↔ ∃ l ∈ S, Floor C t l := by
  constructor
  · rintro ⟨l, hl, hf⟩; exact ⟨l, hl.1, hf⟩
  · exact exists_undom_of_test_any (P := Floor C t) (by simp [odTests])

theorem no_level_of_unbounded {M : Set C.Law} {g : C.Law → ℝ} (hg : ∀ l t, Floor C t l ↔ t ≤ g l)
    (hM : ∀ l ∈ M, ∃ l' ∈ M, g l < g l') : ¬ ∃ t, Sustainable.SustainableOn C M t := by
  rintro ⟨t, ⟨l, hl, hf⟩, hmax⟩
  obtain ⟨l', hl', hlt⟩ := hM l hl
  have h1 := (hg l t).1 hf
  have h2 := hmax l' hl' (g l') ((hg l' (g l')).2 le_rfl)
  linarith

end AnySet

section APGWitness

open InfoGuarantee Worlds.Space4

private theorem wD_mid (l : Bool) (ω : Fin 2 × Fin 2) : wD l ω 1 = 1 := by
  simp [wD, show (1 : B4) ≠ 0 by decide, show (1 : B4) ≠ 3 by decide]

theorem apg_level_lost (compt : CD.State → sw.Being → Prop) (lift : CD.Law → sw.Being → sw.Liberty → CD.Law) :
    Sustainable.SustainableLevel CD 1 ∧ CD.JustifiedAPG (fun _ => True) true ∧
      ¬ CD.JustifiedAPG (fun _ => True) false ∧
      CoreOD.orderG CD (fun _ => True) compt lift 1 = {true} ∧
      ∀ l ∈ CoreOD.orderG CD (fun _ => True) compt lift 1, ¬ Floor CD 1 l := by
  obtain ⟨hsup, hfl⟩ := witness_superior
  have hfeas : ∀ l : Bool, l ∈ CD.feasible := fun _ => Set.mem_univ _
  have hnotF : ¬ CD.JustifiedAPG (fun _ => True) false := fun h => h.2 true (hfeas _) hsup
  have hT : CD.JustifiedAPG (fun _ => True) true := by
    refine ⟨hfeas _, fun l' _ h' => ?_⟩
    cases l'
    · obtain ⟨_, φ, hφ, hs⟩ := hsup
      obtain ⟨T, h1, h2⟩ := (hs.and h'.1).exists
      exact absurd (h2 φ hφ) (not_le.2 h1)
    · obtain ⟨_, φ, _, hs⟩ := h'
      obtain ⟨T, h1⟩ := hs.exists
      exact lt_irrefl _ h1
  have hJ : ∀ l : Bool, CD.JustifiedAPG (fun _ => True) l ↔ l = true := by
    intro l; cases l
    · exact ⟨fun h => absurd h hnotF, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => hT⟩
  have hO : CoreOD.orderG CD (fun _ => True) compt lift 1 = {true} := by
    ext l
    constructor
    · intro hl; exact (hJ l).1 hl.1
    · rintro rfl
      exact ⟨hT, fun b hb hd => by
        have : b = true := (hJ b).1 hb
        subst this
        exact Sustainable.dom_irrefl _ _ hd⟩
  refine ⟨⟨⟨false, hfeas _, ?_⟩, fun l _ t' h => ?_⟩, hT, hnotF, hO, ?_⟩
  · rw [floor_iff one_pos4]
    rintro ⟨i, k⟩ b
    fin_cases i <;> fin_cases b <;> norm_num [wD, r2]
  · have := (floor_iff one_pos4 t' l).1 h (0, 0) 1
    rwa [wD_mid] at this
  · rw [hO]; rintro l rfl; exact hfl 1 one_pos

end APGWitness

section Plans

def planD (_ : Fin 2) : ℝ := 2
def planF (m : Fin 2) : ℝ := if m = 0 then 3 else 0

theorem plans_not_certified :
    ¬ (∀ φ, Chooser φ → ∀ m, φ (planF m) ≤ φ (planD m)) ∧ ¬ (∀ φ, Chooser φ → ∀ m, φ (planD m) ≤ φ (planF m)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h id chooser_id 0; norm_num [planD, planF] at this
  · have := h id chooser_id 1; norm_num [planD, planF] at this

theorem plans_uniform : (∀ m, 2 ≤ planD m) ∧ (∃ m, planF m < 2) ∧ planF 1 = 0 := by
  refine ⟨fun _ => le_rfl, ⟨1, by norm_num [planF]⟩, by norm_num [planF]⟩

theorem plans_per_model :
    max (planD 0) (planF 0) = 3 ∧ max (planD 1) (planF 1) = 2 ∧ planD 0 < 3 ∧ planF 1 < 2 := by
  norm_num [planD, planF]

theorem plans_mean_iff (p : ℝ) : 2 < (1 - p) * 3 + p * 0 ↔ p < 1 / 3 := by
  constructor <;> intro h <;> linarith

theorem plans_concave_prefers_D {φ : ℝ → ℝ} (hφ : Chooser φ) {p : ℝ} (hp : 1 / 3 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * φ 3 + p * φ 0 ≤ φ 2 := by
  have hc := hφ.2.2 (Set.mem_univ (3 : ℝ)) (Set.mem_univ (0 : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - p)
    (by linarith : (0 : ℝ) ≤ p) (by ring : (1 - p) + p = 1)
  simp only [smul_eq_mul] at hc
  exact hc.trans (hφ.1 (by linarith))

theorem plans_core_split {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 3) :
    id 2 < (1 - p) * id 3 + p * id 0 ∧ (1 - p) * min (3 : ℝ) 1 + p * min (0 : ℝ) 1 < min (2 : ℝ) 1 := by
  constructor
  · simp only [id]; linarith
  · norm_num; linarith

end Plans

section Reliance

open BeforeReliance

theorem offer_values :
    hHr (19 / 4) = 25 / 12 ∧ pHr (19 / 4) = 25 / 12 ∧ hLr (79 / 20) = 61 / 30 ∧ pLr (79 / 20) = 61 / 30 ∧
      adv (19 / 4) (3 / 4) (79 / 20) = 1 / 40 ∧ 61 / 30 ≤ hHp (3 / 4) ∧ 61 / 30 ≤ pHp (3 / 4) 1 ∧
      61 / 30 ≤ hLp ∧ 61 / 30 ≤ pLp ∧ (19 / 4 : ℚ) ≤ 43 / 9 ∧ (79 / 20 : ℚ) ≤ 143 / 36 := by
  unfold hHr pHr hLr pLr adv hHp pHp hLp pLp; norm_num

theorem offer_maxmin (d n : ℚ) : min (hHr d) (pHr d) ≤ 25 / 12 ∧ min (hLr n) (pLr n) ≤ 61 / 30 := by
  unfold hHr pHr hLr pLr
  constructor
  · rcases le_total d (19 / 4) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · rcases le_total n (79 / 20) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

theorem ends_at_two :
    hHr (14 / 3) = 2 ∧ hLr (47 / 12) = 2 ∧ pLr (143 / 36) = 2 ∧ (2 : ℚ) < 61 / 30 ∧
      min (2 : ℚ) (61 / 30) = min 2 2 := by
  unfold hHr hLr pLr; norm_num

end Reliance

end Lex.FloorScope
