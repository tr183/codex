import Lex.LeakyTransfer
import Lex.LambdaRatiosIII
import Lex.OutsiderFloor

namespace Lex.LevelRange

open AlikeReading (RightsTestR)
open Finset Contract FiniteLots

def lev (H G : ℝ → ℝ) (v : ℝ) : Fin 2 → ℝ := ![H v, G v]

structure Shape (S : Set ℝ) (p q : ℝ) (H G : ℝ → ℝ) (m l : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hm : m ∈ S
  hl : l ∈ S
  fall : ∀ v ∈ S, ∀ v' ∈ S, v < v' → H v' < H v
  rise : ∀ v ∈ S, ∀ v' ∈ S, v < v' → G v < G v'
  up : ∀ v ∈ S, ∀ v' ∈ S, v < v' → v' ≤ m → p * H v + q * G v < p * H v' + q * G v'
  down : ∀ v ∈ S, ∀ v' ∈ S, v < v' → m ≤ v → p * H v' + q * G v' < p * H v + q * G v
  right : ∀ v ∈ S, l < v → H l ≤ G l
  left : ∀ v ∈ S, v < l → G l ≤ H l

section Tables

variable {S : Set ℝ} {p q : ℝ} {H G : ℝ → ℝ} {m l v : ℝ}

theorem weak_swap {x₀ x₁ y₀ y₁ : ℝ} :
    Weak univ ![p, q] ![x₀, x₁] ![y₀, y₁] ↔ Weak univ ![q, p] ![x₁, x₀] ![y₁, y₀] := by
  simp only [weak_iff_caps, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact forall_congr' fun k => by rw [add_comm (p * _), add_comm (p * _)]

theorem sup_swap {x₀ x₁ y₀ y₁ : ℝ} :
    Sup univ ![p, q] ![x₀, x₁] ![y₀, y₁] ↔ Sup univ ![q, p] ![x₁, x₀] ![y₁, y₀] := by
  simp only [sup_iff_caps, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact and_congr (forall_congr' fun k => by rw [add_comm (p * _), add_comm (p * _)])
    (exists_congr fun k => by rw [add_comm (p * _), add_comm (p * _)])

theorem Shape.mirror (h : Shape S p q H G m l) :
    Shape {v | -v ∈ S} q p (fun v => G (-v)) (fun v => H (-v)) (-m) (-l) where
  hp := h.hq
  hq := h.hp
  hm := by show - -m ∈ S; rw [neg_neg]; exact h.hm
  hl := by show - -l ∈ S; rw [neg_neg]; exact h.hl
  fall v hv v' hv' hlt := h.rise _ hv' _ hv (neg_lt_neg hlt)
  rise v hv v' hv' hlt := h.fall _ hv' _ hv (neg_lt_neg hlt)
  up v hv v' hv' hlt hle := by have := h.down _ hv' _ hv (neg_lt_neg hlt) (by linarith); linarith
  down v hv v' hv' hlt hle := by have := h.up _ hv' _ hv (neg_lt_neg hlt) (by linarith); linarith
  right v hv hlt := by simp only [neg_neg]; exact h.left _ hv (by linarith)
  left v hv hlt := by simp only [neg_neg]; exact h.right _ hv (by linarith)

theorem lev_mirror {v v' : ℝ} :
    Sup univ ![q, p] (lev (fun v => G (-v)) (fun v => H (-v)) (-v')) (lev (fun v => G (-v)) (fun v => H (-v)) (-v)) ↔
      Sup univ ![p, q] (lev H G v') (lev H G v) := by
  unfold lev; simp only [neg_neg]; exact sup_swap

theorem Shape.low (h : Shape S p q H G m l) (hv : v ∈ S) (hlv : l < v) : H v < G v :=
  (h.fall _ h.hl _ hv hlv).trans_le ((h.right v hv hlv).trans (h.rise _ h.hl _ hv hlv).le)

theorem Shape.lowest_lt (h : Shape S p q H G m l) (hv : v ∈ S) (hne : v ≠ l) : min (H v) (G v) < min (H l) (G l) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_right (h.left v hv hlt)]
    exact (min_le_right _ _).trans_lt (h.rise _ hv _ h.hl hlt)
  · rw [min_eq_left (h.right v hv hlt)]
    exact (min_le_left _ _).trans_lt (h.fall _ h.hl _ hv hlt)

section Ordered

variable (h : Shape S p q H G m l) (hlm : l ≤ m)
include h hlm

theorem above (hv : v ∈ S) (hmv : m < v) : Sup univ ![p, q] (lev H G m) (lev H G v) := by
  have h1 := h.fall _ h.hm _ hv hmv
  have h2 := h.rise _ h.hm _ hv hmv
  have h3 : H m ≤ G m := by
    rcases eq_or_lt_of_le hlm with e | e
    · rw [← e]; exact h.right v hv (e ▸ hmv)
    · exact (h.low h.hm e).le
  have h4 := h.down _ h.hm _ hv hmv le_rfl
  refine (sup_or_same (LeakyTransfer.weights_nonneg h.hp h.hq) ?_ ?_).resolve_right fun he => ?_
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [lev] at hij ⊢ <;> linarith
  · simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one]; exact h4.le
  · have := he 0 (mem_univ _) (by simpa using h.hp)
    simp only [lev, Matrix.cons_val_zero] at this
    linarith

theorem below (hv : v ∈ S) (hvl : v < l) : Sup univ ![p, q] (lev H G l) (lev H G v) := by
  have h1 := h.fall _ hv _ h.hl hvl
  have h2 := h.rise _ hv _ h.hl hvl
  have h3 := h.left v hv hvl
  have h4 := h.up _ hv _ h.hl hvl hlm
  refine (sup_or_same (LeakyTransfer.weights_nonneg h.hp h.hq) ?_ ?_).resolve_right fun he => ?_
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [lev] at hij ⊢ <;> linarith
  · simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one]; exact h4.le
  · have := he 0 (mem_univ _) (by simpa using h.hp)
    simp only [lev, Matrix.cons_val_zero] at this
    linarith

omit hlm in
theorem between {v' : ℝ} (hv : v ∈ S) (hv' : v' ∈ S) (h1 : l ≤ v) (h2 : v ≤ m) :
    ¬ Sup univ ![p, q] (lev H G v') (lev H G v) := by
  intro hs
  rcases lt_trichotomy v' v with hlt | rfl | hlt
  · have := hs.1.mean
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith [h.up _ hv' _ hv hlt h2]
  · exact not_sup_self hs
  · have h3 : H v ≤ G v := by
      rcases eq_or_lt_of_le h1 with e | e
      · rw [← e]; exact h.right v' hv' (e ▸ hlt)
      · exact (h.low hv e).le
    have := weak_iff_caps.1 hs.1 (H v)
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [min_self, min_eq_right h3] at this
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (G v') (H v)) h.hq.le, mul_pos h.hp
      (sub_pos.2 (h.fall _ hv _ hv' hlt)), mul_le_mul_of_nonneg_left (min_le_left (H v') (H v)) h.hp.le]

theorem menu_iff_ordered (hv : v ∈ S) :
    (∀ v' ∈ S, ¬ Sup univ ![p, q] (lev H G v') (lev H G v)) ↔ l ≤ v ∧ v ≤ m :=
  ⟨fun hn => ⟨not_lt.1 fun hlt => hn _ h.hl (below h hlm hv hlt), not_lt.1 fun hlt => hn _ h.hm (above h hlm hv hlt)⟩,
    fun hb _ hv' => between h hv hv' hb.1 hb.2⟩

end Ordered

theorem menu_iff (h : Shape S p q H G m l) (hv : v ∈ S) :
    (∀ v' ∈ S, ¬ Sup univ ![p, q] (lev H G v') (lev H G v)) ↔ min m l ≤ v ∧ v ≤ max m l := by
  rcases le_total l m with hlm | hml
  · rw [min_eq_right hlm, max_eq_left hlm]; exact menu_iff_ordered h hlm hv
  · rw [min_eq_left hml, max_eq_right hml]
    have := menu_iff_ordered h.mirror (neg_le_neg hml) (v := -v) (by show - -v ∈ S; rwa [neg_neg])
    rw [neg_le_neg_iff, neg_le_neg_iff, and_comm] at this
    rw [← this]
    constructor
    · intro hn v' hv' hs
      refine hn (-v') hv' ((lev_mirror).1 ?_)
      rwa [neg_neg]
    · intro hn v' hv' hs
      exact hn (-v') (by show - -v' ∈ S; rwa [neg_neg]) ((lev_mirror).2 hs)

theorem level_exists {a b : ℝ} (hab : a ≤ b) (hH : ContinuousOn H (Set.Icc a b)) (hG : ContinuousOn G (Set.Icc a b)) :
    ∃ l ∈ Set.Icc a b, (∀ v ∈ Set.Icc a b, l < v → H l ≤ G l) ∧ ∀ v ∈ Set.Icc a b, v < l → G l ≤ H l := by
  by_cases h1 : H a ≤ G a
  · exact ⟨a, ⟨le_rfl, hab⟩, fun _ _ _ => h1, fun v hv hlt => absurd hv.1 (not_le.2 hlt)⟩
  by_cases h2 : G b ≤ H b
  · exact ⟨b, ⟨hab, le_rfl⟩, fun v hv hlt => absurd hv.2 (not_le.2 hlt), fun _ _ _ => h2⟩
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc hab (hG.sub hH)
    (show (0 : ℝ) ∈ Set.Icc ((G - H) a) ((G - H) b) from
      ⟨by simp only [Pi.sub_apply]; linarith, by simp only [Pi.sub_apply]; linarith⟩)
  simp only [Pi.sub_apply] at he
  exact ⟨l, hl, fun _ _ _ => by linarith, fun _ _ _ => by linarith⟩

end Tables

section InContract

variable {W : World} {C : Contract W} {S : Set ℝ} {p q : ℝ} {H G : ℝ → ℝ} {m l : ℝ} {law : ℝ → C.Law}

structure Range (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (p q : ℝ) (H G : ℝ → ℝ) (m l : ℝ) : Prop
    extends Shape S p q H G m l where
  feasible : ∀ v ∈ S, law v ∈ C.feasible
  gives : ∀ v ∈ S, ∀ v' ∈ S, OnLots C (C.welfare (law v)) (C.welfare (law v')) univ ![p, q] (lev H G v) (lev H G v')

variable (R : Range C law S p q H G m l)
include R

theorem justified_iff {v : ℝ} (hv : v ∈ S) :
    C.JustifiedWithin (law '' S) (law v) ↔ min m l ≤ v ∧ v ≤ max m l := by
  rw [← menu_iff R.toShape hv]
  constructor
  · intro h v' hv' hs
    exact h.2.2 _ (R.feasible v' hv') ⟨v', hv', rfl⟩ ((superior_iff (R.gives v' hv' v hv)).2 hs)
  · refine fun h => ⟨R.feasible v hv, ⟨v, hv, rfl⟩, ?_⟩
    rintro _ - ⟨v', hv', rfl⟩ hs
    exact h v' hv' ((superior_iff (R.gives v' hv' v hv)).1 hs)

def left (_ : Range C law S p q H G m l) : Set C.Law := law '' {v | v ∈ S ∧ min m l ≤ v ∧ v ≤ max m l}

theorem left_eq : left R = {a | C.JustifiedWithin (law '' S) a} := by
  ext a
  constructor
  · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact (justified_iff R hv).2 h
  · intro h
    obtain ⟨v, hv, rfl⟩ := h.2.1
    exact ⟨v, ⟨hv, (justified_iff R hv).1 h⟩, rfl⟩

theorem l_mem_left : law l ∈ left R := ⟨l, ⟨R.hl, min_le_right _ _, le_max_right _ _⟩, rfl⟩

variable {compt : C.State → W.Being → Prop} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {M t : ℝ}

theorem sustainable (hfl : ∀ v ∈ S, ∀ t, Floor C t (law v) ↔ t ≤ min (min (H v) (G v)) M) :
    Sustainable.SustainableOn C (law '' S) (min (min (H l) (G l)) M) := by
  refine ⟨⟨law l, ⟨l, R.hl, rfl⟩, (hfl l R.hl _).2 le_rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ t' h
  refine ((hfl v hv t').1 h).trans (min_le_min_right M ?_)
  rcases eq_or_ne v l with rfl | hne
  · exact le_rfl
  · exact (R.lowest_lt hv hne).le

theorem kept_iff (hfl : ∀ v ∈ S, ∀ t, Floor C t (law v) ↔ t ≤ min (min (H v) (G v)) M)
    (ht : t = min (min (H l) (G l)) M)
    (hs : ∀ a ∈ left R, ∀ b ∈ left R, (SufferingTest C A (left R) a ↔ SufferingTest C A (left R) b))
    (hf : ∀ a ∈ left R, ∀ b ∈ left R, (FreedomTest C compt a ↔ FreedomTest C compt b))
    (hr : ∀ a ∈ left R, ∀ b ∈ left R, (RightsTestR C A a ↔ RightsTestR C A b)) :
    law l ∈ OrderOfDecision C A (left R) compt t ∧
      ∀ v ∈ S, min m l ≤ v → v ≤ max m l → v ≠ l →
        (law v ∈ OrderOfDecision C A (left R) compt t ↔ M ≤ min (H v) (G v)) := by
  rw [MenuModels.menu_floor_only hs hf hr]
  have hL : Floor C t (law l) := (hfl l R.hl t).2 ht.le
  refine ⟨⟨l_mem_left R, Or.inl hL⟩, fun v hv h1 h2 hne => ?_⟩
  have hlt := R.lowest_lt hv hne
  constructor
  · rintro ⟨-, h | h⟩
    · have h3 := (hfl v hv t).1 h
      by_contra hc
      rw [ht, min_eq_left (not_le.1 hc).le] at h3
      exact absurd h3 (not_le.2 (lt_min hlt (not_le.1 hc)))
    · exact absurd hL (h _ (l_mem_left R))
  · intro h
    refine ⟨⟨v, ⟨hv, h1, h2⟩, rfl⟩, Or.inl ((hfl v hv t).2 ?_)⟩
    rw [ht]; exact le_min ((min_le_right _ _).trans h) (min_le_right _ _)

theorem kept_alone (hfl : ∀ v ∈ S, ∀ t, Floor C t (law v) ↔ t ≤ min (min (H v) (G v)) M)
    (ht : t = min (min (H l) (G l)) M) (hM : min (H l) (G l) ≤ M)
    (hs : ∀ a ∈ left R, ∀ b ∈ left R, (SufferingTest C A (left R) a ↔ SufferingTest C A (left R) b))
    (hf : ∀ a ∈ left R, ∀ b ∈ left R, (FreedomTest C compt a ↔ FreedomTest C compt b))
    (hr : ∀ a ∈ left R, ∀ b ∈ left R, (RightsTestR C A a ↔ RightsTestR C A b)) :
    OrderOfDecision C A (left R) compt t = {law l} := by
  obtain ⟨h1, h2⟩ := kept_iff R hfl ht hs hf hr
  ext a
  refine ⟨fun h => ?_, fun h => by rw [Set.mem_singleton_iff.1 h]; exact h1⟩
  obtain ⟨v, ⟨hv, h3, h4⟩, rfl⟩ := h.1
  rcases eq_or_ne v l with rfl | hne
  · rfl
  · exact absurd (((h2 v hv h3 h4 hne).1 h).trans_lt (R.lowest_lt hv hne)) (not_lt.2 hM)

theorem kept_deprived {s : ℝ → ℝ} (hml : m ≤ l) (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s)
    (hst : ∀ x y, x < y → 0 < s x → s y < s x) (hH : ∀ v ∈ S, m ≤ v → v ≤ l → s (H v) = 0)
    (hsuf : ∀ v ∈ S, ∀ v' ∈ S, OnLots C (negS C (law v)) (negS C (law v')) univ ![p, q]
      (fun i => -s (lev H G v i)) (fun i => -s (lev H G v' i)))
    (hF : ∀ v ∈ S, FreedomTest C compt (law v)) (hR : ∀ v ∈ S, RightsTest C (law v))
    (hfl : ∀ v ∈ S, ∀ t, Floor C t (law v) ↔ t ≤ min (min (H v) (G v)) M) :
    law l ∈ OrderOfDecision C id (left R) compt t ∧
      ∀ v ∈ S, m ≤ v → v < l → (law v ∈ OrderOfDecision C id (left R) compt t ↔
        s (G v) = 0 ∧ (Floor C t (law l) → Floor C t (law v))) := by
  have hmin : min m l = m := min_eq_left hml
  have hmax : max m l = l := max_eq_right hml
  have hLl := l_mem_left R
  have ns : ∀ v ∈ S, ∀ v' ∈ S, m ≤ v → v ≤ l → m ≤ v' → v' ≤ l → s (G v) ≤ s (G v') →
      ¬ SuperiorP C (negS C (law v')) (negS C (law v)) := by
    intro v hv v' hv' h1 h2 h3 h4 h5 hsup
    obtain ⟨φ, hφ, hlt⟩ := ((superiorP_iff (hsuf v' hv' v hv)).1 hsup).2
    simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one, hH v hv h1 h2, hH v' hv' h3 h4] at hlt
    nlinarith [mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg h5)) R.hq.le]
  have pS : ∀ v ∈ S, m ≤ v → v ≤ l → (s (G v) = 0 ∨ v = l) → SufferingTest C id (left R) (law v) := by
    rintro v hv h1 h2 hor _ ⟨v', ⟨hv', h3, h4⟩, rfl⟩ hsup
    rw [hmin] at h3; rw [hmax] at h4
    refine absurd hsup (ns v hv v' hv' h1 h2 h3 h4 ?_)
    rcases hor with h | rfl
    · rw [h]; exact hs0 _
    · rcases eq_or_lt_of_le h4 with e | e
      · rw [e]
      · exact hsa (R.rise _ hv' _ hv e).le
  have fl : ∀ v ∈ S, Floor C t (law v) → Floor C t (law l) := fun v hv h => by
    refine (hfl l R.hl t).2 (((hfl v hv t).1 h).trans (min_le_min_right M ?_))
    rcases eq_or_ne v l with rfl | hne
    · exact le_rfl
    · exact (R.lowest_lt hv hne).le
  have pl := pS l R.hl hml le_rfl (Or.inr rfl)
  constructor
  · refine ⟨hLl, ?_⟩
    rintro _ ⟨v', ⟨hv', -⟩, rfl⟩ ⟨-, P, hP, h1, h2⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h2 pl
    · exact h2 (hF _ R.hl)
    · exact h2 (hR _ R.hl)
    · exact h2 (fl v' hv' h1)
  · intro v hv h1 h2
    have hvl : law v ∈ left R := ⟨v, ⟨hv, by rw [hmin]; exact h1, by rw [hmax]; exact h2.le⟩, rfl⟩
    have hall : ∀ P ∈ odTests C id (left R) compt t, P (law v) → P (law l) := by
      intro P hP h
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact pl
      · exact hF _ R.hl
      · exact hR _ R.hl
      · exact fl v hv h
    constructor
    · rintro ⟨-, hn⟩
      have hd := hn _ hLl
      constructor
      · by_contra hpos
        have hpos : 0 < s (G v) := lt_of_le_of_ne (hs0 _) (Ne.symm hpos)
        have hGl := hst _ _ (R.rise _ hv _ R.hl h2) hpos
        have hfail : ¬ SufferingTest C id (left R) (law v) := by
          intro hS
          have hsup : SuperiorP C (negS C (law l)) (negS C (law v)) := by
            refine (superiorP_iff (hsuf l R.hl v hv)).2 (sup_of_le (LeakyTransfer.weights_nonneg R.hp R.hq)
              (fun i _ => ?_) (mem_univ 1) (by simpa using R.hq) ?_)
            · fin_cases i
              · simp [lev, hH v hv h1 h2.le, hH l R.hl hml le_rfl]
              · simp [lev]; exact hGl.le
            · simp [lev]; exact hGl
          have hw : PrefersP C (C.welfare (law v)) (C.welfare (law l)) := hS _ hLl hsup
          have := weak_iff_caps.1 ((prefersP_iff (R.gives v hv l R.hl)).1 hw) (min (H l) (G l))
          simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one] at this
          rw [min_eq_right (min_le_left (H l) (G l)), min_eq_right (min_le_right (H l) (G l))] at this
          have h5 := R.rise _ hv _ R.hl h2
          have h6 := R.left v hv h2
          rw [min_eq_right h6, min_eq_left h5.le] at this
          nlinarith [mul_pos R.hq (sub_pos.2 h5), mul_le_mul_of_nonneg_left (min_le_right (H v) (G l)) R.hp.le]
        exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inl rfl), pl, hfail⟩
      · intro h3
        by_contra hc
        exact hd ⟨hall, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), h3, hc⟩
    · rintro ⟨h3, h4⟩
      refine ⟨hvl, ?_⟩
      rintro _ ⟨v', ⟨hv', -⟩, rfl⟩ ⟨-, P, hP, h5, h6⟩
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · exact h6 (pS v hv h1 h2.le (Or.inl h3))
      · exact h6 (hF _ hv)
      · exact h6 (hR _ hv)
      · exact h6 (h4 (fl v' hv' h5))

end InContract

section Bequest

open LambdaRatiosIII

variable {W : World} {C : Contract W} {S : Set ℝ} {p q A σ k β ρ lam l v : ℝ} {law : ℝ → C.Law}

def Trade (β ρ : ℝ) : Set ℝ := {v | hm β ρ v ≤ 0 ∧ 0 ≤ gm β ρ v}

noncomputable def top (p q β ρ : ℝ) : ℝ := (p * (ρ * β - 1) + q * (ρ * β ^ 2)) / (2 * p * ρ + q * (2 * ρ * β + 1))

theorem top_equal (hp : 0 < p) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) :
    top p p β ρ = (ρ * β * (1 + β) - 1) / (2 * ρ * (1 + β) + 1) := by
  have h1 : 0 < 2 * ρ * (1 + β) + 1 := by positivity
  have h2 : 0 < 2 * p * ρ + p * (2 * ρ * β + 1) := by positivity
  unfold top; rw [div_eq_div_iff h2.ne' h1.ne']; ring

theorem top_no_transfer (hp : 0 < p) (hβ : 0 < β) : top p p β 0 = β * (1 * (-1 / β)) := by
  rw [top_equal hp le_rfl hβ.le]; field_simp; norm_num

theorem trade_no_transfer : Trade β 0 = Set.Iic 0 := by
  ext v; simp [Trade, hm, gm]

theorem band_trade (hlam : 0 < lam) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (h : BandF β ρ lam v) : v ∈ Trade β ρ := by
  obtain ⟨h1, h2⟩ := h
  have hh : hm β ρ v ≤ 0 := by
    by_contra hc; push Not at hc
    have : 0 ≤ gm β ρ v := by by_contra hg; push Not at hg; exact not_both hρ hβ ⟨hc, hg⟩
    nlinarith [mul_pos hlam hc]
  refine ⟨hh, ?_⟩
  by_contra hc; push Not at hc
  nlinarith [mul_neg_of_pos_of_neg hlam hc]

theorem den_pos (hp : 0 < p) (hq : 0 < q) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) : 0 < 2 * p * ρ + q * (2 * ρ * β + 1) := by
  positivity

theorem top_eq (hp : 0 < p) (hq : 0 < q) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) :
    p * hm β ρ (top p q β ρ) + q * gm β ρ (top p q β ρ) = 0 := by
  have h := (den_pos hp hq hρ hβ).ne'
  unfold hm gm top; field_simp; ring

theorem top_mem_band (hp : 0 < p) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hlam : 1 ≤ lam) : BandF β ρ lam (top p p β ρ) := by
  have h0 := top_eq hp hp hρ hβ
  have h1 : hm β ρ (top p p β ρ) + gm β ρ (top p p β ρ) = 0 := by
    have : p * (hm β ρ (top p p β ρ) + gm β ρ (top p p β ρ)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hp.ne'
  have h2 : hm β ρ (top p p β ρ) ≤ 0 := by
    by_contra hc; push Not at hc; exact not_both hρ hβ ⟨hc, by linarith⟩
  constructor <;> nlinarith

noncomputable def giver (A σ k β ρ v : ℝ) : ℝ := giverF A k β ρ v + σ

theorem bequest_shape (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hS : S ⊆ Trade β ρ)
    (hm : top p q β ρ ∈ S) (hl : l ∈ S) (hr : ∀ v ∈ S, l < v → heirF A k β ρ l ≤ giver A σ k β ρ l)
    (hle : ∀ v ∈ S, v < l → giver A σ k β ρ l ≤ heirF A k β ρ l) :
    Shape S p q (heirF A k β ρ) (giver A σ k β ρ) (top p q β ρ) l := by
  have hD := den_pos hp hq hρ hβ
  have hN : (2 * p * ρ + q * (2 * ρ * β + 1)) * top p q β ρ = p * (ρ * β - 1) + q * (ρ * β ^ 2) := by
    unfold top; field_simp
  have htot : ∀ v v', p * heirF A k β ρ v' + q * giver A σ k β ρ v' - (p * heirF A k β ρ v + q * giver A σ k β ρ v) =
      k * (v' - v) * ((2 * p * ρ + q * (2 * ρ * β + 1)) * (top p q β ρ - (v + v') / 2)) := by
    intro v v'
    have h1 := heirF_diff A k β ρ v v'
    have h2 := giverF_diff A k β ρ v v'
    have : p * heirF A k β ρ v' + q * giver A σ k β ρ v' - (p * heirF A k β ρ v + q * giver A σ k β ρ v) =
        p * (heirF A k β ρ v' - heirF A k β ρ v) + q * (giverF A k β ρ v' - giverF A k β ρ v) := by
      unfold giver; ring
    rw [this, h1, h2]; linear_combination (-(k * (v' - v))) * hN
  refine ⟨hp, hq, hm, hl, fun v hv v' hv' hlt => ?_, fun v hv v' hv' hlt => ?_, fun v _ v' _ hlt hle => ?_,
    fun v _ v' _ hlt hle => ?_, hr, hle⟩
  · have h1 := heirF_diff A k β ρ v v'
    have h2 : ρ * β - 1 - 2 * ρ * ((v + v') / 2) < 0 := by
      have h3 := (hS hv).1
      unfold LambdaRatiosIII.hm at h3
      rcases eq_or_lt_of_le hρ with e | e
      · rw [← e]; norm_num
      · nlinarith [mul_pos e (sub_pos.2 hlt)]
    nlinarith [mul_pos (mul_pos hk (sub_pos.2 hlt)) (neg_pos.2 h2)]
  · have h1 := giverF_diff A k β ρ v v'
    have h2 : 0 < ρ * β ^ 2 - (2 * ρ * β + 1) * ((v + v') / 2) := by
      have h3 := (hS hv').2
      unfold LambdaRatiosIII.gm at h3
      have h4 : 0 < 2 * ρ * β + 1 := by positivity
      nlinarith [mul_pos h4 (sub_pos.2 hlt)]
    have := mul_pos (mul_pos hk (sub_pos.2 hlt)) h2
    unfold giver; linarith
  · have := mul_pos (mul_pos hk (sub_pos.2 hlt)) (mul_pos hD (by linarith : 0 < top p q β ρ - (v + v') / 2))
    linarith [htot v v']
  · have := mul_pos (mul_pos hk (sub_pos.2 hlt)) (mul_pos hD (by linarith : 0 < (v + v') / 2 - top p q β ρ))
    linarith [htot v v']

structure Bequests (C : Contract W) (law : ℝ → C.Law) (S : Set ℝ) (p q A σ k β ρ l : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hk : 0 < k
  hρ : 0 ≤ ρ
  hβ : 0 ≤ β
  trade : S ⊆ Trade β ρ
  top_mem : top p q β ρ ∈ S
  l_mem : l ∈ S
  right : ∀ v ∈ S, l < v → heirF A k β ρ l ≤ giver A σ k β ρ l
  left : ∀ v ∈ S, v < l → giver A σ k β ρ l ≤ heirF A k β ρ l
  feasible : ∀ v ∈ S, law v ∈ C.feasible
  gives : ∀ v ∈ S, ∀ v' ∈ S, OnLots C (C.welfare (law v)) (C.welfare (law v')) univ ![p, q]
    (lev (heirF A k β ρ) (giver A σ k β ρ) v) (lev (heirF A k β ρ) (giver A σ k β ρ) v')

theorem Bequests.range (B : Bequests C law S p q A σ k β ρ l) :
    Range C law S p q (heirF A k β ρ) (giver A σ k β ρ) (top p q β ρ) l :=
  { bequest_shape B.hp B.hq B.hk B.hρ B.hβ B.trade B.top_mem B.l_mem B.right B.left with
    feasible := B.feasible, gives := B.gives }

theorem bequest_justified_iff (B : Bequests C law S p q A σ k β ρ l) (hv : v ∈ S) :
    C.JustifiedWithin (law '' S) (law v) ↔ min (top p q β ρ) l ≤ v ∧ v ≤ max (top p q β ρ) l :=
  justified_iff B.range hv

theorem bequest_level {a b : ℝ} (hab : a ≤ b) : ∃ l ∈ Set.Icc a b,
    (∀ v ∈ Set.Icc a b, l < v → heirF A k β ρ l ≤ giver A σ k β ρ l) ∧
      ∀ v ∈ Set.Icc a b, v < l → giver A σ k β ρ l ≤ heirF A k β ρ l := by
  refine level_exists hab (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
  · unfold heirF; fun_prop
  · unfold giver giverF heirF; fun_prop

end Bequest

section Return

open LeakyTransfer

variable {W : World} {C : Contract W} {p q o b P t : ℝ} {law : ℝ → C.Law}

theorem return_iff (hp : 0 < p) (hq : 0 < q) (hP : 0 < P) (hf : ∀ t ∈ Set.Icc 0 P, law t ∈ C.feasible)
    (hg : ∀ t ∈ Set.Icc 0 P, ∀ t' ∈ Set.Icc 0 P, OnLots C (C.welfare (law t)) (C.welfare (law t')) univ ![p, q]
      ![o - t, b + t] ![o - t', b + t']) (ht : t ∈ Set.Icc 0 P) :
    (q < p → (C.JustifiedWithin (law '' Set.Icc 0 P) (law t) ↔ t ≤ star o b 1 P)) ∧
      (p < q → (C.JustifiedWithin (law '' Set.Icc 0 P) (law t) ↔ star o b 1 P ≤ t)) ∧
      (p = q → (C.JustifiedWithin (law '' Set.Icc 0 P) (law t) ↔ t = star o b 1 P)) := by
  have hs0 : 0 ≤ star o b 1 P := star_nonneg
  have hsP : star o b 1 P ≤ P := star_le hP.le
  have hsh : ∀ m ∈ Set.Icc 0 P, (∀ v ∈ Set.Icc 0 P, ∀ v' ∈ Set.Icc 0 P, v < v' → v' ≤ m → p * v' < q * v' + (p * v - q * v)) →
      (∀ v ∈ Set.Icc 0 P, ∀ v' ∈ Set.Icc 0 P, v < v' → m ≤ v → q * v' + (p * v - q * v) < p * v') →
      Range C law (Set.Icc 0 P) p q (fun t => o - t) (fun t => b + t) m (star o b 1 P) := by
    intro m hm h1 h2
    refine ⟨⟨hp, hq, hm, ⟨hs0, hsP⟩, fun _ _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun v hv v' hv' h h' => ?_,
      fun v hv v' hv' h h' => ?_, fun v hv h => ?_, fun v hv h => ?_⟩, hf, hg⟩
    · show o - _ < o - _; linarith
    · show b + _ < b + _; linarith
    · have := h1 v hv v' hv' h h'; show p * (o - v) + q * (b + v) < p * (o - v') + q * (b + v'); linarith
    · have := h2 v hv v' hv' h h'; show p * (o - v') + q * (b + v') < p * (o - v) + q * (b + v); linarith
    · have := at_star (A := o) (B := b) one_pos (h.trans_le hv.2)
      show o - star o b 1 P ≤ b + star o b 1 P; linarith
    · have := below_star (A := o) (B := b) one_pos (hv.1.trans_lt h) le_rfl
      show b + star o b 1 P ≤ o - star o b 1 P; linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [justified_iff (hsh 0 ⟨le_rfl, hP.le⟩ (fun v hv v' _ h1 h2 => absurd (hv.1.trans_lt h1) (not_lt.2 h2))
      fun v _ v' _ h1 _ => by nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1)]) ht, min_eq_left hs0, max_eq_right hs0]
    exact and_iff_right ht.1
  · rw [justified_iff (hsh P ⟨hP.le, le_rfl⟩ (fun v _ v' _ h1 _ => by nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1)])
      fun v _ v' hv' h1 h2 => absurd (h2.trans_lt h1) (not_lt.2 hv'.2)) ht, min_eq_right hsP, max_eq_left hsP]
    exact and_iff_left ht.2
  · refine justified_iff_of_no_loss (T := t) (S := Set.Icc 0 P) (p := p) (q := q) (A := o) (B := b) (k := 1) (M := P)
      ⟨hp, hq, one_pos, fun _ h => h, ⟨hs0, hsP⟩, hf, fun t ht t' ht' => ?_⟩ (by rw [h, mul_one]) ht
    simpa [LeakyTransfer.lev] using hg t ht t' ht'

end Return

section Regions

variable {W : World} {C : Contract W} {p c d t : ℝ} {law : ℝ → C.Law}

noncomputable def rich (c d t : ℝ) : ℝ := c + d + 1 / 2 - d * t - t ^ 2 / 2

noncomputable def poor (c d t : ℝ) : ℝ := c - d + 1 / 2 + d * t - t ^ 2 / 2

structure Regions (C : Contract W) (law : ℝ → C.Law) (p c d : ℝ) : Prop where
  hp : 0 < p
  hd : 0 < d
  feasible : ∀ t ∈ Set.Icc (0 : ℝ) 1, law t ∈ C.feasible
  gives : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, OnLots C (C.welfare (law t)) (C.welfare (law t')) univ
    ![p, p] (lev (rich c d) (poor c d) t) (lev (rich c d) (poor c d) t')

theorem up_to {t : ℝ} (ht : t ∈ Set.Icc 0 (min d 1)) : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩

variable (E : Regions C law p c d)
include E

theorem Regions.range : Range C law (Set.Icc 0 (min d 1)) p p (rich c d) (poor c d) 0 (min d 1) := by
  have h0 : 0 ≤ min d 1 := le_min E.hd.le zero_le_one
  have hd := E.hd
  refine ⟨⟨E.hp, E.hp, ⟨le_rfl, h0⟩, ⟨h0, le_rfl⟩, fun v hv v' hv' h => ?_, fun v hv v' hv' h => ?_,
    fun v hv v' hv' h h' => absurd (hv.1.trans_lt h) (not_lt.2 h'), fun v hv v' hv' h _ => ?_,
    fun v hv h => absurd hv.2 (not_le.2 h), fun v hv h => ?_⟩, fun v hv => E.feasible v (up_to hv),
    fun v hv v' hv' => E.gives v (up_to hv) v' (up_to hv')⟩
  · unfold rich; nlinarith [mul_pos hd (sub_pos.2 h), hv.1]
  · have : v' ≤ d := hv'.2.trans (min_le_left _ _)
    unfold poor; nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < d - (v + v') / 2)]
  · unfold rich poor; nlinarith [E.hp, mul_pos E.hp (by nlinarith [hv.1] : 0 < v' ^ 2 - v ^ 2)]
  · have : min d 1 ≤ 1 := min_le_right _ _
    unfold rich poor; nlinarith [mul_nonneg hd.le (sub_nonneg.2 this)]

theorem regions_iff (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    C.JustifiedWithin (law '' Set.Icc 0 1) (law t) ↔ t ≤ min d 1 := by
  have hd := E.hd
  have R := E.range
  constructor
  · intro h
    refine le_min (not_lt.1 fun hlt => ?_) ht.2
    have hdm : d ∈ Set.Icc (0 : ℝ) 1 := ⟨hd.le, hlt.le.trans ht.2⟩
    refine h.2.2 _ (E.feasible d hdm) ⟨d, hdm, rfl⟩ ((superior_iff (E.gives d hdm t ht)).2 (sup_of_le
      (LeakyTransfer.weights_nonneg E.hp E.hp) (fun i _ => ?_) (mem_univ 0) (by simpa using E.hp) ?_))
    · fin_cases i <;> simp [lev, rich, poor] <;> nlinarith
    · simp [lev, rich]; nlinarith
  · intro h
    have hj := (justified_iff R (v := t) ⟨ht.1, h⟩).2 (by
      rw [min_eq_left R.hl.1, max_eq_right R.hl.1]; exact ⟨ht.1, h⟩)
    refine ⟨E.feasible t ht, ⟨t, ht, rfl⟩, ?_⟩
    rintro _ - ⟨t', ht', rfl⟩ hs
    rcases le_or_gt t' (min d 1) with h1 | h1
    · exact hj.2.2 _ (E.feasible t' ht') ⟨t', ⟨ht'.1, h1⟩, rfl⟩ hs
    · have := ((superior_iff (E.gives t' ht' t ht)).1 hs).1.mean
      simp only [Fin.sum_univ_two, lev, Matrix.cons_val_zero, Matrix.cons_val_one, rich, poor] at this
      nlinarith [mul_pos E.hp (by nlinarith [ht.1] : 0 < t' ^ 2 - t ^ 2)]

theorem regions_kept {compt : C.State → W.Being → Prop} {s : ℝ → ℝ} {M x : ℝ} (hs0 : ∀ x, 0 ≤ s x) (hsa : Antitone s)
    (hst : ∀ x y, x < y → 0 < s x → s y < s x) (hr : s (rich c d (min d 1)) = 0)
    (hsuf : ∀ t ∈ Set.Icc 0 (min d 1), ∀ t' ∈ Set.Icc 0 (min d 1), OnLots C (negS C (law t)) (negS C (law t')) univ
      ![p, p] (fun i => -s (lev (rich c d) (poor c d) t i)) (fun i => -s (lev (rich c d) (poor c d) t' i)))
    (hF : ∀ t ∈ Set.Icc 0 (min d 1), FreedomTest C compt (law t))
    (hR : ∀ t ∈ Set.Icc 0 (min d 1), RightsTest C (law t))
    (hfl : ∀ t ∈ Set.Icc 0 (min d 1), ∀ x, Floor C x (law t) ↔ x ≤ min (min (rich c d t) (poor c d t)) M)
    (hM : M ≤ poor c d 0) (hx : x ≤ M) (ht : t ∈ Set.Icc 0 (min d 1)) :
    law t ∈ OrderOfDecision C id (left E.range) compt x ↔ t = min d 1 ∨ s (poor c d t) = 0 := by
  have R := E.range
  obtain ⟨h1, h2⟩ := kept_deprived (compt := compt) (t := x) E.range R.hl.1 hs0 hsa hst (fun v hv _ h => by
    rcases eq_or_lt_of_le h with e | e
    · rw [e]; exact hr
    · exact le_antisymm (hr ▸ hsa (R.fall v hv _ R.hl e).le) (hs0 _)) hsuf hF hR hfl
  rcases eq_or_lt_of_le ht.2 with e | hlt
  · rw [e]; exact iff_of_true h1 (Or.inl rfl)
  · rw [h2 t ht ht.1 hlt]
    refine ⟨fun h => Or.inr h.1, fun h => ⟨h.resolve_left hlt.ne, fun _ => (hfl t ht x).2 (le_min ?_ hx)⟩⟩
    have h3 : poor c d 0 ≤ poor c d t := by
      rcases eq_or_lt_of_le ht.1 with e | e
      · rw [← e]
      · exact (R.rise 0 R.hm t ht e).le
    have h4 : poor c d t ≤ rich c d t := by
      have := ht.2.trans (min_le_right _ _)
      unfold poor rich; nlinarith [mul_nonneg E.hd.le (sub_nonneg.2 this)]
    exact le_min (hx.trans (hM.trans (h3.trans h4))) (hx.trans (hM.trans h3))

end Regions

namespace Example

open Checks.TwoOffices (world)
open LambdaRatiosIII

theorem small_lots {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop} {u v : Fin 3 → Fin 5 → ℝ}
    {x y : Fin 2 → ℝ} (hu0 : ∀ s, u s 0 = x 0) (hu1 : ∀ s, u s 1 = x 1) (hv0 : ∀ s, v s 0 = y 0)
    (hv1 : ∀ s, v s 1 = y 1) (ho : ∀ s b, b ≠ 0 → b ≠ 1 → u s b = v s b) :
    OnLots (SmallTable.mk w free) u v univ ![3, 3] x y := by
  refine ⟨fun _ => 1, fun _ φ => ∑ s : Fin 3, (φ (v s 2) + φ (v s 3) + φ (v s 4)), Filter.Eventually.of_forall fun T =>
    ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  · rw [SmallTable.valueP_eq]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, hu0, hu1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [ho 0 2 (by decide) (by decide), ho 0 3 (by decide) (by decide), ho 0 4 (by decide) (by decide),
      ho 1 2 (by decide) (by decide), ho 1 3 (by decide) (by decide), ho 1 4 (by decide) (by decide),
      ho 2 2 (by decide) (by decide), ho 2 3 (by decide) (by decide), ho 2 4 (by decide) (by decide)]
    ring
  · rw [SmallTable.valueP_eq]
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, hv0, hv1, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

noncomputable abbrev Hr : ℝ → ℝ := heirF 0 1 (1 / 2) 2

noncomputable abbrev Gv : ℝ → ℝ := giver 0 5 1 (1 / 2) 2

noncomputable def wB (o v : ℝ) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then Hr v else if b = 1 then Gv v else o

theorem lv0 (o v : ℝ) (s : Fin 3) : wB o v s 0 = Hr v := by simp [wB]
theorem lv1 (o v : ℝ) (s : Fin 3) : wB o v s 1 = Gv v := by simp [wB]

noncomputable abbrev cB (o : ℝ) : Contract world := SmallTable.mk (wB o)

noncomputable abbrev Sb : Set ℝ := Set.Icc (1 / 22) (1 / 10)

theorem band_is (v : ℝ) : BandF (1 / 2) 2 2 v ↔ v ∈ Sb := by
  rw [bandF_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num

theorem heir_eq (v : ℝ) : Hr v = 1 / 2 - 2 * v ^ 2 := by unfold Hr heirF; ring
theorem giver_eq (v : ℝ) : Gv v = 41 / 8 + v / 2 - 3 / 2 * v ^ 2 := by unfold Gv giver giverF heirF; ring

theorem bequests (o : ℝ) : Bequests (cB o) (fun v => v) Sb 3 3 0 5 1 (1 / 2) 2 (1 / 22) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun v hv => ?_, ?_, ⟨le_rfl, by norm_num⟩,
    fun _ _ _ => ?_, fun v hv h => absurd hv.1 (not_le.2 h), fun _ _ => Set.mem_univ _, fun v _ v' _ => ?_⟩
  · exact band_trade (by norm_num : (0 : ℝ) < 2) (by norm_num) (by norm_num) ((band_is v).2 hv)
  · unfold top; constructor <;> norm_num
  · have h1 := heir_eq (1 / 22); have h2 := giver_eq (1 / 22)
    unfold Hr at h1; unfold Gv at h2; rw [h1, h2]; norm_num
  · refine small_lots (lv0 o v) (lv1 o v) (lv0 o v') (lv1 o v') fun s b h0 h1 => ?_
    show wB o v s b = wB o v' s b; simp [wB, h0, h1]

theorem top_is : top 3 3 (1 / 2) 2 = 1 / 14 := by unfold top; norm_num

theorem results {o : ℝ} (ho : 0 ≤ o) :
    (∀ v ∈ Sb, (cB o).JustifiedWithin Sb v ↔ v ≤ 1 / 14) ∧ (cB o).Superior (1 / 14 : ℝ) (1 / 10 : ℝ) ∧
      Sustainable.SustainableOn (cB o) Sb (min (Hr (1 / 22)) o) ∧
      (1 / 22 : ℝ) ∈ OrderOfDecision (cB o) id {v | (cB o).JustifiedWithin Sb v} (fun _ _ => True) (min (Hr (1 / 22)) o) ∧
      (∀ v ∈ Sb, v ≤ 1 / 14 → v ≠ 1 / 22 → (v ∈ OrderOfDecision (cB o) id {v | (cB o).JustifiedWithin Sb v}
        (fun _ _ => True) (min (Hr (1 / 22)) o) ↔ o ≤ Hr v)) ∧
      (Hr (1 / 22) ≤ o → OrderOfDecision (cB o) id {v | (cB o).JustifiedWithin Sb v} (fun _ _ => True)
        (min (Hr (1 / 22)) o) = {(1 / 22 : ℝ)}) := by
  have B := bequests o
  have R := B.range
  rw [top_is] at R
  have hS : ((fun v => v : ℝ → (cB o).Law) '' Sb) = Sb := Set.image_id' _
  have hj : ∀ v ∈ Sb, (cB o).JustifiedWithin Sb v ↔ v ≤ 1 / 14 := by
    intro v hv
    have := justified_iff R hv
    rw [hS] at this
    rw [this, min_eq_right (by norm_num), max_eq_left (by norm_num)]
    exact and_iff_right hv.1
  have hleft : left R = {v | (cB o).JustifiedWithin Sb v} := by rw [left_eq, hS]
  have hlow : ∀ v ∈ Sb, 0 ≤ Hr v ∧ Hr v ≤ Gv v := fun v hv => by
    rw [heir_eq, giver_eq]; obtain ⟨h1, h2⟩ := hv; constructor <;> nlinarith
  have hpos : ∀ v ∈ Sb, ∀ s b, 0 ≤ wB o v s b := fun v hv s b => by
    have := hlow v hv; unfold wB; split_ifs <;> linarith
  have hfl : ∀ v ∈ Sb, ∀ t, Floor (cB o) t v ↔ t ≤ min (min (Hr v) (Gv v)) o := by
    intro v hv t
    rw [min_eq_left (hlow v hv).2]
    constructor
    · intro h
      have h0 : t ≤ wB o v 0 0 := h (0 : Fin 3) (0 : Fin 5)
      have h2 : t ≤ wB o v 0 2 := h (0 : Fin 3) (2 : Fin 5)
      simp only [wB, ite_true] at h0
      exact le_min h0 (by simpa [wB] using h2)
    · intro h s b
      show t ≤ wB o v s b
      have h1 := h.trans (min_le_left _ _); have h2 := h.trans (min_le_right _ _)
      unfold wB; split_ifs
      · exact h1
      · exact h1.trans (hlow v hv).2
      · exact h2
  have hmem : ∀ a ∈ left R, a ∈ Sb := by rintro _ ⟨v, ⟨hv, -⟩, rfl⟩; exact hv
  have ts : ∀ a ∈ left R, ∀ b ∈ left R, (SufferingTest (cB o) id (left R) a ↔ SufferingTest (cB o) id (left R) b) :=
    fun a ha b hb => by
      have h0 : ∀ a ∈ left R, ∀ b ∈ left R, negS (cB o) a = negS (cB o) b := fun a ha b hb => by
        rw [SmallTable.negS_zero (hpos a (hmem a ha)), SmallTable.negS_zero (hpos b (hmem b hb))]
      exact iff_of_true (MenuModels.suff_const h0 ha) (MenuModels.suff_const h0 hb)
  have tf : ∀ a ∈ left R, ∀ b ∈ left R, (FreedomTest (cB o) (fun _ _ => True) a ↔ FreedomTest (cB o) (fun _ _ => True) b) :=
    fun a _ b _ => iff_of_true (freedomTest_of_free _ fun _ _ => trivial) (freedomTest_of_free _ fun _ _ => trivial)
  have tr : ∀ a ∈ left R, ∀ b ∈ left R, (RightsTest (cB o) a ↔ RightsTest (cB o) b) :=
    fun a _ b _ => iff_of_true (SmallTable.rights a) (SmallTable.rights b)
  have hmn : min (Hr (1 / 22)) (Gv (1 / 22)) = Hr (1 / 22) := min_eq_left (hlow _ ⟨le_rfl, by norm_num⟩).2
  have ht : min (Hr (1 / 22)) o = min (min (Hr (1 / 22)) (Gv (1 / 22))) o := by rw [hmn]
  obtain ⟨k1, k2⟩ := kept_iff R (M := o) hfl ht ts tf tr
  rw [hleft] at k1 k2
  refine ⟨hj, ?_, ?_, k1, fun v hv h1 h2 => ?_, fun h => ?_⟩
  · refine (superior_iff (B.gives (1 / 14) ⟨by norm_num, by norm_num⟩ (1 / 10) ⟨by norm_num, le_rfl⟩)).2 ?_
    have := above R.toShape (by norm_num) (v := 1 / 10) ⟨by norm_num, le_rfl⟩ (by norm_num)
    exact this
  · have := LevelRange.sustainable R hfl
    rwa [hS, hmn] at this
  · rw [← min_eq_left (hlow v hv).2]
    exact k2 v hv (by rw [min_eq_right (by norm_num)]; exact hv.1) (by rw [max_eq_left (by norm_num)]; exact h1) h2
  · have := kept_alone R hfl ht (by rw [hmn]; exact h) ts tf tr
    rwa [hleft] at this

end Example

end Lex.LevelRange
