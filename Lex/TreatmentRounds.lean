import Lex.InfoGuarantee
import Lex.EvenDivision
import Lex.RegCivil

namespace Lex.TreatmentRounds

open Finset Contract

section Rounds

variable {T P : Type*} [Fintype T] {v : T → P → ℝ} {f : T → P}

def Best (v : T → P → ℝ) (f : T → P) : Prop :=
  Function.Injective f ∧ ∀ g : T → P, Function.Injective g → ∑ t, v t (g t) ≤ ∑ t, v t (f t)

theorem some_treatment_first [Finite P] (hf : Best v f) {S : Finset T} (hS : S.Nonempty) :
    ∃ t ∈ S, ∀ p, (∀ t' ∉ S, f t' ≠ p) → v t p ≤ v t (f t) := by
  classical
  by_contra hc
  push Not at hc
  have hg : ∀ t, ∃ p, (t ∈ S → (∀ t' ∉ S, f t' ≠ p) ∧ v t (f t) < v t p) := fun t => by
    by_cases h : t ∈ S
    · obtain ⟨p, h1, h2⟩ := hc t h; exact ⟨p, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨f t, fun h' => absurd h' h⟩
  choose g hg using hg

  have held : ∀ t ∈ S, ∃ t', f t' = g t := by
    intro t ht
    by_contra hn
    push Not at hn
    have hinj : Function.Injective (Function.update f t (g t)) := by
      intro a b hab
      by_cases ha : a = t <;> by_cases hb : b = t
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab; exact absurd hab.symm (hn b)
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab; exact absurd hab (hn a)
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab; exact hf.1 hab
    refine absurd (hf.2 _ hinj) (not_le.2 (Finset.sum_lt_sum (fun a _ => ?_) ⟨t, mem_univ _, ?_⟩))
    · by_cases ha : a = t
      · rw [ha, Function.update_self]; exact (hg t ht).2.le
      · rw [Function.update_of_ne ha]
    · rw [Function.update_self]; exact (hg t ht).2
  have hh : ∀ t, ∃ t', if t ∈ S then f t' = g t else t' = t := fun t => by
    by_cases h : t ∈ S
    · obtain ⟨t', h'⟩ := held t h; exact ⟨t', by rw [ite_eq_left h]; exact h'⟩
    · exact ⟨t, by rw [ite_eq_right h]⟩
  choose h hh using hh
  have hin : ∀ t ∈ S, f (h t) = g t ∧ h t ∈ S := fun t ht => by
    have h1 := hh t
    rw [ite_eq_left ht] at h1
    refine ⟨h1, ?_⟩
    by_contra hn
    exact (hg t ht).1 (h t) hn h1
  have hout : ∀ t ∉ S, h t = t := fun t ht => by have h1 := hh t; rwa [ite_eq_right ht] at h1

  obtain ⟨t₀, ht₀⟩ := hS
  have orb : ∀ n, h^[n] t₀ ∈ S := fun n => by
    induction n with
    | zero => exact ht₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hin _ ih).2
  obtain ⟨c, hcS, hcp⟩ : ∃ c ∈ S, c ∈ Function.periodicPts h := by
    obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n => h^[n] t₀
    wlog hmn : m < n generalizing m n
    · exact this n m hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hmn) hne.symm)
    refine ⟨h^[m] t₀, orb m, n - m, Nat.sub_pos_of_lt hmn, ?_⟩
    show h^[n - m] (h^[m] t₀) = h^[m] t₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le]
    exact he.symm

  let k : T → T := fun t => if t ∈ Function.periodicPts h then h t else t
  have hk1 : ∀ t ∈ Function.periodicPts h, k t = h t := fun t ht => ite_eq_left ht
  have hk2 : ∀ t ∉ Function.periodicPts h, k t = t := fun t ht => ite_eq_right ht
  have hbij := Function.bijOn_periodicPts h
  have kinj : Function.Injective k := by
    intro a b hab
    by_cases ha : a ∈ Function.periodicPts h <;> by_cases hb : b ∈ Function.periodicPts h
    · rw [hk1 a ha, hk1 b hb] at hab; exact hbij.injOn ha hb hab
    · rw [hk1 a ha, hk2 b hb] at hab; exact absurd (hab ▸ hbij.mapsTo ha) hb
    · rw [hk2 a ha, hk1 b hb] at hab; exact absurd (hab ▸ hbij.mapsTo hb) ha
    · rwa [hk2 a ha, hk2 b hb] at hab
  refine absurd (hf.2 (f ∘ k) (hf.1.comp kinj)) (not_le.2 (Finset.sum_lt_sum (fun t _ => ?_) ⟨c, mem_univ _, ?_⟩))
  · show v t (f t) ≤ v t (f (k t))
    by_cases ht : t ∈ Function.periodicPts h
    · rw [hk1 t ht]
      by_cases hs : t ∈ S
      · rw [(hin t hs).1]; exact (hg t hs).2.le
      · rw [hout t hs]
    · rw [hk2 t ht]
  · show v c (f c) < v c (f (k c))
    rw [hk1 c hcp, (hin c hcS).1]; exact (hg c hcS).2

theorem ranked_one_by_one [Finite P] (hf : Best v f) :
    ∃ r : T → ℕ, Function.Injective r ∧ ∀ t p, (∀ t', r t' < r t → f t' ≠ p) → v t p ≤ v t (f t) := by
  classical
  have key : ∀ n, ∀ S : Finset T, S.card = n → ∃ r : T → ℕ, Set.InjOn r S ∧
      ∀ t ∈ S, ∀ p, (∀ t' ∉ S, f t' ≠ p) → (∀ t' ∈ S, r t' < r t → f t' ≠ p) → v t p ≤ v t (f t) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      rw [Finset.card_eq_zero] at hS
      exact ⟨fun _ => 0, by simp [hS], fun t ht => by simp [hS] at ht⟩
    | succ n ih =>
      intro S hS
      obtain ⟨t₀, ht₀, h0⟩ := some_treatment_first hf (Finset.card_pos.1 (by omega) : S.Nonempty)
      obtain ⟨r, hr, h1⟩ := ih (S.erase t₀) (by rw [Finset.card_erase_of_mem ht₀]; omega)
      refine ⟨fun t => if t = t₀ then 0 else r t + 1, fun a ha b hb hab => ?_, fun t ht p hp hp' => ?_⟩
      · by_cases ea : a = t₀ <;> by_cases eb : b = t₀
        · rw [ea, eb]
        · simp [ea, eb] at hab
        · simp [ea, eb] at hab
        · simp only [ea, eb, ite_false, Nat.add_right_cancel_iff] at hab
          exact hr (by simpa [ea] using ha) (by simpa [eb] using hb) hab
      · by_cases e : t = t₀
        · rw [e]; exact h0 p hp
        · refine h1 t (Finset.mem_erase.2 ⟨e, ht⟩) p (fun t' ht' => ?_) fun t' ht' hlt => ?_
          · by_cases e' : t' = t₀
            · rw [e']; exact hp' t₀ ht₀ (by simp [e])
            · exact hp t' fun h => ht' (Finset.mem_erase.2 ⟨e', h⟩)
          · obtain ⟨e', h'⟩ := Finset.mem_erase.1 ht'
            exact hp' t' h' (by simp [e, e', hlt])
  obtain ⟨r, hr, h⟩ := key _ univ rfl
  exact ⟨r, fun a b hab => hr (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab,
    fun t p hp => h t (mem_univ t) p (fun t' ht' => absurd (mem_univ t') ht') fun t' _ => hp t'⟩

theorem order_matters :
    Best (![![10, 9], ![8, 1]] : Fin 2 → Fin 2 → ℝ) ![1, 0] ∧
      (∀ p, (![![10, 9], ![8, 1]] : Fin 2 → Fin 2 → ℝ) 0 p ≤ (![![10, 9], ![8, 1]] : Fin 2 → Fin 2 → ℝ) 0 0) ∧
      ∑ t, (![![10, 9], ![8, 1]] : Fin 2 → Fin 2 → ℝ) t (![0, 1] t) = 11 ∧
      ∑ t, (![![10, 9], ![8, 1]] : Fin 2 → Fin 2 → ℝ) t (![1, 0] t) = 17 := by
  refine ⟨⟨by decide, fun g hg => ?_⟩, fun p => by fin_cases p <;> norm_num, by simp [Fin.sum_univ_two]; norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩
  have h01 : g 0 ≠ g 1 := fun h => absurd (hg h) (by decide)
  have h0 : g 0 = 0 ∨ g 0 = 1 := by omega
  have h1 : g 1 = 0 ∨ g 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [Fin.sum_univ_two, h0, h1] at h01 ⊢; norm_num

end Rounds

section Total

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Finset W.Being} {role : C.State → W.Being → ι} {B : C.Law → ι → ℝ} {a b : C.Law}

theorem mean_of_places {l : C.Law} {s : C.State} {x : W.Being}
    (hw : ∀ s', C.welfare l s' x = B l (role s' x))
    (hu : ∀ i, C.classSum (fun s' => if role s' x = i then (1 : ℝ) else 0) s = C.classWeight s / Fintype.card ι) :
    C.conductPart (C.welfare l) s x = (∑ i, B l i) / Fintype.card ι := by
  have e : C.classSum (fun s' => C.welfare l s' x) s =
      ∑ i, B l i * C.classSum (fun s' => if role s' x = i then (1 : ℝ) else 0) s := by
    unfold classSum
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hw s', Finset.sum_eq_single (role s' x)]
    · rw [ite_eq_left rfl]; ring
    · intro i _ hi; rw [ite_eq_right (Ne.symm hi)]; ring
    · intro h; exact absurd (mem_univ _) h
  rw [conductPart_eq, e]
  simp only [hu]
  rw [← Finset.sum_mul, div_eq_iff (C.classWeight_pos s).ne']
  ring

theorem by_total [Nonempty C.State] (hG : G.Nonempty) (hcap : ∀ x ∈ G, cap x) (hw : ∀ l, ∀ x ∈ G, ∀ s, C.welfare l s x = B l (role s x))
    (hu : ∀ s, ∀ x ∈ G, ∀ i,
      C.classSum (fun s' => if role s' x = i then (1 : ℝ) else 0) s = C.classWeight s / Fintype.card ι)
    (ho : ∀ x ∉ G, ∀ s, C.welfare b s x ≤ C.welfare a s x) (ht : ∑ i, B b i < ∑ i, B a i) : C.SuperiorAPG cap a b := by
  obtain ⟨x₀, hx₀⟩ := hG
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hn : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨role s₀ x₀⟩
    exact_mod_cast Fintype.card_pos
  have hlt : ∀ s, ∀ x ∈ G, C.conductPart (C.welfare b) s x < C.conductPart (C.welfare a) s x := fun s x hx => by
    rw [mean_of_places (hw b x hx) (hu s x hx), mean_of_places (hw a x hx) (hu s x hx)]
    exact div_lt_div_of_pos_right ht hn
  refine RegCivil.superiorAPG_of_classMeans (fun x _ s => ?_) (fun x hx s => ?_) ⟨s₀, x₀, ?_⟩
  · by_cases h : x ∈ G
    · exact (hlt s x h).le
    · refine RegCivil.conductPart_le_of_classSum_diff ?_
      unfold classSum
      exact Finset.sum_nonneg fun s' _ => mul_nonneg (C.prob_pos s').le (sub_nonneg.2 (ho x h s'))
  · exact ho x (fun h => hx (hcap x h)) s
  · unfold apgProfile
    rw [ite_eq_left (hcap x₀ hx₀), ite_eq_left (hcap x₀ hx₀)]
    exact hlt s₀ x₀ hx₀

def place {T : Type*} [Fintype T] (u : ι → ℝ) (v : T → ι → ℝ) (f : T → ι) (i : ι) : ℝ :=
  u i + ∑ t, if f t = i then v t i else 0

theorem sum_place {T : Type*} [Fintype T] (u : ι → ℝ) (v : T → ι → ℝ) (f : T → ι) :
    ∑ i, place u v f i = ∑ i, u i + ∑ t, v t (f t) := by
  unfold place
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (f t)]
  · rw [ite_eq_left rfl]
  · intro i _ hi; rw [ite_eq_right (Ne.symm hi)]
  · intro h; exact absurd (mem_univ _) h

theorem greatest_total_superior [Nonempty C.State] {T : Type*} [Fintype T] {u : ι → ℝ} {v : T → ι → ℝ} {f : C.Law → T → ι} (hG : G.Nonempty)
    (hcap : ∀ x ∈ G, cap x) (hw : ∀ l, ∀ x ∈ G, ∀ s, C.welfare l s x = place u v (f l) (role s x))
    (hu : ∀ s, ∀ x ∈ G, ∀ i,
      C.classSum (fun s' => if role s' x = i then (1 : ℝ) else 0) s = C.classWeight s / Fintype.card ι)
    (ho : ∀ x ∉ G, ∀ s, C.welfare b s x ≤ C.welfare a s x) (ht : ∑ t, v t (f b t) < ∑ t, v t (f a t)) :
    C.SuperiorAPG cap a b :=
  by_total (B := fun l => place u v (f l)) hG hcap hw hu ho (by simp only [sum_place]; linarith)

end Total

namespace Model

open InfoGuarantee

noncomputable def u : Fin 4 → ℝ := ![0, 0, 5, 5]
noncomputable def v : Fin 2 → Fin 4 → ℝ := ![![10, 9, 0, 0], ![8, 1, 0, 0]]

def f (l : Bool) : Fin 2 → Fin 4 := if l then ![1, 0] else ![0, 1]

noncomputable abbrev cT : Contract Worlds.Space4.sw :=
  natC (Equiv.Perm (Fin 4)) (fun _ => 1) (fun _ => one_pos) Bool Set.univ fun l σ b => place u v (f l) (σ b)

theorem perm_uniform (x i : Fin 4) : (∑ e : Equiv.Perm (Fin 4), if e x = i then (1 : ℝ) else 0) =
    (∑ _e : Equiv.Perm (Fin 4), (1 : ℝ)) / 4 := by
  have h3 : ∑ y : Fin 4, ∑ e : Equiv.Perm (Fin 4), (if e y = i then (1 : ℝ) else 0) = ∑ _e : Equiv.Perm (Fin 4), (1 : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro y _ hy; rw [ite_eq_right]; intro h; exact hy (by rw [← h]; simp)
    · intro h; exact absurd (mem_univ _) h
  have h4 : ∀ y : Fin 4, ∑ e : Equiv.Perm (Fin 4), (if e y = i then (1 : ℝ) else 0) =
      ∑ e : Equiv.Perm (Fin 4), (if e x = i then (1 : ℝ) else 0) := fun y =>
    EvenDivision.sum_perm_const (σ := fun j => if j = i then (1 : ℝ) else 0) y x
  rw [Finset.sum_congr rfl fun y _ => h4 y, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rw [← h3]; push_cast; ring

section Nat

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {L : Type} {F : Set L} {w : L → Ω → Worlds.Space4.B4 → ℝ}

theorem class_eq (s : Fin 4 × Ω) : (natC Ω (fun _ => 1) (fun _ => one_pos) L F w).conductClass s =
    (Finset.univ : Finset (Fin 4 × Ω)).filter (fun s' => s'.1 = s.1) := by
  ext s'
  simp only [conductClass, Finset.mem_filter]
  exact and_congr_right fun _ => conduct_eq_iff (fun _ => one_pos) s s'

theorem classWeight_nat (s : Fin 4 × Ω) :
    (natC Ω (fun _ => 1) (fun _ => one_pos) L F w).classWeight s = ∑ _ω : Ω, (1 : ℝ) := by
  unfold classWeight; rw [class_eq]; exact sum_class s.1 fun _ => (1 : ℝ)

theorem classSum_nat (s : Fin 4 × Ω) (g : Ω → ℝ) :
    (natC Ω (fun _ => 1) (fun _ => one_pos) L F w).classSum (fun s' : Fin 4 × Ω => g s'.2) s = ∑ ω, g ω := by
  unfold classSum; rw [class_eq]
  exact (Finset.sum_congr rfl fun s' _ => one_mul _).trans (sum_class s.1 g)

end Nat

theorem uniform (s : Fin 4 × Equiv.Perm (Fin 4)) (x i : Fin 4) :
    cT.classSum (fun s' : Fin 4 × Equiv.Perm (Fin 4) => if s'.2 x = i then (1 : ℝ) else 0) s = cT.classWeight s / 4 := by
  rw [classWeight_nat, ← perm_uniform x i]
  exact classSum_nat s fun e => if e x = i then (1 : ℝ) else 0

theorem together_superior : cT.SuperiorAPG (fun _ => True) (true : Bool) (false : Bool) := by
  have : Nonempty cT.State := ⟨((0 : Fin 4), (1 : Equiv.Perm (Fin 4)))⟩
  refine greatest_total_superior (C := cT) (G := (Finset.univ : Finset (Fin 4)))
    (role := fun (s : Fin 4 × Equiv.Perm (Fin 4)) (x : Fin 4) => s.2 x) (u := u) (v := v) (f := f)
    ⟨(0 : Fin 4), mem_univ _⟩ (fun _ _ => trivial) (fun _ _ _ _ => rfl) (fun s x _ i => ?_)
    (fun x hx => absurd (mem_univ x) hx) ?_
  · rw [Fintype.card_fin]; exact_mod_cast uniform s x i
  · simp [Fin.sum_univ_two, v, f]; norm_num

end Model

end Lex.TreatmentRounds
