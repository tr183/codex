import Lex.UnequalPayers
import Lex.OrdinalSuffering
import Lex.GoodsAgainstSuffering

namespace Lex.WhoPaysCheck

open Finset Contract FiniteLots

section OneLevel

variable {p r s₀ s₁ t₀ t₁ : ℝ}

def without (s₀ s₁ : ℝ) : Fin 3 → ℝ := ![-s₀, -s₁, -s₁]

def withCheck (t₀ t₁ : ℝ) : Fin 3 → ℝ := ![-t₀, -t₀, -t₁]

def chances (p r : ℝ) : Fin 3 → ℝ := ![1 - p, p - r, r]

theorem check_lottery_iff (hr : 0 < r) (hrp : r < p) (hp : p < 1) (hs : s₀ ≤ s₁) (h0 : s₀ ≤ t₀) (ht : t₀ ≤ t₁) :
    Weak univ (chances p r) (withCheck t₀ t₁) (without s₀ s₁) ↔ t₁ ≤ s₁ ∧ (1 - r) * t₀ + r * t₁ ≤ (1 - p) * s₀ + p * s₁ := by
  rw [OneHarm.weak_iff_levels fun i _ => by fin_cases i <;> simp [chances] <;> linarith]
  simp only [mem_univ, true_implies, Fin.forall_fin_succ, Fin.sum_univ_three]
  simp only [chances, withCheck, without, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  rw [min_self, min_self, min_eq_left (by linarith : -s₁ ≤ -s₀), min_eq_right (by linarith : -s₁ ≤ -s₀), min_eq_left (by linarith : -t₀ ≤ -s₀),
    min_eq_left (by linarith : -t₁ ≤ -s₀)]
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨?_, by linarith⟩
    by_contra hn
    push Not at hn
    rw [min_eq_left (by linarith : -t₁ ≤ -s₁)] at h2
    have h3 : min (-t₀) (-s₁) ≤ -s₁ := min_le_right _ _
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - p)
    have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ p - r)
    have h6 := mul_lt_mul_of_pos_left hn hr
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : (1 - p) * -s₁ + (p - r) * -s₁ + r * -s₁ ≤ (1 - p) * min (-t₀) (-s₁) + (p - r) * min (-t₀) (-s₁) + r * min (-t₁) (-s₁) := by
      rw [min_eq_right (by linarith : -s₁ ≤ -t₀), min_eq_right (by linarith : -s₁ ≤ -t₁)]
    exact ⟨by linarith, h3, h3⟩

theorem check_superior_iff (hr : 0 < r) (hrp : r < p) (hp : p < 1) (hs : s₀ ≤ s₁) (h0 : s₀ ≤ t₀) (ht : t₀ ≤ t₁) :
    Sup univ (chances p r) (withCheck t₀ t₁) (without s₀ s₁) ↔
      s₀ < s₁ ∧ t₁ ≤ s₁ ∧ (1 - r) * t₀ + r * t₁ ≤ (1 - p) * s₀ + p * s₁ := by
  unfold Sup
  rw [check_lottery_iff hr hrp hp hs h0 ht]
  constructor
  · rintro ⟨⟨h1, h2⟩, φ, hφ, hlt⟩
    refine ⟨lt_of_le_of_ne hs fun e => ?_, h1, h2⟩
    have e0 : t₀ = s₀ := by linarith
    have e1 : t₁ = s₁ := by linarith
    rw [e0, e1, e] at hlt
    simp [withCheck, without, Fin.sum_univ_three] at hlt
  · rintro ⟨hlt, h1, h2⟩
    refine ⟨⟨h1, h2⟩, _, chooser_min (-t₀), ?_⟩
    have h3 : t₀ < s₁ := by
      by_contra hn
      push Not at hn
      have a1 := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ 1 - r)
      have a2 := mul_le_mul_of_nonneg_left (hn.trans ht) hr.le
      have a3 := mul_lt_mul_of_pos_left hlt (by linarith : 0 < 1 - p)
      linarith
    simp only [chances, withCheck, without, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [min_self, min_eq_right (by linarith : -t₀ ≤ -s₀), min_eq_left (by linarith : -s₁ ≤ -t₀), min_eq_left (by linarith : -t₁ ≤ -t₀)]
    have b1 := mul_lt_mul_of_pos_left h3 (by linarith : 0 < p - r)
    have b2 := mul_le_mul_of_nonneg_left h1 hr.le
    linarith

theorem check_not_superior (hr : 0 < r) (hrp : r < p) (hp : p < 1) (hs : s₀ ≤ s₁) (h0 : s₀ ≤ t₀) (ht : t₀ ≤ t₁) (deeper : s₁ < t₁) :
    ¬ Sup univ (chances p r) (withCheck t₀ t₁) (without s₀ s₁) := fun h =>
  absurd ((check_superior_iff hr hrp hp hs h0 ht).1 h).2.1 (not_le.2 deeper)

end OneLevel

section Unequal

variable {ι : Type*} {P : Finset ι} {w a b : ι → ℝ}

theorem depths_iff (hw : ∀ i ∈ P, 0 < w i) : Weak P w (fun i => -a i) (fun i => -b i) ↔
    ∀ j ∈ P, ∑ i ∈ P, w i * max (a i - b j) 0 ≤ ∑ i ∈ P, w i * max (b i - b j) 0 := by
  rw [OneHarm.weak_iff_levels hw]
  refine forall₂_congr fun j _ => ?_
  have e : ∀ x : ℝ, min (-x) (-b j) = -b j - max (x - b j) 0 := fun x => by
    rcases le_total x (b j) with h | h
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  simp only [e, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W} {k u : C.Law} {G : Finset W.Being}

theorem unequal_prefers_iff (out : ∀ s x, x ∉ G → C.suffering k s x = C.suffering u s x) :
    PrefersP C (negS C k) (negS C u) ↔ ∀ s₀, ∀ x₀ ∈ G,
      ∑ s ∈ C.states, ∑ x ∈ G, C.prob s * C.chance x * max (C.suffering k s x - C.suffering u s₀ x₀) 0 ≤
        ∑ s ∈ C.states, ∑ x ∈ G, C.prob s * C.chance x * max (C.suffering u s x - C.suffering u s₀ x₀) 0 := by
  have hon : OnLots C (negS C k) (negS C u) (C.states ×ˢ G) (fun q => C.prob q.1 * C.chance q.2) (fun q => -C.suffering k q.1 q.2)
      fun q => -C.suffering u q.1 q.2 := OneHarm.onLots_of_group fun s x hx => by simp only [negS, out s x hx]
  rw [prefersP_iff hon, depths_iff fun q _ => mul_pos (C.prob_pos _) (C.chance_pos _)]
  simp only [sum_product]
  exact ⟨fun H s x hx => H (s, x) (mem_product.2 ⟨C.mem_states s, hx⟩), fun H q hq => H q.1 q.2 (mem_product.1 hq).2⟩

theorem not_superior_of_deeper (out : ∀ s x, x ∉ G → C.suffering k s x = C.suffering u s x) {s₁ : C.State} {x₁ : W.Being} (h₁ : x₁ ∈ G)
    (deeper : ∀ s, ∀ x ∈ G, C.suffering u s x < C.suffering k s₁ x₁) : ¬ SuperiorP C (negS C k) (negS C u) := by
  intro h
  obtain ⟨⟨s₀, x₀⟩, h0, hmax⟩ := exists_max_image (C.states ×ˢ G) (fun q => C.suffering u q.1 q.2) ⟨(s₁, x₁), mem_product.2 ⟨C.mem_states _, h₁⟩⟩
  have hx₀ := (mem_product.1 h0).2
  refine absurd ((unequal_prefers_iff out).1 h.1 s₀ x₀ hx₀) (not_le.2 ?_)
  have z : ∑ s ∈ C.states, ∑ x ∈ G, C.prob s * C.chance x * max (C.suffering u s x - C.suffering u s₀ x₀) 0 = 0 :=
    sum_eq_zero fun s _ => sum_eq_zero fun x hx => by
      rw [max_eq_right (sub_nonpos.2 (hmax (s, x) (mem_product.2 ⟨C.mem_states _, hx⟩))), mul_zero]
  rw [z]
  have nn : ∀ s x, 0 ≤ C.prob s * C.chance x * max (C.suffering k s x - C.suffering u s₀ x₀) 0 := fun s x =>
    mul_nonneg (mul_pos (C.prob_pos _) (C.chance_pos _)).le (le_max_right _ _)
  refine sum_pos' (fun s _ => sum_nonneg fun x _ => nn s x) ⟨s₁, C.mem_states _, sum_pos' (fun x _ => nn s₁ x) ⟨x₁, h₁, ?_⟩⟩
  exact mul_pos (mul_pos (C.prob_pos _) (C.chance_pos _)) (lt_max_of_lt_left (sub_pos.2 (deeper _ _ hx₀)))

end Unequal

section Many

variable {β : Type*} {B : Finset β} {v p r s₀ s₁ t₀ t₁ : β → ℝ}

theorem each_own (hv : ∀ x ∈ B, 0 ≤ v x) (h : ∀ x ∈ B, 0 < r x ∧ r x < p x ∧ p x < 1 ∧ s₀ x ≤ s₁ x ∧ s₀ x ≤ t₀ x ∧ t₀ x ≤ t₁ x)
    (own : ∀ x ∈ B, t₁ x ≤ s₁ x ∧ (1 - r x) * t₀ x + r x * t₁ x ≤ (1 - p x) * s₀ x + p x * s₁ x) :
    Weak (B ×ˢ (univ : Finset (Fin 3))) (fun q => v q.1 * chances (p q.1) (r q.1) q.2) (fun q => withCheck (t₀ q.1) (t₁ q.1) q.2)
      fun q => without (s₀ q.1) (s₁ q.1) q.2 := by
  intro φ hφ
  simp only [sum_product, mul_assoc, ← mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hv x hx)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h x hx
  exact (check_lottery_iff h1 h2 h3 h4 h5 h6).2 (own x hx) φ hφ

end Many

theorem one_condition_not_enough : (∑ i, (![10, 9, 9, 0, 0, 5] : Fin 6 → ℝ) i) < ∑ i, (![9, 9, 9, 0, 5, 5] : Fin 6 → ℝ) i ∧
    ¬ Weak univ (fun _ : Fin 6 => (1 : ℝ)) (fun i => -(![10, 9, 9, 0, 0, 5] : Fin 6 → ℝ) i) (fun i => -(![9, 9, 9, 0, 5, 5] : Fin 6 → ℝ) i) := by
  refine ⟨by norm_num [Fin.sum_univ_six], fun h => ?_⟩
  have := weak_iff_caps.1 h (-9)
  norm_num [Fin.sum_univ_six, min_def] at this

theorem one_condition_not_needed : Sup univ (fun _ : Fin 6 => (1 : ℝ)) (fun i => -(![0, 0, 9, 0, 1, 2] : Fin 6 → ℝ) i)
    (fun i => -(![0, 9, 9, 0, 1, 1] : Fin 6 → ℝ) i) := by
  refine ⟨(depths_iff fun _ _ => one_pos).2 fun j _ => ?_, id, chooser_id, by norm_num [Fin.sum_univ_six]⟩
  fin_cases j <;> norm_num [Fin.sum_univ_six, max_def]

section Order

variable {W : World} {C : Contract W} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

def PassesAll (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ) (l : C.Law) : Prop :=
  SufferingTest C A S l ∧ FreedomTest C compt l ∧ AlikeReading.RightsTestR C A l ∧ Floor C t l

theorem passesAll_iff {l : C.Law} : PassesAll C A S compt t l ↔ ∀ P ∈ odTests C A S compt t, P l := by
  simp [PassesAll, odTests]

theorem some_passes_all (h : ∃ m ∈ S, PassesAll C A S compt t m) : OrderOfDecision C A S compt t = {l ∈ S | PassesAll C A S compt t l} := by
  obtain ⟨m, hm, hp⟩ := h
  rw [passesAll_iff] at hp
  ext l
  constructor
  · rintro ⟨hl, hno⟩
    refine ⟨hl, passesAll_iff.2 fun P hP => ?_⟩
    by_contra hn
    exact hno m hm ⟨fun Q hQ _ => hp Q hQ, P, hP, hp P hP, hn⟩
  · rintro ⟨hl, hq⟩
    rw [passesAll_iff] at hq
    exact ⟨hl, fun b _ ⟨_, P, hP, _, hn⟩ => hn (hq P hP)⟩

theorem one_test_failed_iff {l : C.Law} {T : C.Law → Prop} (hl : l ∈ S) (hT : T ∈ odTests C A S compt t) (fails : ¬ T l)
    (others : ∀ P ∈ odTests C A S compt t, P ≠ T → P l) : l ∈ OrderOfDecision C A S compt t ↔ ¬ ∃ m ∈ S, PassesAll C A S compt t m := by
  constructor
  · intro h hm
    rw [some_passes_all hm] at h
    exact fails (passesAll_iff.1 h.2 T hT)
  · refine fun h => ⟨hl, fun m hm ⟨h1, P, hP, h2, h3⟩ => h ⟨m, hm, passesAll_iff.2 fun Q hQ => ?_⟩⟩
    by_cases e : Q = T
    · have : P = T := by_contra fun hne => h3 (others P hP hne)
      rw [e, ← this]; exact h2
    · exact h1 Q hQ (others Q hQ e)

variable {k u : C.Law}

theorem third_law (hk : k ∈ S) (hu : u ∈ S) (fk : FreedomTest C compt k) (fu : FreedomTest C compt u) (rk : AlikeReading.RightsTestR C A k)
    (ru : AlikeReading.RightsTestR C A u) (sk : SufferingTest C A S k) (su : ¬ SufferingTest C A S u) (tu : Floor C t u) (tk : ¬ Floor C t k) :
    ((¬ ∃ m ∈ S, PassesAll C A S compt t m) → k ∈ OrderOfDecision C A S compt t ∧ u ∈ OrderOfDecision C A S compt t) ∧
      ((∃ m ∈ S, PassesAll C A S compt t m) → k ∉ OrderOfDecision C A S compt t ∧ u ∉ OrderOfDecision C A S compt t) := by
  have mk := one_test_failed_iff (T := Floor C t) (l := k) hk ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))) tk fun P hP hne => by
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    exacts [sk, fk, rk, absurd rfl hne]
  have mu := one_test_failed_iff (T := SufferingTest C A S) (l := u) hu ((PairModels.mem_odTests C).2 (Or.inl rfl)) su fun P hP hne => by
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    exacts [absurd rfl hne, fu, ru, tu]
  exact ⟨fun h => ⟨mk.2 h, mu.2 h⟩, fun h => ⟨fun h' => mk.1 h' h, fun h' => mu.1 h' h⟩⟩

private theorem superior_asymm {f g : C.State → W.Being → ℝ} (h : SuperiorP C f g) : ¬ SuperiorP C g f := fun h' => by
  obtain ⟨φ, hφ, hlt⟩ := h.2
  obtain ⟨T, h1, h2⟩ := ((h'.1.apply φ hφ).and hlt).exists
  exact absurd h1 (not_le.2 h2)

private theorem suff_pair {a b : C.Law} (h : SuperiorP C (A (negS C b)) (A (negS C a)) → PrefersP C (A (C.welfare a)) (A (C.welfare b))) : SufferingTest C A {a, b} a := by
  rintro m (rfl | hm) hsup
  · exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
  · rw [Set.mem_singleton_iff.1 hm] at hsup ⊢; exact h hsup

theorem pair_kept (split₁ : ¬ PrefersP C (A (C.welfare k)) (A (C.welfare u))) (split₂ : ¬ PrefersP C (A (C.welfare u)) (A (C.welfare k)))
    (fk : FreedomTest C compt k) (fu : FreedomTest C compt u) (rk : AlikeReading.RightsTestR C A k) (ru : AlikeReading.RightsTestR C A u) (tu : Floor C t u) :
    (SuperiorP C (A (negS C k)) (A (negS C u)) → (¬ Floor C t k → OrderOfDecision C A {k, u} compt t = {k, u}) ∧ (Floor C t k → OrderOfDecision C A {k, u} compt t = {k})) ∧
    (¬ SuperiorP C (A (negS C k)) (A (negS C u)) → (¬ Floor C t k → OrderOfDecision C A {k, u} compt t = {u}) ∧
      (Floor C t k → (SuperiorP C (A (negS C u)) (A (negS C k)) → OrderOfDecision C A {k, u} compt t = {u}) ∧
        (¬ SuperiorP C (A (negS C u)) (A (negS C k)) → OrderOfDecision C A {k, u} compt t = {k, u}))) := by
  have hk : k ∈ ({k, u} : Set C.Law) := Or.inl rfl
  have hu : u ∈ ({k, u} : Set C.Law) := Or.inr rfl
  have ne : k ≠ u := fun e => split₁ (by rw [e]; exact Filter.Eventually.of_forall fun _ _ _ => le_rfl)
  have su : SufferingTest C A {k, u} u ↔ ¬ SuperiorP C (A (negS C k)) (A (negS C u)) := by
    refine ⟨fun h hs => split₂ (h k hk hs), fun h => ?_⟩
    rw [Set.pair_comm]; exact suff_pair fun hs => absurd hs h
  have sk : SufferingTest C A {k, u} k ↔ ¬ SuperiorP C (A (negS C u)) (A (negS C k)) :=
    ⟨fun h hs => split₁ (h u hu hs), fun h => suff_pair fun hs => absurd hs h⟩
  have pair : ∀ {l : C.Law} (_ : l ∈ ({k, u} : Set C.Law)), l = k ∨ l = u := fun h => h
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have su' : ¬ SufferingTest C A {k, u} u := fun h => su.1 h hs
    have sk' : SufferingTest C A {k, u} k := sk.2 (superior_asymm hs)
    refine ⟨fun tk => ?_, fun tk => ?_⟩
    · have h := (third_law (t := t) hk hu fk fu rk ru sk' su' tu tk).1 (by
        rintro ⟨m, hm, hp⟩
        rcases pair hm with rfl | rfl
        · exact tk hp.2.2.2
        · exact su' hp.1)
      exact Set.Subset.antisymm (fun l hl => hl.1) (by rintro l (rfl | hl); exacts [h.1, by rw [Set.mem_singleton_iff.1 hl]; exact h.2])
    · rw [some_passes_all ⟨k, hk, sk', fk, rk, tk⟩]
      ext l
      constructor
      · rintro ⟨hl, hp⟩
        rcases pair hl with rfl | rfl
        · rfl
        · exact absurd hp.1 su'
      · rintro rfl; exact ⟨hk, sk', fk, rk, tk⟩
  · have pu : PassesAll C A {k, u} compt t u := ⟨su.2 hs, fu, ru, tu⟩
    rw [some_passes_all ⟨u, hu, pu⟩]
    have only : ¬ PassesAll C A {k, u} compt t k → {l ∈ ({k, u} : Set C.Law) | PassesAll C A {k, u} compt t l} = {u} := fun hn => by
      ext l
      constructor
      · rintro ⟨hl, hp⟩
        rcases pair hl with rfl | rfl
        · exact absurd hp hn
        · rfl
      · rintro rfl; exact ⟨hu, pu⟩
    refine ⟨fun tk => only fun hp => tk hp.2.2.2, fun tk => ⟨fun hs' => only fun hp => sk.1 hp.1 hs', fun hs' => ?_⟩⟩
    refine Set.Subset.antisymm (fun l hl => hl.1) ?_
    rintro l (rfl | hl)
    · exact ⟨hk, sk.2 hs', fk, rk, tk⟩
    · rw [Set.mem_singleton_iff.1 hl]; exact ⟨hu, pu⟩

end Order

section Example

example : Sup univ (chances (1 / 4) (1 / 16)) (withCheck (1 / 4) 4) (without 0 4) ∧
    ¬ Sup univ (chances (1 / 4) (1 / 16)) (withCheck (1 / 4) (17 / 4)) (without 0 4) :=
  ⟨(check_superior_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    check_not_superior (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

example : Weak ((univ : Finset (Fin 2)) ×ˢ (univ : Finset (Fin 3))) (fun q => 1 * chances (![1 / 4, 1 / 2] q.1) (![1 / 16, 1 / 8] q.1) q.2)
    (fun q => withCheck (![1 / 4, 3] q.1) (![4, 9] q.1) q.2) fun q => without (![0, 2] q.1) (![4, 9] q.1) q.2 :=
  each_own (p := ![1 / 4, 1 / 2]) (r := ![1 / 16, 1 / 8]) (v := fun _ => 1) (fun _ _ => zero_le_one)
    (fun x _ => by fin_cases x <;> norm_num) fun x _ => by fin_cases x <;> norm_num

open GoodsAgainstSuffering GoodsAgainstSuffering.Model

inductive Three | bare | own | other
open Three

noncomputable def goodsT : Three → Fin 3 → Fin 5 → ℝ
  | bare, _, b => if b = 0 then 10 else 20
  | own, _, b => if b = 0 then 9 else 20
  | other, _, b => if b = 0 then 10 else if b = 1 then 15 else 20

noncomputable def sufferT : Three → Fin 3 → Fin 5 → ℝ
  | bare, s, b => if b = 0 ∧ s ≠ 0 then 4 else 0
  | own, s, b => if b = 0 ∧ s = 2 then 4 else 0
  | other, s, b => if b = 0 ∧ s = 2 then 4 else 0

theorem goodsT_nonneg (l : Three) (s : Fin 3) (b : Fin 5) : 0 ≤ goodsT l s b := by cases l <;> simp only [goodsT] <;> split_ifs <;> norm_num

theorem sufferT_nonneg (l : Three) (s : Fin 3) (b : Fin 5) : 0 ≤ sufferT l s b := by cases l <;> simp only [sufferT] <;> split_ifs <;> norm_num

noncomputable abbrev three : Contract Checks.TwoOffices.world := mk goodsT sufferT goodsT_nonneg sufferT_nonneg

theorem refused {a b : Three} (k : ℝ) (hlt : (∑ s : Fin 3, ∑ x : Fin 5, min (goodsT a s x - sufferT a s x) k) <
    ∑ s : Fin 3, ∑ x : Fin 5, min (goodsT b s x - sufferT b s x) k) : ¬ PrefersP three (three.welfare a) (three.welfare b) := by
  have v : ∀ (T : ℕ) (φ : ℝ → ℝ) (l : Three), valueP three T φ (three.welfare l) =
      ∑ s : Fin 3, ∑ x : Fin 5, φ (goodsT l s x - sufferT l s x) := fun T φ l => valueP_eq T φ _
  intro hp
  obtain ⟨T, hT⟩ := hp.exists
  have := hT _ (chooser_min k)
  rw [v, v] at this
  exact absurd this (not_le.2 hlt)

theorem all_split {a b : Three} (h : a ≠ b) : ¬ PrefersP three (three.welfare a) (three.welfare b) := by
  cases a <;> cases b <;> try exact absurd rfl h
  · exact refused 100 (by simp [Fin.sum_univ_five, Fin.sum_univ_three, goodsT, sufferT]; norm_num)
  · exact refused 10 (by simp [Fin.sum_univ_five, Fin.sum_univ_three, goodsT, sufferT]; norm_num)
  · exact refused 6 (by simp [Fin.sum_univ_five, Fin.sum_univ_three, goodsT, sufferT]; norm_num)
  · exact refused 6 (by simp [Fin.sum_univ_five, Fin.sum_univ_three, goodsT, sufferT]; norm_num)
  · exact refused 100 (by simp [Fin.sum_univ_five, Fin.sum_univ_three, goodsT, sufferT]; norm_num)
  · exact refused 100 (by simp [Fin.sum_univ_five, Fin.sum_univ_three, goodsT, sufferT]; norm_num)

theorem sufferT_le (a : Three) (s : Fin 3) (b : Fin 5) : sufferT a s b ≤ sufferT bare s b := by
  have key : (if b = 0 ∧ s = 2 then (4 : ℝ) else 0) ≤ if b = 0 ∧ s ≠ 0 then 4 else 0 := by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, by rw [h1.2]; decide⟩ h2
    · norm_num
    · exact le_rfl
  cases a
  · exact le_rfl
  · exact key
  · exact key

theorem less_suffering {a : Three} (h : a ≠ bare) : SuperiorP three (negS three a) (negS three bare) :=
  suffering_superior (C := three) (A := id) (p := a) (m := bare) respects_id (sufferT_le a)
    ⟨(1 : Fin 3), (0 : Fin 5), by show sufferT a 1 0 < sufferT bare 1 0; cases a <;> simp [sufferT] at h ⊢⟩

theorem floor_bare : Floor three 6 bare := fun s b => by
  show (6 : ℝ) ≤ goodsT bare s b - sufferT bare s b
  simp only [goodsT, sufferT]
  by_cases h : b = 0
  · by_cases h' : s = 0 <;> simp [h, h'] <;> norm_num
  · simp [h]; norm_num

theorem floor_other : Floor three 6 other := fun s b => by
  show (6 : ℝ) ≤ goodsT other s b - sufferT other s b
  simp only [goodsT, sufferT]
  by_cases h : b = 0
  · by_cases h' : s = 2 <;> simp [h, h'] <;> norm_num
  · by_cases h' : b = 1 <;> simp [h, h'] <;> norm_num

theorem not_floor_own : ¬ Floor three 6 own := fun h => by
  have : (6 : ℝ) ≤ goodsT own 2 0 - sufferT own 2 0 := h (2 : Fin 3) (0 : Fin 5)
  norm_num [goodsT, sufferT] at this

theorem other_passes (compt : Fin 3 → Fin 5 → Prop) : PassesAll three id Set.univ compt 6 other := by
  refine ⟨fun m _ hs => ?_, free _ _, rights _ _, floor_other⟩
  exfalso
  cases m
  · exact superior_asymm (less_suffering (by simp)) hs
  · exact superior_asymm (f := negS three other) (g := negS three other) hs hs
  · exact superior_asymm (f := negS three other) (g := negS three other) hs hs

theorem two_laws_numbers (compt : Fin 3 → Fin 5 → Prop) : OrderOfDecision three id {own, bare} compt 6 = {own, bare} :=
  ((pair_kept (C := three) (A := id) (t := 6) (compt := compt) (k := own) (u := bare) (all_split (by simp)) (all_split (by simp))
    (free _ _) (free _ _) (rights _ _) (rights _ _) floor_bare).1 (less_suffering (by simp))).1 not_floor_own

theorem third_law_numbers (compt : Fin 3 → Fin 5 → Prop) : OrderOfDecision three id Set.univ compt 6 = {other} := by
  have h : ∃ m ∈ (Set.univ : Set three.Law), PassesAll three id Set.univ compt 6 m := ⟨other, Set.mem_univ _, other_passes compt⟩
  rw [some_passes_all h]
  ext l
  constructor
  · rintro ⟨-, hp⟩
    cases l
    · exact absurd (hp.1 other (Set.mem_univ _) (less_suffering (by simp))) (all_split (by simp))
    · exact absurd hp.2.2.2 not_floor_own
    · rfl
  · rintro rfl; exact ⟨Set.mem_univ _, other_passes compt⟩

end Example

end Lex.WhoPaysCheck
