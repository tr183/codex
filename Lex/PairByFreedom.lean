import Lex.AlwaysKept
import Lex.MenuModels

namespace Lex.PairByFreedom

open Finset Contract FiniteLots HigherMinimum

variable {W : World} {C : Contract W} {a b : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem alone_by_freedom_iff (fa : FreedomTest C compt a) (fb : ¬ FreedomTest C compt b) :
    OrderOfDecision C A {a, b} compt t = {a} ↔
      (SufferingTest C A {a, b} b → SufferingTest C A {a, b} a) ∧
        (AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) ∧ (Floor C t b → Floor C t a) := by
  constructor
  · intro h
    have hb : b ∉ OrderOfDecision C A {a, b} compt t := by
      rw [h, Set.mem_singleton_iff]; rintro rfl; exact fb fa
    have hd : MinCascade.Dom (odTests C A ({a, b} : Set C.Law) compt t) b a := by
      by_contra hn
      refine hb ⟨Or.inr rfl, ?_⟩
      rintro m (rfl | hm) hd
      · exact hn hd
      · obtain ⟨-, P, -, h1, h2⟩ := hd
        rw [Set.mem_singleton_iff.1 hm] at h1; exact h2 h1
    exact ⟨hd.1 _ ((PairModels.mem_odTests C).2 (Or.inl rfl)),
      hd.1 _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inl rfl)))),
      hd.1 _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))⟩
  · rintro ⟨h1, h2, h3⟩
    refine PairModels.od_left ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)), fa, fb⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h1 h
    · exact fa
    · exact h2 h
    · exact h3 h

theorem both_of_freedom (fa : FreedomTest C compt a) (fb : ¬ FreedomTest C compt b)
    (h : ¬ ((SufferingTest C A {a, b} b → SufferingTest C A {a, b} a) ∧
        (AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) ∧ (Floor C t b → Floor C t a))) :
    OrderOfDecision C A {a, b} compt t = {a, b} := by
  have key : ∃ P ∈ odTests C A ({a, b} : Set C.Law) compt t, P b ∧ ¬ P a := by
    by_contra hn
    push Not at hn
    exact h ⟨hn _ ((PairModels.mem_odTests C).2 (Or.inl rfl)),
      hn _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inl rfl)))),
      hn _ ((PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))))⟩
  obtain ⟨P, hP, h1, h2⟩ := key
  exact PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl))) hP fa fb h1 h2

section Table

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {s : ℝ → ℝ} {M : ℝ}

theorem floor_of_superior_suffering (hw : ∀ i ∈ P, 0 < w i)
    (suf : OnLots C (negS C a) (negS C b) P w (fun i => -s (x i)) (fun i => -s (y i)))
    (s0 : ∀ x, 0 ≤ s x) (anti : Antitone s) (strict : ∀ x y, x < y → 0 < s x → s y < s x)
    (floorA : ∀ t, Floor C t a ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ x i) (floorB : ∀ t, Floor C t b ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ y i)
    (hS : SuperiorP C (negS C a) (negS C b)) (hb : Floor C t b) : Floor C t a := by
  obtain ⟨hM, hy⟩ := (floorB t).1 hb
  refine (floorA t).2 ⟨hM, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨i, hi, hx⟩ := hc
  have H : Higher P w y x := ⟨hw, i, hi, fun j hj => hx.trans_le (hy j hj)⟩
  exact H.suffering_not_sup s0 anti strict ((superiorP_iff suf).1 hS)

theorem superior_alone (hw : ∀ i ∈ P, 0 < w i)
    (suf : OnLots C (negS C a) (negS C b) P w (fun i => -s (x i)) (fun i => -s (y i)))
    (s0 : ∀ x, 0 ≤ s x) (anti : Antitone s) (strict : ∀ x y, x < y → 0 < s x → s y < s x)
    (floorA : ∀ t, Floor C t a ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ x i) (floorB : ∀ t, Floor C t b ↔ t ≤ M ∧ ∀ i ∈ P, t ≤ y i)
    (fa : FreedomTest C compt a) (hR : RightsTest C b → RightsTest C a)
    (hS : SuperiorP C (negS C a) (negS C b)) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    OrderOfDecision C id {a, b} compt t = {a} := by
  have sb := OrdinalSuffering.suff_fail_sup hS hx
  refine PairModels.od_left ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl),
    OrdinalSuffering.suff_pass_pref hS.1, sb⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact absurd h sb
  · exact fa
  · exact hR h
  · exact floor_of_superior_suffering hw suf s0 anti strict floorA floorB hS h

end Table

theorem one_schedule_needed : ∃ x y : Fin 2 → ℝ, ∃ s : Fin 2 → ℝ → ℝ,
    (∀ i, Antitone (s i)) ∧ (∀ i z, 0 ≤ s i z) ∧
      Sup univ (fun _ => 1) (fun i => -s i (y i)) (fun i => -s i (x i)) ∧ (∀ i, 0 ≤ x i) ∧ ∃ i, y i < 0 := by
  refine ⟨![0, 1], ![-1, 8], ![fun _ => 0, fun z => max (3 - z) 0], fun i => ?_, fun i z => ?_,
    sup_of_le (fun _ _ => zero_le_one) (fun i _ => ?_) (j := 1) (mem_univ _) one_pos ?_, fun i => ?_, 0, by simp⟩
  · fin_cases i
    · exact antitone_const
    · intro u v h; exact max_le_max_right 0 (by linarith)
  · fin_cases i <;> simp
  · fin_cases i <;> norm_num
  · norm_num
  · fin_cases i <;> norm_num

theorem floor_of_line {g d : C.Law → C.State → W.Being → ℝ} {θ : ℝ}
    (hw : ∀ l s x, C.welfare l s x = g l s x - d l s x) (hd : ∀ l s x, 0 ≤ d l s x) (hlow : ∃ s x, g b s x < θ)
    (hline : ∀ s x, C.welfare a s x < C.welfare b s x → θ ≤ g a s x ∧ d a s x = 0) (hb : Floor C t b) :
    Floor C t a := by
  intro s x
  rcases lt_or_ge (C.welfare a s x) (C.welfare b s x) with h | h
  · obtain ⟨h1, h2⟩ := hline s x h
    obtain ⟨s₀, x₀, h0⟩ := hlow
    have h3 := hb s₀ x₀
    rw [hw] at h3
    rw [hw, h2]
    linarith [hd b s₀ x₀]
  · exact (hb s x).trans h

theorem above_line_alone {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}
    (hD : Step1Goods.Deprivation C g d σ θ) (hw : ∀ l s x, C.welfare l s x = g l s x - C.suffering l s x)
    (hd : ∀ s x, d a s x = d b s x) (hd0 : ∀ s x, 0 ≤ d b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x ∧ d a s x = 0) (hdep : ∃ s x, σ (g a s x) < σ (g b s x))
    (fa : FreedomTest C compt a) (hR : RightsTest C b → RightsTest C a)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) : OrderOfDecision C id {a, b} compt t = {a} := by
  have hle := PairModels.dep_le hD hd fun s x h => (hsafe s x h).1
  have sb : ¬ SufferingTest C id {a, b} b := PairModels.suff_fail (Or.inl rfl) hle (PairModels.dep_lt hD hd hdep) hx
  have sa : SufferingTest C id {a, b} a := PairModels.suff_pass fun l' hl' s x => by
    rcases hl' with rfl | hl'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hl']; exact hle s x
  have hfl : Floor C t b → Floor C t a := by
    intro hb s x
    rcases lt_or_ge (g a s x) (g b s x) with h | h
    · obtain ⟨h1, h2⟩ := hsafe s x h
      obtain ⟨s₀, x₀, h0⟩ := hdep
      have below : g b s₀ x₀ < θ := by
        by_contra hc
        rw [hD.zero _ (le_of_not_gt hc)] at h0; linarith [hD.nonneg (g a s₀ x₀)]
      have h3 := hb s₀ x₀
      rw [hw, hD.split] at h3
      rw [hw, hD.split, h2, hD.zero _ h1]
      linarith [hD.nonneg (g b s₀ x₀), hd0 s₀ x₀]
    · have h3 := hb s x
      rw [hw, hD.split] at h3
      rw [hw, hD.split, hd]
      linarith [hD.anti h]
  refine PairModels.od_left ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sa, sb⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact sa
  · exact fa
  · exact hR h
  · exact hfl h

theorem rung {S : Set C.Law} {l : C.Law} (hl : l ∈ S)
    (hS : ∀ m ∈ S, m ≠ l → SuperiorP C (A (negS C l)) (A (negS C m)) ∧ ¬ PrefersP C (A (C.welfare m)) (A (C.welfare l)))
    (fl : FreedomTest C compt l) (hR : ∀ m ∈ S, AlikeReading.RightsTestR C A m → AlikeReading.RightsTestR C A l) :
    l ∈ OrderOfDecision C A S compt t ∧
      ∀ m ∈ OrderOfDecision C A S compt t, m = l ∨ (Floor C t m ∧ ¬ Floor C t l) := by
  have sl : SufferingTest C A S l := fun m hm hsup => by
    by_cases e : m = l
    · rw [e] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · exact absurd hsup (CrossingLottery.superiorP_asymm (hS m hm e).1)
  have sm : ∀ m ∈ S, m ≠ l → ¬ SufferingTest C A S m := fun m hm e h => (hS m hm e).2 (h l hl (hS m hm e).1)
  refine ⟨⟨hl, fun m hm hd => ?_⟩, fun m hm => ?_⟩
  · by_cases e : m = l
    · obtain ⟨-, P, -, h1, h2⟩ := hd
      rw [e] at h1; exact h2 h1
    · exact sm m hm e (hd.1 _ ((PairModels.mem_odTests C).2 (Or.inl rfl)) sl)
  · by_contra hc
    push Not at hc
    refine hm.2 l hl ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sl, sm m hm.1 hc.1⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact sl
    · exact fl
    · exact hR m hm.1 h
    · exact hc.2 h

theorem rung_alone {S : Set C.Law} {l : C.Law} (hl : l ∈ S)
    (hS : ∀ m ∈ S, m ≠ l → SuperiorP C (A (negS C l)) (A (negS C m)) ∧ ¬ PrefersP C (A (C.welfare m)) (A (C.welfare l)))
    (fl : FreedomTest C compt l) (hR : ∀ m ∈ S, AlikeReading.RightsTestR C A m → AlikeReading.RightsTestR C A l)
    (hF : ∀ m ∈ S, Floor C t m → Floor C t l) : OrderOfDecision C A S compt t = {l} := by
  obtain ⟨h1, h2⟩ := rung (t := t) hl hS fl hR
  refine Set.Subset.antisymm (fun m hm => ?_) (Set.singleton_subset_iff.2 h1)
  exact (h2 m hm).elim id fun h => absurd (hF m hm.1 h.1) h.2

theorem relief_fails {S : Set C.Law} {l l' : C.Law} (hl' : l' ∈ S)
    (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b) (hlt : ∃ s b, C.suffering l' s b < C.suffering l s b)
    (hx : ¬ PrefersP C (C.welfare l) (C.welfare l')) : ¬ SufferingTest C id S l :=
  PairModels.suff_fail hl' hle hlt hx

theorem not_prefersP_of_cap {u v : C.State → W.Being → ℝ} (k : ℝ) (h : ∀ s b, min (u s b) k ≤ min (v s b) k)
    (hlt : ∃ s b, min (u s b) k < min (v s b) k) : ¬ PrefersP C u v := by
  intro hp
  obtain ⟨s, b, hb⟩ := hlt
  obtain ⟨T, h1, h2⟩ := (hp.and (Filter.eventually_ge_atTop (W.gen b))).exists
  refine absurd (h1 _ (chooser_min k)) (not_le.2 (Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h s' c) (C.weight_pos s' c).le) ⟨s, C.mem_states s, Finset.sum_lt_sum (fun c _ =>
      mul_le_mul_of_nonneg_left (h s c) (C.weight_pos s c).le) ⟨b, W.mem_upto.2 h2, ?_⟩⟩))
  exact mul_lt_mul_of_pos_left hb (C.weight_pos s b)

section Support

variable {lA lN : C.Law} {σ : ℝ → ℝ}

theorem never_above_payer (kid : C.State → W.Being) (s0 : ∀ x, 0 ≤ σ x)
    (anti : Antitone σ) (strict : ∀ x y, x < y → 0 < σ x → σ y < σ x)
    (hkid : ∀ s, C.welfare lN s (kid s) ≤ C.welfare lA s (kid s))
    (hup : ∀ s x, x ≠ kid s → C.welfare lA s x ≤ C.welfare lN s x)
    (hpay : ∀ s x, C.welfare lA s x < C.welfare lN s x →
      C.welfare lA s (kid s) ≤ C.welfare lA s x ∧ C.welfare lN s (kid s) < C.welfare lA s (kid s))
    (hsuf : ∀ s x, C.welfare lA s x ≠ C.welfare lN s x →
      C.suffering lA s x = σ (C.welfare lA s x) ∧ C.suffering lN s x = σ (C.welfare lN s x))
    (hsame : ∀ s x, C.welfare lA s x = C.welfare lN s x → C.suffering lA s x = C.suffering lN s x) :
    ¬ SuperiorP C (negS C lN) (negS C lA) ∧ (Floor C t lN → Floor C t lA) := by
  classical
  refine ⟨fun hS => ?_, fun hF s x => ?_⟩
  swap
  · rcases lt_or_ge (C.welfare lA s x) (C.welfare lN s x) with h | h
    · exact (hF s (kid s)).trans ((hkid s).trans (hpay s x h).1)
    · exact (hF s x).trans h

  let G := C.states.filter fun s => C.welfare lN s (kid s) < C.welfare lA s (kid s)
  have memG : ∀ {s}, s ∈ G ↔ C.welfare lN s (kid s) < C.welfare lA s (kid s) := fun {s} => by
    simp only [G, mem_filter, C.mem_states, true_and]

  have diff : ∀ s x, C.welfare lA s x ≠ C.welfare lN s x →
      s ∈ G ∧ C.welfare lA s (kid s) ≤ C.welfare lA s x ∧ C.welfare lN s (kid s) ≤ C.welfare lN s x := by
    intro s x h
    by_cases hx : x = kid s
    · subst hx
      exact ⟨memG.2 (lt_of_le_of_ne (hkid s) (Ne.symm h)), le_rfl, le_rfl⟩
    · have hlt := lt_of_le_of_ne (hup s x hx) h
      obtain ⟨h1, h2⟩ := hpay s x hlt
      exact ⟨memG.2 h2, h1, h2.le.trans (h1.trans hlt.le)⟩
  have same : (∀ s x, C.suffering lA s x = C.suffering lN s x) → False := fun h => by
    have e : negS C lN = negS C lA := by funext s x; simp only [negS, h]
    rw [e] at hS; exact OrdinalSuffering.not_superiorP_self _ hS
  rcases G.eq_empty_or_nonempty with h0 | hne
  · refine same fun s x => ?_
    by_contra hc
    have := (diff s x fun e => hc (hsame s x e)).1
    rw [h0] at this; exact absurd this (notMem_empty _)
  obtain ⟨s₁, hs₁, hmin⟩ := G.exists_min_image (fun s => C.welfare lN s (kid s)) hne
  obtain ⟨s₂, hs₂, hmin'⟩ := G.exists_min_image (fun s => C.welfare lA s (kid s)) hne
  have hlow : C.welfare lN s₁ (kid s₁) < C.welfare lA s₂ (kid s₂) := (hmin s₂ hs₂).trans_lt (memG.1 hs₂)
  rcases eq_or_lt_of_le (s0 (C.welfare lN s₁ (kid s₁))) with hz | hz
  ·
    have z : ∀ v, C.welfare lN s₁ (kid s₁) ≤ v → σ v = 0 := fun v hv => le_antisymm (hz ▸ anti hv) (s0 v)
    refine same fun s x => ?_
    by_cases h : C.welfare lA s x = C.welfare lN s x
    · exact hsame s x h
    · obtain ⟨h1, h2, h3⟩ := diff s x h
      obtain ⟨e1, e2⟩ := hsuf s x h
      rw [e1, e2, z _ (hlow.le.trans ((hmin' s h1).trans h2)), z _ ((hmin s h1).trans h3)]
  ·
    refine not_prefersP_of_cap (u := negS C lN) (v := negS C lA) (-σ (C.welfare lA s₂ (kid s₂))) (fun s x => ?_)
      ⟨s₁, kid s₁, ?_⟩ hS.1
    · by_cases h : C.welfare lA s x = C.welfare lN s x
      · simp only [negS, hsame s x h, le_refl]
      · obtain ⟨h1, h2, -⟩ := diff s x h
        have hA : -σ (C.welfare lA s₂ (kid s₂)) ≤ negS C lA s x := by
          show _ ≤ -C.suffering lA s x
          rw [(hsuf s x h).1]; exact neg_le_neg (anti ((hmin' s h1).trans h2))
        rw [min_eq_right hA]; exact min_le_right _ _
    · have hd : C.welfare lA s₁ (kid s₁) ≠ C.welfare lN s₁ (kid s₁) := (memG.1 hs₁).ne'
      have hA : -σ (C.welfare lA s₂ (kid s₂)) ≤ negS C lA s₁ (kid s₁) := by
        show _ ≤ -C.suffering lA s₁ (kid s₁)
        rw [(hsuf s₁ _ hd).1]; exact neg_le_neg (anti (hmin' s₁ hs₁))
      have hN : negS C lN s₁ (kid s₁) < -σ (C.welfare lA s₂ (kid s₂)) := by
        show -C.suffering lN s₁ (kid s₁) < _
        rw [(hsuf s₁ _ hd).2]; exact neg_lt_neg (strict _ _ hlow hz)
      rw [min_eq_right hA, min_eq_left hN.le]; exact hN

theorem support_kept (kid : C.State → W.Being) (s0 : ∀ x, 0 ≤ σ x)
    (anti : Antitone σ) (strict : ∀ x y, x < y → 0 < σ x → σ y < σ x)
    (hkid : ∀ s, C.welfare lN s (kid s) ≤ C.welfare lA s (kid s))
    (hup : ∀ s x, x ≠ kid s → C.welfare lA s x ≤ C.welfare lN s x)
    (hpay : ∀ s x, C.welfare lA s x < C.welfare lN s x →
      C.welfare lA s (kid s) ≤ C.welfare lA s x ∧ C.welfare lN s (kid s) < C.welfare lA s (kid s))
    (hsuf : ∀ s x, C.welfare lA s x ≠ C.welfare lN s x →
      C.suffering lA s x = σ (C.welfare lA s x) ∧ C.suffering lN s x = σ (C.welfare lN s x))
    (hsame : ∀ s x, C.welfare lA s x = C.welfare lN s x → C.suffering lA s x = C.suffering lN s x)
    (hf : FreedomTest C compt lN → FreedomTest C compt lA) (hR : RightsTest C lN → RightsTest C lA) :
    lA ∈ OrderOfDecision C id {lA, lN} compt t := by
  obtain ⟨h1, h2⟩ := never_above_payer (t := t) kid s0 anti strict hkid hup hpay hsuf hsame
  refine ⟨Or.inl rfl, ?_⟩
  rintro m (rfl | hm) ⟨-, P, hP, h3, h4⟩
  · exact h4 h3
  · rw [Set.mem_singleton_iff.1 hm] at h3
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h4 (OrdinalSuffering.suff_pass_not h1)
    · exact h4 (hf h3)
    · exact h4 (hR h3)
    · exact h4 (h2 h3)

end Support

namespace Example

open HigherMinimum.Example (short short_nonneg short_anti short_strict)
open AlwaysKept (TestedLaws)
open AlwaysKept.Example (con lev lift free_passes ban_fails not_free_false freeLaws total ban_beside_example
  ban_alone_example)

example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) (hc : ∀ s, compt s 0) :
    (SufferingTest (con (lev 5 3 3 6 1)) id {true, false} false →
        SufferingTest (con (lev 5 3 3 6 1)) id {true, false} true) ∧
      (Floor (con (lev 5 3 3 6 1)) t false → Floor (con (lev 5 3 3 6 1)) t true) := by
  obtain ⟨-, hF, h⟩ := ban_alone_example t compt hc
  exact ⟨((alone_by_freedom_iff (free_passes compt) hF).1 h).1, ((alone_by_freedom_iff (free_passes compt) hF).1 h).2.2⟩

theorem both_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    FreedomTest (con (lev 5 6 1 3 3)) compt true ∧ ¬ FreedomTest (con (lev 5 6 1 3 3)) compt false ∧
      OrderOfDecision (con (lev 5 6 1 3 3)) id {true, false} compt t ≠ {true} := by
  obtain ⟨-, hF, h⟩ := ban_beside_example t compt
  refine ⟨free_passes compt, hF, fun e => ?_⟩
  rw [Set.pair_comm, h] at e
  have : false ∈ ({true} : Set Bool) := e ▸ Or.inl rfl
  simp at this

theorem laws₅ : TestedLaws (con (lev 5 3 3 1 6)) true false {0, 1} (fun _ => 3) (lev 5 3 3 1 6 true)
    (lev 5 3 3 1 6 false) short (0 - 5) := freeLaws (Or.inl (by norm_num))

theorem superior₅ : SuperiorP (con (lev 5 3 3 1 6)) (negS (con (lev 5 3 3 1 6)) true)
    (negS (con (lev 5 3 3 1 6)) false) := by
  refine (superiorP_iff laws₅.suf).2 (sup_iff_caps.2 ⟨fun k => ?_, -2, ?_⟩)
  · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    have e1 : short (lev 5 3 3 1 6 true 0) = 2 := by norm_num [lev, short]
    have e2 : short (lev 5 3 3 1 6 true 1) = 2 := by norm_num [lev, short]
    have e3 : short (lev 5 3 3 1 6 false 0) = 4 := by norm_num [lev, short]
    have e4 : short (lev 5 3 3 1 6 false 1) = 0 := by norm_num [lev, short]
    rw [e1, e2, e3, e4]
    norm_num only [min_def]
    split_ifs <;> linarith
  · rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num [lev, short]

theorem superior_alone_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (con (lev 5 3 3 1 6)) id {true, false} compt t = {true} :=
  superior_alone (fun _ _ => by norm_num) laws₅.suf short_nonneg short_anti short_strict laws₅.floorA laws₅.floorB
    (free_passes compt) laws₅.rights.2 superior₅ (AlwaysKept.not_prefers laws₅)

theorem rung_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (con (lev 5 3 3 1 6)) id Set.univ compt t = {true} := by
  refine rung_alone (Set.mem_univ _) (fun m _ hm => ?_) (free_passes compt)
    (fun m _ _ => SmallTable.rights _) fun m _ h => ?_
  · cases m with
    | true => exact absurd rfl hm
    | false => exact ⟨superior₅, AlwaysKept.not_prefers laws₅⟩
  · cases m with
    | true => exact h
    | false => exact AlwaysKept.floor_up laws₅ h

noncomputable def step3 (z : ℝ) : ℝ := if z < 1 then 3 else 0

noncomputable abbrev goods (X : Bool → Fin 5 → ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := X l b + short (X l b)

theorem above_line_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    ¬ (con (lev (-1) 0 1 (-4) 8)).Superior true false ∧
      OrderOfDecision (con (lev (-1) 0 1 (-4) 8)) id {true, false} compt t = {true} := by
  have hu : ∑ c, lev (-1) 0 1 (-4) 8 true c < ∑ c, lev (-1) 0 1 (-4) 8 false c := by norm_num [lev, Fin.sum_univ_five]
  have hD : Step1Goods.Deprivation (con (lev (-1) 0 1 (-4) 8)) (goods (lev (-1) 0 1 (-4) 8)) (fun _ _ _ => 0) step3 1 := by
    refine ⟨fun l s b => ?_, fun u v h => ?_, fun z hz => by simp [step3, not_lt.2 hz]⟩
    · show short (lev (-1) 0 1 (-4) 8 l b) = 0 + step3 (lev (-1) 0 1 (-4) 8 l b + short (lev (-1) 0 1 (-4) 8 l b))
      cases l <;> fin_cases b <;> norm_num [lev, short, step3]
    · unfold step3; split_ifs <;> linarith
  refine ⟨AlwaysKept.Example.not_superior_of_total hu, above_line_alone hD (fun l s x => ?_) (fun _ _ => rfl)
    (fun _ _ => le_rfl) (fun s x h => ⟨?_, rfl⟩) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩ (free_passes compt)
    (fun _ => SmallTable.rights _) (AlwaysKept.not_prefers (freeLaws (Or.inl (by norm_num))))⟩
  · show lev (-1) 0 1 (-4) 8 l x = lev (-1) 0 1 (-4) 8 l x + short (lev (-1) 0 1 (-4) 8 l x) - short _
    ring
  · show 1 ≤ lev (-1) 0 1 (-4) 8 true x + short (lev (-1) 0 1 (-4) 8 true x)
    fin_cases x <;> norm_num [lev, short]
  · show step3 (lev (-1) 0 1 (-4) 8 true 0 + short _) < step3 (lev (-1) 0 1 (-4) 8 false 0 + short _)
    norm_num [lev, short, step3]

example (t : ℝ) (h : Floor (con (lev (-1) 0 1 (-4) 8)) t false) : Floor (con (lev (-1) 0 1 (-4) 8)) t true := by
  refine floor_of_line (g := goods (lev (-1) 0 1 (-4) 8)) (d := fun l _ b => short (lev (-1) 0 1 (-4) 8 l b)) (θ := 1)
    (fun l s x => ?_) (fun _ _ _ => short_nonneg _) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩ (fun s x h => ?_) h
  · show lev (-1) 0 1 (-4) 8 l x = lev (-1) 0 1 (-4) 8 l x + short (lev (-1) 0 1 (-4) 8 l x) - short _
    ring
  · show lev (-1) 0 1 (-4) 8 false 0 + short (lev (-1) 0 1 (-4) 8 false 0) < 1
    norm_num [lev, short]
  · show 1 ≤ lev (-1) 0 1 (-4) 8 true x + short (lev (-1) 0 1 (-4) 8 true x) ∧ short (lev (-1) 0 1 (-4) 8 true x) = 0
    have h' : lev (-1) 0 1 (-4) 8 true x < lev (-1) 0 1 (-4) 8 false x := h
    fin_cases x <;> first | (exfalso; norm_num [lev] at h'; done) | norm_num [lev, short]

theorem relief_example : ¬ SufferingTest (con (lev 3 3 3 1 9)) id {true, false} false := by
  refine relief_fails (l' := true) (Or.inl rfl) (fun s b => ?_) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩
    (AlwaysKept.not_prefers (freeLaws (Or.inl (by norm_num))))
  · show short (lev 3 3 3 1 9 true b) ≤ short (lev 3 3 3 1 9 false b)
    fin_cases b <;> norm_num [lev, short]
  · show short (lev 3 3 3 1 9 true 0) < short (lev 3 3 3 1 9 false 0)
    norm_num [lev, short]

theorem support_example (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    true ∈ OrderOfDecision (con (lev 5 3 3 1 6)) id {true, false} compt t := by
  have w : ∀ l s x, (con (lev 5 3 3 1 6)).welfare l s x = lev 5 3 3 1 6 l x := fun _ _ _ => rfl
  refine support_kept (σ := short) (fun _ => (0 : Fin 5)) short_nonneg short_anti short_strict (fun s => ?_)
    (fun s x hx => ?_) (fun s x h => ?_) (fun _ _ _ => ⟨rfl, rfl⟩) (fun s x h => ?_) (fun _ => free_passes compt)
    fun _ => SmallTable.rights _
  · rw [w, w]; norm_num [lev]
  · rw [w, w]; fin_cases x <;> first | exact absurd rfl hx | norm_num [lev]
  · rw [w, w] at h
    rw [w, w, w]
    fin_cases x <;> first | (exfalso; norm_num [lev] at h; done) | norm_num [lev]
  · show short (lev 5 3 3 1 6 true x) = short (lev 5 3 3 1 6 false x)
    rw [w, w] at h; rw [h]

end Example

end Lex.PairByFreedom
