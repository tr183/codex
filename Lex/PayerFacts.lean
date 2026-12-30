import Lex.BareFactsKept
import Lex.CommercialFinance
import Lex.Obligations
import Lex.ResidueRules
import Lex.SmallTable

open Finset

namespace Lex.PayerFacts

open Contract

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem not_superior_of_le (h : ∀ s b, C.welfare l' s b ≤ C.welfare l s b) : ¬ C.Superior l' l := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := (hlt.and (prefers_of_le h)).exists
  exact absurd (h2 φ hφ) (not_le.2 h1)

theorem prefers_of_least {S : Finset W.Being} {z : C.State → W.Being → ℝ} (hz : ∀ s b, z s b ≤ C.welfare l' s b)
    (ho : ∀ s b, b ∉ S → z s b = C.welfare l s b) (hb : BareAnyTwo.Borne z (C.welfare l))
    (hw : 0 ≤ BareAnyTwo.net C S z (C.welfare l)) : C.Prefers l' l := by
  have h1 : PrefersP C z (C.welfare l) := (BareAnyTwo.prefersP_iff_net ho hb).2 hw
  have h2 : PrefersP C (C.welfare l') z := Filter.Eventually.of_forall fun T φ hφ => by
    unfold Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 (hz s b)) (weight_pos s b).le
  exact (h1.and h2).mono fun T h φ hφ => (h.1 φ hφ).trans (h.2 φ hφ)

section Register

variable {d : W.Being} {I : Finset W.Being} {base : C.State → ℝ} {v f : W.Being → ℝ} {R : ℝ}

theorem register_superior_iff [Nonempty C.State] (h : ∀ s, C.welfare l s d = base s - ∑ i ∈ I, v i)
    (h' : ∀ s, C.welfare l' s d = base s - (R + ∑ i ∈ I, f i)) (hrest : ∀ s b, b ≠ d → C.welfare l' s b = C.welfare l s b) :
    C.Superior l' l ↔ R + ∑ i ∈ I, f i < ∑ i ∈ I, v i := by
  constructor
  · intro hs
    by_contra hn
    refine not_superior_of_le (fun s b => ?_) hs
    by_cases hb : b = d
    · subst hb; rw [h, h']; linarith
    · exact (hrest s b hb).le
  · intro hlt
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    refine superior_of_paretoBetter ⟨fun s b => ?_, s₀, d, by rw [h, h']; linarith⟩
    by_cases hb : b = d
    · subst hb; rw [h, h']; linarith
    · exact (hrest s b hb).ge

theorem register_superior_of_number [Nonempty C.State] {v f : ℝ} (h : ∀ s, C.welfare l s d = base s - I.card * v)
    (h' : ∀ s, C.welfare l' s d = base s - (R + I.card * f)) (hrest : ∀ s b, b ≠ d → C.welfare l' s b = C.welfare l s b) :
    C.Superior l' l ↔ R < I.card * (v - f) := by
  rw [← CommercialFinance.register_cheaper_iff]
  have := register_superior_iff (C := C) (l := l) (l' := l') (d := d) (I := I) (base := base) (v := fun _ => v) (f := fun _ => f) (R := R)
    (by simpa using h) (by simpa using h') hrest
  simpa using this

theorem register_saving {v f : C.State → W.Being → ℝ} {R : C.State → ℝ} (h : ∀ s, C.welfare l s d = base s - ∑ i ∈ I, v s i)
    (h' : ∀ s, C.welfare l' s d = base s - (R s + ∑ i ∈ I, f s i)) (hrest : ∀ s b, b ≠ d → C.welfare l' s b = C.welfare l s b)
    (hle : ∀ s, R s + ∑ i ∈ I, f s i ≤ ∑ i ∈ I, v s i) (hlt : ∃ s, R s + ∑ i ∈ I, f s i < ∑ i ∈ I, v s i) :
    Contract.Saving C l l' d (fun s => ∑ i ∈ I, v s i - (R s + ∑ i ∈ I, f s i)) where
  gain s := by rw [h, h']; linarith
  others s b hb := (hrest s b hb).ge
  nonneg s := by linarith [hle s]
  pos := hlt.imp fun s hs => by linarith

theorem rate_covers {p v : ℝ} (hp : p < 1) : (1 - p) * (v / (1 - p) - v) + p * (0 - v) = 0 ∧ (1 - p) * (v / (1 - p)) = v := by
  have : 1 - p ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp

open Classical in

theorem register_in_rate {E : C.State → Prop} {e : W.Being → ℝ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) (hd : d ∉ I) (he : ∀ i ∈ I, 0 ≤ e i)
    (hE : ∃ s, E s) (hpos : ∃ i ∈ I, 0 < e i)
    (hdE : ∀ s, E s → C.welfare l' s d = C.welfare l s d + ∑ i ∈ I, e i / (1 - p)) (hdN : ∀ s, ¬ E s → C.welfare l' s d = C.welfare l s d)
    (hiE : ∀ s, E s → ∀ i ∈ I, C.welfare l' s i = C.welfare l s i - e i * p / (1 - p))
    (hiN : ∀ s, ¬ E s → ∀ i ∈ I, C.welfare l' s i = C.welfare l s i + e i)
    (hrest : ∀ s b, b ≠ d → b ∉ I → C.welfare l' s b = C.welfare l s b)
    (hlev : ∀ s s', ∀ i ∈ I, E s → E s' → 0 < e i → C.welfare l s d ≤ C.welfare l' s' i ∧ C.welfare l' s d ≤ C.welfare l s' i)
    (hch : ∀ i ∈ I, C.chance i ≤ C.chance d) : C.Superior l' l := by
  have h1 : 0 < 1 - p := by linarith
  have hx : ∀ i ∈ I, 0 ≤ e i * p / (1 - p) := fun i hi => div_nonneg (mul_nonneg (he i hi) hp) h1.le
  obtain ⟨s₀, hs₀⟩ := hE
  obtain ⟨i₀, hi₀, hei⟩ := hpos
  have hprob : 0 < ∑ s ∈ C.states with E s, C.prob s :=
    Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, Finset.mem_filter.2 ⟨C.mem_states s₀, hs₀⟩⟩
  have hsum : 0 < ∑ i ∈ I, e i := Finset.sum_pos' he ⟨i₀, hi₀, hei⟩
  refine BareFactsKept.harm_enough (t := d) (E := E) (d := ∑ i ∈ I, e i / (1 - p)) (P := I) (x := fun s i => if E s then e i * p / (1 - p) else 0)
    (Finset.sum_nonneg fun i hi => div_nonneg (he i hi) h1.le) hd (fun s hs => (hdE s hs).ge) (fun s hs => (hdN s hs).ge) (fun s i hi => ?_)
    (fun s i hi => ?_) (fun s b hb hbI => (hrest s b hb hbI).ge) (fun s s' i hi hs hx' => ?_) ?_
  · split_ifs
    · exact hx i hi
    · exact le_rfl
  · split_ifs with h
    · rw [hiE s h i hi]; linarith
    · rw [hiN s h i hi]; linarith [he i hi]
  · by_cases hs' : E s'
    · rw [ite_eq_left hs'] at hx' ⊢
      have hei' : 0 < e i := by
        rcases (he i hi).eq_or_lt with h | h
        · rw [← h] at hx'; simp at hx'
        · exact h
      have := hlev s s' i hi hs hs' hei'
      refine ⟨this.1, ?_⟩
      rw [hiE s' hs' i hi]
      have h3 := this.2
      rw [hdE s hs] at h3
      linarith
    · rw [ite_eq_right hs'] at hx'; exact absurd hx' (lt_irrefl _)
  · have e1 : ∑ s ∈ C.states, ∑ i ∈ I, C.prob s * C.chance i * (if E s then e i * p / (1 - p) else 0) =
        (∑ s ∈ C.states with E s, C.prob s) * ∑ i ∈ I, C.chance i * (e i * p / (1 - p)) := by
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      · simp
    rw [e1, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hprob
    calc ∑ i ∈ I, C.chance i * (e i * p / (1 - p)) ≤ ∑ i ∈ I, C.chance d * (e i * p / (1 - p)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hch i hi) (hx i hi)
      _ = C.chance d * (p / (1 - p) * ∑ i ∈ I, e i) := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ < C.chance d * (1 / (1 - p) * ∑ i ∈ I, e i) := by
          refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ?_ hsum) (C.chance_pos d)
          exact div_lt_div_of_pos_right hp1 h1
      _ = C.chance d * ∑ i ∈ I, e i / (1 - p) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

end Register

section Reward

variable {x y : W.Being}

theorem reward_superior {J : Finset W.Being} (hxJ : x ∉ J) {a p : C.State → W.Being → ℝ} {c : C.State → ℝ}
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x + (∑ j ∈ J, p s j - c s))
    (hJ : ∀ s, ∀ j ∈ J, C.welfare l' s j = C.welfare l s j + (a s j - p s j))
    (hrest : ∀ s b, b ≠ x → b ∉ J → C.welfare l s b ≤ C.welfare l' s b) (h1 : ∀ s, c s ≤ ∑ j ∈ J, p s j) (h2 : ∀ s, ∀ j ∈ J, p s j ≤ a s j)
    (h3 : ∃ s, c s < ∑ j ∈ J, a s j) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hS : C.Superior l' l := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
    · by_cases hb : b = x
      · subst hb; rw [hx]; linarith [h1 s]
      · by_cases hj : b ∈ J
        · rw [hJ s b hj]; linarith [h2 s b hj]
        · exact hrest s b hb hj
    · obtain ⟨s, hs⟩ := h3
      rcases (h1 s).lt_or_eq with h | h
      · exact ⟨s, x, by rw [hx]; linarith⟩
      · rw [h] at hs
        obtain ⟨j, hj, hlt⟩ := Finset.exists_lt_of_sum_lt hs
        exact ⟨s, j, by rw [hJ s j hj]; linarith⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem reward_superior_of_bounds [Nonempty C.State] (hxy : x ≠ y) {q c o v r : ℝ} (hq : 0 < q)
    (hx : ∀ s, C.welfare l' s x = C.welfare l s x + (q * r + o - c)) (hy : ∀ s, C.welfare l' s y = C.welfare l s y + (q * v - q * r - o))
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) (h1 : (c - o) / q ≤ r) (h2 : r ≤ v - o / q) (h3 : c < q * v) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have h1' : c - o ≤ r * q := (div_le_iff₀ hq).1 h1
  have h2' : q * r + o ≤ q * v := by
    have := mul_le_mul_of_nonneg_left h2 hq.le
    rw [mul_sub, mul_div_cancel₀ o hq.ne'] at this
    linarith
  refine reward_superior (x := x) (J := {y}) (by simpa using hxy) (a := fun _ _ => q * v) (p := fun _ _ => q * r + o) (c := fun _ => c)
    (fun s => by rw [hx, Finset.sum_singleton]) (fun s j hj => ?_) (fun s b hb hj => hrest s b hb (by simpa using hj))
    (fun s => by rw [Finset.sum_singleton]; linarith) (fun _ _ _ => h2') ⟨s₀, by rw [Finset.sum_singleton]; exact h3⟩
  rw [Finset.mem_singleton.1 hj, hy]; ring

open Classical in

theorem reward_as_it_falls (hxy : x ≠ y) {E F : C.State → Prop} {c r v : ℝ} (hc : 0 ≤ c) (hcr : c ≤ r) (hrv : r ≤ v)
    (hxE : ∀ s, E s → C.welfare l' s x = C.welfare l s x - c + r) (hxF : ∀ s, F s → C.welfare l' s x = C.welfare l s x - c)
    (hyE : ∀ s, E s → C.welfare l' s y = C.welfare l s y + v - r)
    (hyF : ∀ s, ¬ E s → C.welfare l s y ≤ C.welfare l' s y) (hxN : ∀ s, ¬ E s → ¬ F s → C.welfare l s x ≤ C.welfare l' s x)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hlev : ∀ s s', E s → F s' → C.welfare l s y ≤ C.welfare l s' x - c ∧ C.welfare l s y + v - r ≤ C.welfare l s' x)
    (hw : (∑ s ∈ C.states with F s, C.prob s) * (C.chance x * c) ≤ (∑ s ∈ C.states with E s, C.prob s) * (C.chance y * (v - r))) :
    C.Prefers l' l := by
  refine prefers_of_least (S := {x, y}) (z := fun s b => C.welfare l s b + (if b = y then (if E s then v - r else 0) else 0) -
    (if b = x then (if F s then c else 0) else 0)) (fun s b => ?_) (fun s b hb => ?_) (fun s b s' b' h1 h2 => ?_) ?_
  · by_cases h1 : b = y
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hxy)]
      split_ifs with h
      · rw [hyE s h]; linarith
      · linarith [hyF s h]
    · by_cases h2 : b = x
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl]
        split_ifs with h
        · rw [hxF s h]; linarith
        · by_cases hE : E s
          · rw [hxE s hE]; linarith
          · linarith [hxN s hE h]
      · rw [ite_eq_right h1, ite_eq_right h2]
        linarith [hrest s b h2 h1]
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [ite_eq_right hb.2, ite_eq_right hb.1]; ring
  · dsimp only at h1 h2 ⊢
    have hb : b = y ∧ E s := by
      by_contra hn
      rw [not_and_or] at hn
      have e1 : (if b = y then (if E s then v - r else 0) else 0) = 0 := by
        rcases hn with h | h
        · exact ite_eq_right h
        · rw [ite_eq_right h, ite_self]
      have e2 : 0 ≤ (if b = x then (if F s then c else 0) else 0) := by split_ifs <;> linarith
      rw [e1] at h1; linarith
    have hb' : b' = x ∧ F s' := by
      by_contra hn
      rw [not_and_or] at hn
      have e1 : (if b' = x then (if F s' then c else 0) else 0) = 0 := by
        rcases hn with h | h
        · exact ite_eq_right h
        · rw [ite_eq_right h, ite_self]
      have e2 : 0 ≤ (if b' = y then (if E s' then v - r else 0) else 0) := by split_ifs <;> linarith
      rw [e1] at h2; linarith
    obtain ⟨rfl, hs⟩ := hb
    obtain ⟨rfl, hs'⟩ := hb'
    have := hlev s s' hs hs'
    rw [ite_eq_left rfl, ite_eq_left hs, ite_eq_right (Ne.symm hxy), ite_eq_right hxy, ite_eq_left rfl, ite_eq_left hs']
    constructor <;> linarith [this.1, this.2]
  · have e1 : BareAnyTwo.net C {x, y} (fun s b => C.welfare l s b + (if b = y then (if E s then v - r else 0) else 0) -
        (if b = x then (if F s then c else 0) else 0)) (C.welfare l) =
        (∑ s ∈ C.states with E s, C.prob s) * (C.chance y * (v - r)) - (∑ s ∈ C.states with F s, C.prob s) * (C.chance x * c) := by
      unfold BareAnyTwo.net
      rw [Finset.sum_product, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_pair hxy]
      dsimp only
      rw [ite_eq_right hxy, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hxy)]
      split_ifs <;> ring
    rw [e1]; linarith

end Reward

section Release

variable {A U : Finset W.Being} {k : W.Being → ℝ} {D e : ℝ}

open Classical in

noncomputable def compliers (A : Finset W.Being) (k : W.Being → ℝ) (t : ℝ) : Finset W.Being := A.filter fun b => k b ≤ t

theorem compliers_same_iff (he : 0 ≤ e) (hD : 0 ≤ D) :
    compliers A k ((1 - e) * D) = compliers A k D ↔ ∀ b ∈ A, ¬ ((1 - e) * D < k b ∧ k b ≤ D) := by
  unfold compliers
  rw [Finset.filter_inj']
  have h : (1 - e) * D ≤ D := by nlinarith [mul_nonneg he hD]
  exact forall₂_congr fun b _ => ⟨fun h1 h2 => absurd (h1.2 h2.2) (not_le.2 h2.1), fun h1 =>
    ⟨fun h2 => h2.trans h, fun h2 => not_lt.1 fun h3 => h1 ⟨h3, h2⟩⟩⟩

theorem release_superior [Nonempty C.State] {h : ℝ} {base : C.State → W.Being → ℝ}
    {G : Finset W.Being → C.State → W.Being → ℝ} (he : 0 ≤ e) (hD : 0 < D) (hh : 0 < h) (hU : U.Nonempty)
    (hlU : ∀ s, ∀ b ∈ U, C.welfare l s b = base s b - D + G (compliers A k D) s b)
    (hlU' : ∀ s, ∀ b ∈ U, C.welfare l' s b = base s b - (1 - h) * D + G (compliers A k ((1 - e) * D)) s b)
    (hlA : ∀ s, ∀ b ∈ A, C.welfare l s b = base s b - min (k b) D + G (compliers A k D) s b)
    (hlA' : ∀ s, ∀ b ∈ A, C.welfare l' s b = base s b - min (k b) ((1 - e) * D) + G (compliers A k ((1 - e) * D)) s b)
    (hlo : ∀ s b, b ∉ A → b ∉ U → C.welfare l s b ≤ base s b + G (compliers A k D) s b)
    (hlo' : ∀ s b, b ∉ A → b ∉ U → base s b + G (compliers A k ((1 - e) * D)) s b ≤ C.welfare l' s b)
    (hgap : ∀ b ∈ A, ¬ ((1 - e) * D < k b ∧ k b ≤ D)) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hsame := (compliers_same_iff (A := A) (k := k) he hD.le).2 hgap
  rw [hsame] at hlU' hlA' hlo'
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨u, hu⟩ := hU
  have hg : ∀ s, ∀ b ∈ U, C.welfare l s b < C.welfare l' s b := fun s b hb => by
    rw [hlU s b hb, hlU' s b hb]; nlinarith [mul_pos hh hD]
  have hS : C.Superior l' l := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, s₀, u, hg s₀ u hu⟩
    by_cases hA : b ∈ A
    · rw [hlA s b hA, hlA' s b hA]
      have : min (k b) ((1 - e) * D) ≤ min (k b) D := min_le_min le_rfl (by nlinarith [mul_nonneg he hD.le])
      linarith
    · by_cases hb : b ∈ U
      · exact (hg s b hb).le
      · exact (hlo s b hA hb).trans (hlo' s b hA hb)
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem no_gap_of_no_error (b : W.Being) : ¬ ((1 - (0 : ℝ)) * D < k b ∧ k b ≤ D) := by
  rintro ⟨h1, h2⟩; linarith

end Release

section Appeal

variable {ι : Type*} {I : Finset ι} {lA lF : C.Law} {base : C.State → W.Being → ℝ} {L eF eA κ : C.State → ι → W.Being → ℝ}

theorem appeal_superior (hF : ∀ s b, C.welfare lF s b = base s b - ∑ i ∈ I, eF s i b * L s i b)
    (hA : ∀ s b, C.welfare lA s b = base s b - ∑ i ∈ I, (eA s i b * L s i b + κ s i b))
    (h : ∀ s b, ∀ i ∈ I, κ s i b ≤ (eF s i b - eA s i b) * L s i b) :
    C.Prefers lA lF ∧ ((∃ s b, ∃ i ∈ I, κ s i b < (eF s i b - eA s i b) * L s i b) →
      C.Superior lA lF ∧ (lA ∈ C.feasible → ¬ C.Justified lF)) := by
  have hi : ∀ s b, ∀ i ∈ I, eA s i b * L s i b + κ s i b ≤ eF s i b * L s i b := fun s b i hi => by linarith [h s b i hi]
  have hle : ∀ s b, C.welfare lF s b ≤ C.welfare lA s b := fun s b => by
    rw [hF, hA]; linarith [Finset.sum_le_sum (hi s b)]
  refine ⟨prefers_of_le hle, fun ⟨s, b, i, hiI, hlt⟩ => ?_⟩
  have hS : C.Superior lA lF := superior_of_paretoBetter ⟨hle, s, b, by
    rw [hF, hA]; linarith [Finset.sum_lt_sum (hi s b) ⟨i, hiI, by linarith⟩]⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem chance_not_raised {eF eA L κ : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (h : κ ≤ (eF - eA) * L) : eA ≤ eF := by
  by_contra hn
  push Not at hn
  linarith [mul_neg_of_neg_of_pos (sub_neg.2 hn) hL]

theorem appeal_option (hF : ∀ s b, C.welfare lF s b = base s b - ∑ i ∈ I, eF s i b * L s i b)
    (hA : ∀ s b, C.welfare lA s b = base s b - ∑ i ∈ I, (eA s i b * L s i b + κ s i b))
    (h : ∀ s b, ∀ i ∈ I, κ s i b ≤ (eF s i b - eA s i b) * L s i b) : Nonempty (ResidueRules.AppealOption C lA lF) :=
  ⟨{ gain := fun s b => C.welfare lA s b - C.welfare lF s b
     gain_nonneg := fun s b => by
      rw [hF, hA]
      linarith [Finset.sum_le_sum fun i (hi : i ∈ I) => (by linarith [h s b i hi] : eA s i b * L s i b + κ s i b ≤ eF s i b * L s i b)]
     welfare_eq := fun s b => by ring }⟩

variable {x y : W.Being} {q e r z ℓ k : ℝ} {m : C.State → W.Being → ℝ}

def underFinality (q e ℓ : ℝ) : ℝ := q * e * ℓ

def underAppeal (q e r z ℓ k : ℝ) : ℝ := q * (e * (1 - r) + (1 - e) * z) * ℓ + (q * e + (1 - q) * (1 - e)) * k

theorem appeal_of_either_side [Nonempty C.State] (hxF : ∀ s, C.welfare lF s x = m s x - underFinality q e ℓ)
    (hyF : ∀ s, C.welfare lF s y = m s y - underFinality (1 - q) e ℓ) (hxA : ∀ s, C.welfare lA s x = m s x - underAppeal q e r z ℓ k)
    (hyA : ∀ s, C.welfare lA s y = m s y - underAppeal (1 - q) e r z ℓ k) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lF s b ≤ C.welfare lA s b)
    (h1 : (q * e + (1 - q) * (1 - e)) * k ≤ q * (e * r - (1 - e) * z) * ℓ)
    (h2 : ((1 - q) * e + q * (1 - e)) * k ≤ (1 - q) * (e * r - (1 - e) * z) * ℓ) (hlt : k < (e * r - (1 - e) * z) * ℓ) : C.Superior lA lF := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  unfold underFinality at hxF hyF
  unfold underAppeal at hxA hyA
  have hx : ∀ s, C.welfare lA s x - C.welfare lF s x = q * (e * r - (1 - e) * z) * ℓ - (q * e + (1 - q) * (1 - e)) * k := fun s => by
    rw [hxF, hxA]; ring
  have hy : ∀ s, C.welfare lA s y - C.welfare lF s y = (1 - q) * (e * r - (1 - e) * z) * ℓ - ((1 - q) * e + q * (1 - e)) * k := fun s => by
    rw [hyF, hyA]; ring
  refine superior_of_paretoBetter ⟨fun s b => ?_, s₀, ?_⟩
  · by_cases hbx : b = x
    · subst hbx; linarith [hx s]
    · by_cases hby : b = y
      · subst hby; linarith [hy s]
      · exact hrest s b hbx hby
  · by_contra hn
    push Not at hn
    have e1 : (q * (e * r - (1 - e) * z) * ℓ - (q * e + (1 - q) * (1 - e)) * k) +
        ((1 - q) * (e * r - (1 - e) * z) * ℓ - ((1 - q) * e + q * (1 - e)) * k) = (e * r - (1 - e) * z) * ℓ - k := by ring
    linarith [hn x, hn y, hx s₀, hy s₀]

theorem appeal_of_either_side_iff [Nonempty C.State] (hF : ∀ s b, b = x ∨ b = y → C.welfare lF s b = m s b - underFinality (1 / 2) e ℓ)
    (hA : ∀ s b, b = x ∨ b = y → C.welfare lA s b = m s b - underAppeal (1 / 2) e r z ℓ k)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lA s b = C.welfare lF s b) : C.Superior lA lF ↔ k < (e * r - (1 - e) * z) * ℓ := by
  constructor
  · intro hs
    by_contra hn
    refine not_superior_of_le (fun s b => ?_) hs
    by_cases hb : b = x ∨ b = y
    · rw [hF s b hb, hA s b hb]; unfold underFinality underAppeal; linarith
    · rw [not_or] at hb; exact (hrest s b hb.1 hb.2).le
  · intro hlt
    have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    refine appeal_of_either_side (x := x) (y := y) (q := 1 / 2) (m := m) (fun s => hF s x (Or.inl rfl)) (fun s => ?_) (fun s => hA s x (Or.inl rfl))
      (fun s => ?_) (fun s b hx hy => (hrest s b hx hy).ge) (by linarith) (by linarith) hlt
    · rw [e1]; exact hF s y (Or.inr rfl)
    · rw [e1]; exact hA s y (Or.inr rfl)

end Appeal

section Cases

open Checks.TwoOffices (world)

noncomputable def tR (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if l then 6 else 4) else 10

theorem register_case : (SmallTable.mk tR).Superior true false := by
  have : Nonempty (SmallTable.mk tR).State := ⟨(0 : Fin 3)⟩
  refine (register_superior_iff (C := SmallTable.mk tR) (d := (0 : Fin 5)) (I := ({1, 2} : Finset (Fin 5))) (base := fun _ => 10)
    (v := fun _ => 3) (f := fun _ => 1) (R := 2) (fun s => ?_) (fun s => ?_) (fun s b hb => ?_)).2 ?_
  · show tR false s 0 = _; simp [tR]; norm_num
  · show tR true s 0 = _; simp [tR]; norm_num
  · show tR true s b = tR false s b
    have : b ≠ (0 : Fin 5) := hb
    simp [tR, this]
  · simp; norm_num

noncomputable def tI (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l ∧ s ≠ 2 then 7 else 4) else if b = 1 then (if l then (if s = 2 then 12 else 9) else 10) else 10

theorem rate_case : (SmallTable.mk tI).Superior true false := by
  refine register_in_rate (C := SmallTable.mk tI) (d := (0 : Fin 5)) (I := ({1} : Finset (Fin 5))) (E := fun s : Fin 3 => s ≠ 2)
    (e := fun _ => 2) (p := 1 / 3) (by norm_num) (by norm_num) (by simp) (fun _ _ => by norm_num) ⟨(0 : Fin 3), by decide⟩
    ⟨(1 : Fin 5), by simp, by norm_num⟩ (fun s hs => ?_) (fun s hs => ?_) (fun s hs i hi => ?_) (fun s hs i hi => ?_)
    (fun s b hb hb' => ?_) (fun s s' i hi hs hs' _ => ?_) (fun _ _ => le_rfl)
  · have : (s : Fin 3) ≠ 2 := hs
    show tI true s 0 = tI false s 0 + _; simp [tI, this]; norm_num
  · have : (s : Fin 3) = 2 := not_not.1 hs
    show tI true s 0 = tI false s 0; simp [tI, this]
  · have : (s : Fin 3) ≠ 2 := hs
    rw [Finset.mem_singleton.1 hi]
    show tI true s 1 = tI false s 1 - _; simp [tI, this]; norm_num
  · have : (s : Fin 3) = 2 := not_not.1 hs
    rw [Finset.mem_singleton.1 hi]
    show tI true s 1 = tI false s 1 + _; simp [tI, this]; norm_num
  · have h0 : b ≠ (0 : Fin 5) := hb
    have h1 : b ≠ (1 : Fin 5) := fun h => hb' (Finset.mem_singleton.2 h)
    show tI true s b = tI false s b; simp [tI, h0, h1]
  · have h : (s : Fin 3) ≠ 2 := hs
    have h' : (s' : Fin 3) ≠ 2 := hs'
    rw [Finset.mem_singleton.1 hi]
    show tI false s 0 ≤ tI true s' 1 ∧ tI true s 0 ≤ tI false s' 1
    simp [tI, h, h']; norm_num

noncomputable def tB (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 9 else 8) else if b = 1 then (if l then 4 else 1) else 10

theorem reward_case : (SmallTable.mk tB).Superior true false := by
  have : Nonempty (SmallTable.mk tB).State := ⟨(0 : Fin 3)⟩
  refine (reward_superior_of_bounds (C := SmallTable.mk tB) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (by decide) (q := 1 / 2) (c := 6) (o := 2)
    (v := 20) (r := 10) (by norm_num) (fun s => ?_) (fun s => ?_) (fun s b h0 h1 => ?_) (by norm_num) (by norm_num) (by norm_num)).1
  · show tB true s 0 = tB false s 0 + _; simp [tB]; norm_num
  · show tB true s 1 = tB false s 1 + _; simp [tB]; norm_num
  · have h0' : b ≠ (0 : Fin 5) := h0
    have h1' : b ≠ (1 : Fin 5) := h1
    show tB false s b ≤ tB true s b; simp [tB, h0', h1']

noncomputable def tF (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then (if s = 2 then 7 else 11) else 9) else if b = 1 then (if l ∧ s ≠ 2 then 7 else 1) else 10

theorem reward_falls_case : (SmallTable.mk tF).Prefers true false := by
  refine reward_as_it_falls (C := SmallTable.mk tF) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (by decide) (E := fun s : Fin 3 => s ≠ 2)
    (F := fun s : Fin 3 => s = 2) (c := 2) (r := 4) (v := 10) (by norm_num) (by norm_num) (by norm_num) (fun s hs => ?_)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs hs' => absurd hs' hs) (fun s b h0 h1 => ?_) (fun s s' hs hs' => ?_) ?_
  · have : (s : Fin 3) ≠ 2 := hs
    show tF true s 0 = tF false s 0 - _ + _; simp [tF, this]; norm_num
  · have : (s : Fin 3) = 2 := hs
    show tF true s 0 = tF false s 0 - _; simp [tF, this]; norm_num
  · have : (s : Fin 3) ≠ 2 := hs
    show tF true s 1 = tF false s 1 + _ - _; simp [tF, this]; norm_num
  · have : (s : Fin 3) = 2 := not_not.1 hs
    show tF false s 1 ≤ tF true s 1; simp [tF, this]
  · have h0' : b ≠ (0 : Fin 5) := h0
    have h1' : b ≠ (1 : Fin 5) := h1
    show tF false s b ≤ tF true s b; simp [tF, h0', h1']
  · show tF false s 1 ≤ tF false s' 0 - _ ∧ tF false s 1 + _ - _ ≤ tF false s' 0
    simp [tF]; norm_num
  · rw [Finset.sum_filter, Finset.sum_filter]
    show (∑ s : Fin 3, @ite ℝ (s = 2) (Classical.propDecidable _) 1 0) * (1 * 2) ≤
      (∑ s : Fin 3, @ite ℝ (s ≠ 2) (Classical.propDecidable _) 1 0) * (1 * (10 - 4))
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp; norm_num

noncomputable def tD (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 8 else if b = 1 then (if l then 7 else 6) else if b = 2 then (if l then 10 else 6) else if b = 3 then 12 else 10

theorem release_case : (SmallTable.mk tD).Superior true false := by
  have : Nonempty (SmallTable.mk tD).State := ⟨(0 : Fin 3)⟩
  have m : ∀ t : ℝ, 2 ≤ t → t < 5 → ∀ b : Fin 5, (b ∈ compliers (W := world) ({0, 1} : Finset (Fin 5)) (fun b : Fin 5 => if b = 0 then 2 else 5) t) ↔ b = 0 := by
    intro t h1 h2 b
    unfold compliers
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩
      by_contra hb
      dsimp only at h
      rw [ite_eq_right hb] at h; linarith
    · rintro rfl
      exact ⟨by simp, by dsimp only; rw [ite_eq_left rfl]; exact h1⟩
  have m1 := (m 4 (by norm_num) (by norm_num) 0).2 rfl
  have m2 := (m 3 (by norm_num) (by norm_num) 0).2 rfl
  classical
  refine (release_superior (C := SmallTable.mk tD) (A := ({0, 1} : Finset (Fin 5))) (U := ({2} : Finset (Fin 5)))
    (k := fun b : Fin 5 => if b = 0 then 2 else 5) (D := 4) (e := 1 / 4) (h := 1) (base := fun _ _ => 10)
    (G := fun S _ b => if b = (3 : Fin 5) ∧ (0 : Fin 5) ∈ S then 2 else 0) (by norm_num) (by norm_num) (by norm_num) ⟨(2 : Fin 5), by simp⟩
    (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b h1 h2 => ?_) (fun s b h1 h2 => ?_)
    (fun b hb => ?_)).1
  · rw [Finset.mem_singleton.1 hb]
    show tD false s 2 = _; simp [tD]; norm_num
  · rw [Finset.mem_singleton.1 hb]
    show tD true s 2 = _; simp [tD]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · show tD false s 0 = _; simp [tD]; norm_num
    · rw [Finset.mem_singleton.1 hb]
      show tD false s 1 = _; simp [tD]; norm_num
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · show tD true s 0 = _; simp [tD]; norm_num
    · rw [Finset.mem_singleton.1 hb]
      show tD true s 1 = _; simp [tD]; norm_num
  · show tD false s b ≤ _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
    have a0 : b ≠ (0 : Fin 5) := h1.1
    have a1 : b ≠ (1 : Fin 5) := h1.2
    have a2 : b ≠ (2 : Fin 5) := h2
    by_cases a3 : b = (3 : Fin 5)
    · simp [tD, a3, m1]; norm_num
    · simp [tD, a0, a1, a2, a3]
  · show _ ≤ tD true s b
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
    have a0 : b ≠ (0 : Fin 5) := h1.1
    have a1 : b ≠ (1 : Fin 5) := h1.2
    have a2 : b ≠ (2 : Fin 5) := h2
    by_cases a3 : b = (3 : Fin 5)
    · have h3 : (1 - 1 / 4) * 4 = (3 : ℝ) := by norm_num
      simp only [h3]
      simp [tD, a3, m2]; norm_num
    · simp [tD, a0, a1, a2, a3]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · norm_num
    · rw [Finset.mem_singleton.1 hb]
      show ¬ (_ < (if (1 : Fin 5) = 0 then (2 : ℝ) else 5) ∧ (if (1 : Fin 5) = 0 then (2 : ℝ) else 5) ≤ 4)
      norm_num

noncomputable def tA (k : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 ∨ b = 1 then 10 - (if l then underAppeal (1 / 2) (1 / 5) (3 / 4) (1 / 20) 8 k else underFinality (1 / 2) (1 / 5) 8) else 10

theorem appeal_case (k : ℝ) : (SmallTable.mk (tA k)).Superior true false ↔ k < 22 / 25 := by
  have : Nonempty (SmallTable.mk (tA k)).State := ⟨(0 : Fin 3)⟩
  have h := appeal_of_either_side_iff (C := SmallTable.mk (tA k)) (lA := true) (lF := false) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (m := fun _ _ => 10)
    (e := 1 / 5) (r := 3 / 4) (z := 1 / 20) (ℓ := 8) (k := k) (fun s b hb => ?_) (fun s b hb => ?_) (fun s b h0 h1 => ?_)
  · rw [h]; norm_num
  · have hb' : b = (0 : Fin 5) ∨ b = (1 : Fin 5) := hb
    show tA k false s b = _
    simp [tA, hb']
  · have hb' : b = (0 : Fin 5) ∨ b = (1 : Fin 5) := hb
    show tA k true s b = _
    simp [tA, hb']
  · have hb' : ¬ (b = (0 : Fin 5) ∨ b = (1 : Fin 5)) := not_or.2 ⟨h0, h1⟩
    show tA k true s b = tA k false s b
    simp [tA, hb']

theorem appeal_parties_case : (SmallTable.mk (tA (1 / 2))).Superior true false := by
  classical
  refine ((appeal_superior (C := SmallTable.mk (tA (1 / 2))) (lA := true) (lF := false) (I := ({()} : Finset Unit)) (base := fun _ _ => 10)
    (L := fun _ _ _ => 8) (eF := fun _ _ b => if b = (0 : Fin 5) ∨ b = (1 : Fin 5) then 1 / 10 else 0)
    (eA := fun _ _ b => if b = (0 : Fin 5) ∨ b = (1 : Fin 5) then 9 / 200 else 0)
    (κ := fun _ _ b => if b = (0 : Fin 5) ∨ b = (1 : Fin 5) then 1 / 4 else 0) (fun s b => ?_) (fun s b => ?_) (fun s b i _ => ?_)).2
    ⟨(0 : Fin 3), (0 : Fin 5), (), by simp, ?_⟩).1
  · show tA (1 / 2) false s b = _
    rw [Finset.sum_singleton]
    by_cases hb : b = (0 : Fin 5) ∨ b = (1 : Fin 5)
    · simp only [tA, underFinality, hb]; norm_num
    · simp [tA, hb]
  · show tA (1 / 2) true s b = _
    rw [Finset.sum_singleton]
    by_cases hb : b = (0 : Fin 5) ∨ b = (1 : Fin 5)
    · simp only [tA, underAppeal, hb]; norm_num
    · simp [tA, hb]
  · dsimp only
    split_ifs <;> norm_num
  · norm_num

theorem appeal_too_dear {k : ℝ} (hk : 22 / 25 < k) : (SmallTable.mk (tA k)).Superior false true := by
  have h : underFinality (1 / 2) (1 / 5) 8 < underAppeal (1 / 2) (1 / 5) (3 / 4) (1 / 20) 8 k := by
    unfold underFinality underAppeal; linarith
  refine superior_of_paretoBetter ⟨fun s b => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩
  · show tA k true s b ≤ tA k false s b
    unfold tA
    by_cases hb : b = (0 : Fin 5) ∨ b = (1 : Fin 5)
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; linarith
    · rw [ite_eq_right hb, ite_eq_right hb]
  · show tA k true 0 0 < tA k false 0 0
    unfold tA
    rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; linarith

theorem both_sides_lose :
    (6 / 5 : ℝ) ≤ (1 / 2 * (1 / 5)) / (1 / 2 * (1 / 5) + (1 - 1 / 2) * (1 - 1 / 5)) * (3 / 4) * 8 ∧
    (1 / 2 * (1 / 5 * (1 - 3 / 4) + (1 - 1 / 5) * (1 / 20)) : ℝ) < 1 / 2 * (1 / 5) ∧
    underAppeal (1 / 2) (1 / 5) (3 / 4) (1 / 20) 8 (6 / 5) = 24 / 25 ∧ underFinality (1 / 2) (1 / 5) 8 = 4 / 5 ∧
    (SmallTable.mk (tA (6 / 5))).Superior false true :=
  ⟨by norm_num, by norm_num, by unfold underAppeal; norm_num, by unfold underFinality; norm_num, appeal_too_dear (by norm_num)⟩

theorem own_appeals_pay_both_lose :
    ((1 / 2 * (1 / 5) + (1 - 1 / 2) * (1 - 1 / 5)) * 1 : ℝ) < 1 / 2 * (1 / 5) * (3 / 4) * 8 ∧
    (1 / 2 * (1 / 5) * (3 / 4) * 8 - 1 / 2 * (1 - 1 / 5) * (1 / 20) * 8 : ℝ) = 11 / 25 ∧ (SmallTable.mk (tA 1)).Superior false true :=
  ⟨by norm_num, by norm_num, appeal_too_dear (by norm_num)⟩

end Cases

end Lex.PayerFacts
