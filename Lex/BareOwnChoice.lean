import Lex.BareAveraged
import Lex.BareCivilCases
import Lex.BareNobodyWorse
import Lex.CoreAPGCases

namespace Lex.BareOwnChoice

open Finset Contract Filter

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem not_superior_of_total {d : C.State → W.Being → ℝ} (hd : ∀ s b, C.welfare l' s b = C.welfare l s b + d s b)
    (h : ∃ᶠ T in atTop, 0 < ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * d s b) : ¬ C.Superior l l' := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hp).exists
  have h3 := h2 id chooser_id
  have e : C.value T id l' = C.value T id l + ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * d s b := by
    unfold Contract.value
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by simp only [id, hd]; ring
  linarith

section Vote

variable {lAge lTest lHyb : C.Law} {base pays : C.State → W.Being → ℝ} {c m : W.Being → ℝ} {young asks : W.Being → Prop} [DecidablePred young] [DecidablePred asks]

def bears (c m : W.Being → ℝ) (young asks : W.Being → Prop) [DecidablePred young] [DecidablePred asks] (b : W.Being) : ℝ :=
  if young b then (if asks b then c b else m b) else 0

theorem bears_le (hask : ∀ b, young b → (asks b → c b ≤ m b) ∧ (¬ asks b → m b ≤ c b)) (hc : ∀ b, 0 ≤ c b) (hm : ∀ b, 0 ≤ m b) (b : W.Being) :
    bears c m young asks b ≤ min (c b) (m b) := by
  unfold bears
  split_ifs with h1 h2
  · exact le_min le_rfl ((hask b h1).1 h2)
  · exact le_min ((hask b h1).2 h2) le_rfl
  · exact le_min (hc b) (hm b)

theorem presumption_facts [Nonempty C.State] (hA : ∀ s b, C.welfare lAge s b = base s b - m b) (hT : ∀ s b, C.welfare lTest s b = base s b - c b)
    (hH : ∀ s b, C.welfare lHyb s b = base s b - bears c m young asks b) (hask : ∀ b, young b → (asks b → c b ≤ m b) ∧ (¬ asks b → m b ≤ c b))
    (hc : ∀ b, 0 ≤ c b) (hm : ∀ b, 0 ≤ m b) :
    (¬ C.Superior lAge lHyb ∧ ¬ C.Superior lTest lHyb) ∧
      (lHyb ∈ C.feasible → ((∃ b, c b < m b) → ¬ C.Justified lAge) ∧ ((∃ b, m b < c b) → ¬ C.Justified lTest)) := by
  have hb := bears_le hask hc hm
  have h1 : ∀ s b, C.welfare lAge s b ≤ C.welfare lHyb s b := fun s b => by rw [hA, hH]; linarith [hb b, min_le_right (c b) (m b)]
  have h2 : ∀ s b, C.welfare lTest s b ≤ C.welfare lHyb s b := fun s b => by rw [hT, hH]; linarith [hb b, min_le_left (c b) (m b)]
  obtain ⟨s⟩ := ‹Nonempty C.State›
  refine ⟨⟨not_superior_of_le h1, not_superior_of_le h2⟩, fun hf => ⟨fun ⟨b, h⟩ => ?_, fun ⟨b, h⟩ => ?_⟩⟩
  · exact not_justified_of_superior hf (superior_of_paretoBetter ⟨h1, s, b, by rw [hA, hH]; linarith [hb b, min_le_left (c b) (m b)]⟩)
  · exact not_justified_of_superior hf (superior_of_paretoBetter ⟨h2, s, b, by rw [hT, hH]; linarith [hb b, min_le_right (c b) (m b)]⟩)

theorem presumption_total (hA : ∀ s b, C.welfare lAge s b = base s b - m b) (hT : ∀ s b, C.welfare lTest s b = base s b - c b)
    (hH : ∀ s b, C.welfare lHyb s b = base s b - bears c m young asks b - pays s b)
    (h1 : ∃ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * pays s b < ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (m b - bears c m young asks b))
    (h2 : ∃ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * pays s b < ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (c b - bears c m young asks b)) :
    ¬ C.Superior lAge lHyb ∧ ¬ C.Superior lTest lHyb := by
  have e : ∀ (g : W.Being → ℝ) (T : ℕ), ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (g b - bears c m young asks b - pays s b) =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (g b - bears c m young asks b) - ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * pays s b := fun g T => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine ⟨not_superior_of_total (d := fun s b => m b - bears c m young asks b - pays s b) (fun s b => by rw [hA, hH]; ring) (h1.mono fun T hT' => ?_),
    not_superior_of_total (d := fun s b => c b - bears c m young asks b - pays s b) (fun s b => by rw [hT, hH]; ring) (h2.mono fun T hT' => ?_)⟩
  · rw [e]; linarith
  · rw [e]; linarith

end Vote

theorem leave_superior {G : Finset W.Being} {base g κ : C.State → W.Being → ℝ} {leaves : C.State → W.Being → Prop} [∀ s b, Decidable (leaves s b)]
    (hM : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + g s b) (hO : ∀ s, ∀ b ∈ G, C.welfare l' s b = base s b + if leaves s b then -κ s b else g s b)
    (hI : ∀ s, ∀ b ∈ G, leaves s b → g s b ≤ -κ s b) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) :
    C.Prefers l' l ∧ ((∃ s, ∃ b ∈ G, leaves s b ∧ g s b < -κ s b) → C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l)) := by
  have h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    by_cases hb : b ∈ G
    · rw [hM s b hb, hO s b hb]
      split_ifs with hl
      · linarith [hI s b hb hl]
      · exact le_rfl
    · exact hout s b hb
  refine ⟨prefers_of_le h, fun ⟨s, b, hb, hl, hlt⟩ => ?_⟩
  have hP : C.ParetoBetter l' l := ⟨h, s, b, by rw [hM s b hb, hO s b hb, ite_eq_left hl]; linarith⟩
  exact ⟨superior_of_paretoBetter hP, fun hf => ⟨(BareNobodyWorse.better hP hf).1.2, fun cap => ((BareNobodyWorse.better hP hf).2 cap).2⟩⟩

theorem caps_iff {a b V q P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hq : 0 < q) (hqV : q < V) :
    ((∀ k, P * (min (a + V) k + min b k) + N * (min a k + min b k) ≤ P * (min (a + q) k + min (b - q + V) k) + N * (min (a + q) k + min (b - q) k)) ↔ b = a + q) ∧
      ((∀ k, P * (min (a + q) k + min (b - q + V) k) + N * (min (a + q) k + min (b - q) k) ≤ P * (min (a + V) k + min b k) + N * (min a k + min b k)) ↔ b = a + q) := by
  have tie : b = a + q → ∀ k, P * (min (a + V) k + min b k) + N * (min a k + min b k) = P * (min (a + q) k + min (b - q + V) k) + N * (min (a + q) k + min (b - q) k) := by
    rintro rfl k
    rw [show a + q - q + V = a + V by ring, show a + q - q = a by ring]; ring
  refine ⟨⟨fun h => ?_, fun h k => (tie h k).le⟩, ⟨fun h => ?_, fun h k => (tie h k).ge⟩⟩
  · rcases lt_trichotomy (b - q) a with h1 | h1 | h1
    · have hk := h (min a b)
      rw [min_eq_right ((min_le_left a b).trans (by linarith)), min_eq_right (min_le_right a b), min_eq_right (min_le_left a b), min_eq_left (le_min h1.le (by linarith))] at hk
      have u1 := min_le_right (a + q) (min a b)
      have u2 := min_le_right (b - q + V) (min a b)
      have u3 : b - q < min a b := lt_min h1 (by linarith)
      nlinarith [mul_pos hN (sub_pos.2 u3), mul_nonneg hP.le (sub_nonneg.2 u1), mul_nonneg hP.le (sub_nonneg.2 u2), mul_nonneg hN.le (sub_nonneg.2 u1)]
    · linarith
    · have hk := h (max (a + V) b)
      rw [min_eq_left (le_max_left _ _), min_eq_left (le_max_right _ _), min_eq_left (show a ≤ max (a + V) b from (by linarith : a ≤ a + V).trans (le_max_left _ _)),
        min_eq_left (show a + q ≤ max (a + V) b from (by linarith : a + q ≤ a + V).trans (le_max_left _ _)),
        min_eq_left (show b - q ≤ max (a + V) b from (by linarith : b - q ≤ b).trans (le_max_right _ _))] at hk
      have u1 : max (a + V) b < b - q + V := max_lt (by linarith) (by linarith)
      rw [min_eq_right u1.le] at hk
      nlinarith [mul_pos hP (sub_pos.2 u1)]
  · rcases lt_trichotomy (b - q) a with h1 | h1 | h1
    · have hk := h (max (a + q) (b - q + V))
      rw [min_eq_left (le_max_left _ _), min_eq_left (le_max_right _ _), min_eq_left (show b ≤ max (a + q) (b - q + V) from (by linarith : b ≤ b - q + V).trans (le_max_right _ _)),
        min_eq_left (show a ≤ max (a + q) (b - q + V) from (by linarith : a ≤ a + q).trans (le_max_left _ _)),
        min_eq_left (show b - q ≤ max (a + q) (b - q + V) from (by linarith : b - q ≤ a + q).trans (le_max_left _ _))] at hk
      have u1 : max (a + q) (b - q + V) < a + V := max_lt (by linarith) (by linarith)
      rw [min_eq_right u1.le] at hk
      nlinarith [mul_pos hP (sub_pos.2 u1)]
    · linarith
    · have hk := h (min (a + q) (b - q))
      rw [min_eq_right (min_le_left _ _), min_eq_right (show min (a + q) (b - q) ≤ b - q + V from (min_le_right _ _).trans (by linarith)), min_eq_right (min_le_right (a + q) (b - q)),
        min_eq_right (show min (a + q) (b - q) ≤ a + V from (min_le_left _ _).trans (by linarith)), min_eq_right (show min (a + q) (b - q) ≤ b from (min_le_right _ _).trans (by linarith)),
        min_eq_left (le_min (by linarith) h1.le)] at hk
      have u3 : a < min (a + q) (b - q) := lt_min (by linarith) h1
      nlinarith [mul_pos hN (sub_pos.2 u3)]

section Sale

variable {x y : W.Being} {a b q V : ℝ} {good : C.State → Prop} [DecidablePred good]

open Classical in

theorem sum_two (hxy : x ≠ y) (hch : C.chance x = C.chance y) {w : C.State → W.Being → ℝ} {xg xb yg yb : ℝ} (hx : ∀ s, w s x = if good s then xg else xb)
    (hy : ∀ s, w s y = if good s then yg else yb) (k : ℝ) :
    ∑ i ∈ C.states ×ˢ ({x, y} : Finset W.Being), C.prob i.1 * C.chance i.2 * min (w i.1 i.2) k =
      C.chance x * ((∑ s ∈ C.states with good s, C.prob s) * (min xg k + min yg k) + (∑ s ∈ C.states with ¬ good s, C.prob s) * (min xb k + min yb k)) := by
  rw [Finset.sum_product, ← Finset.sum_filter_add_sum_filter_not C.states good, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hg := (Finset.mem_filter.1 hs).2
    rw [Finset.sum_pair hxy, hx, hy, ite_eq_left hg, ite_eq_left hg, ← hch]; ring
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hg := (Finset.mem_filter.1 hs).2
    rw [Finset.sum_pair hxy, hx, hy, ite_eq_right hg, ite_eq_right hg, ← hch]; ring

theorem sale_iff (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : ∃ s, good s) (hb : ∃ s, ¬ good s) (hq : 0 < q) (hqV : q < V)
    (hlx : ∀ s, C.welfare l s x = if good s then a + V else a) (hly : ∀ s, C.welfare l s y = b)
    (hsx : ∀ s, C.welfare l' s x = a + q) (hsy : ∀ s, C.welfare l' s y = if good s then b - q + V else b - q)
    (hrest : ∀ s z, z ≠ x → z ≠ y → C.welfare l' s z = C.welfare l s z) :
    (C.Prefers l' l ↔ b = a + q) ∧ (C.Prefers l l' ↔ b = a + q) := by
  classical
  have ho : ∀ s z, z ∉ ({x, y} : Finset W.Being) → C.welfare l' s z = C.welfare l s z := fun s z hz => by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hrest s z hz.1 hz.2
  have hP : 0 < ∑ s ∈ C.states with good s, C.prob s := by
    obtain ⟨s, hs⟩ := hg
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, hs⟩⟩
  have hN : 0 < ∑ s ∈ C.states with ¬ good s, C.prob s := by
    obtain ⟨s, hs⟩ := hb
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, hs⟩⟩
  have e1 := fun k => sum_two (C := C) hxy hch hlx (yg := b) (yb := b) (fun s => by rw [hly, ite_self]) k
  have e2 := fun k => sum_two (C := C) hxy hch (good := good) (xg := a + q) (xb := a + q) (w := C.welfare l') (fun s => by rw [hsx, ite_self]) hsy k
  obtain ⟨c1, c2⟩ := caps_iff (a := a) (b := b) hP hN hq hqV
  constructor
  · rw [BareAnyTwo.prefers_iff_caps ho, ← c1]
    exact forall_congr' fun k => by rw [e1, e2]; exact mul_le_mul_iff_right₀ (C.chance_pos x)
  · rw [BareAnyTwo.prefers_iff_caps (S := {x, y}) fun s z hz => (ho s z hz).symm, ← c2]
    exact forall_congr' fun k => by rw [e1, e2]; exact mul_le_mul_iff_right₀ (C.chance_pos x)

theorem sale_not_superior (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : ∃ s, good s) (hb : ∃ s, ¬ good s) (hq : 0 < q) (hqV : q < V)
    (hlx : ∀ s, C.welfare l s x = if good s then a + V else a) (hly : ∀ s, C.welfare l s y = b)
    (hsx : ∀ s, C.welfare l' s x = a + q) (hsy : ∀ s, C.welfare l' s y = if good s then b - q + V else b - q)
    (hrest : ∀ s z, z ≠ x → z ≠ y → C.welfare l' s z = C.welfare l s z) : ¬ C.Superior l' l ∧ ¬ C.Superior l l' := by
  obtain ⟨h1, h2⟩ := sale_iff hxy hch hg hb hq hqV hlx hly hsx hsy hrest
  constructor
  · rintro ⟨hp, φ, hφ, hev⟩
    obtain ⟨T, t1, t2⟩ := (hev.and (h2.2 (h1.1 hp))).exists
    exact absurd (t2 φ hφ) (not_le.2 t1)
  · rintro ⟨hp, φ, hφ, hev⟩
    obtain ⟨T, t1, t2⟩ := (hev.and (h1.2 (h2.1 hp))).exists
    exact absurd (t2 φ hφ) (not_le.2 t1)

end Sale

noncomputable def claimMean (C : Contract W) (X : C.State → ℝ) (s : C.State) : ℝ := C.classSum X s / C.classWeight s

theorem sale_averaged {cap : W.Being → Prop} {x y : W.Being} (hxy : x ≠ y) (hcx : cap x) (hcy : cap y) {a b : ℝ} {X κ : C.State → ℝ} {q v : ℝ}
    (hlx : ∀ s, C.welfare l s x = a + X s) (hly : ∀ s, C.welfare l s y = b) (hsx : ∀ s, C.welfare l' s x = a + v) (hsy : ∀ s, C.welfare l' s y = b + (X s - κ s) - q)
    (hrest : ∀ s z, z ≠ x → z ≠ y → C.welfare l' s z = C.welfare l s z)
    (hbuy : ∀ s, q ≤ claimMean C (fun s => X s - κ s) s) (hsell : ∀ s, claimMean C X s ≤ v) :
    (C.SuperiorAPG cap l' l ↔ ∃ s, q < claimMean C (fun s => X s - κ s) s ∨ claimMean C X s < v) ∧ ¬ C.SuperiorAPG cap l l' := by
  have cls : ∀ (z : ℝ) (Y : C.State → ℝ) (w : C.State → W.Being → ℝ) (o : W.Being), (∀ s, w s o = z + Y s) → ∀ s, C.conductPart w s o = z + claimMean C Y s := fun z Y w o hw s => by
    have hW := (classWeight_pos (C := C) s).ne'
    rw [conductPart_eq, show (fun t => w t o) = fun t => (fun _ => z) t + Y t from funext hw, classSum_add, classSum_const (f := fun _ => z) (fun _ _ => rfl)]
    unfold claimMean
    field_simp
  have mean0 : ∀ s, claimMean C (fun _ => 0) s = 0 := fun s => by
    unfold claimMean Contract.classSum; simp
  have p1 : ∀ s, C.apgProfile cap (C.welfare l) s x = a + claimMean C X s := fun s => by unfold Contract.apgProfile; rw [ite_eq_left hcx, cls a X _ x hlx]
  have p2 : ∀ s, C.apgProfile cap (C.welfare l') s x = a + v := fun s => by
    unfold Contract.apgProfile; rw [ite_eq_left hcx, cls (a + v) (fun _ => 0) _ x (fun s => by rw [hsx, add_zero]), mean0, add_zero]
  have p3 : ∀ s, C.apgProfile cap (C.welfare l) s y = b := fun s => by
    unfold Contract.apgProfile; rw [ite_eq_left hcy, cls b (fun _ => 0) _ y (fun s => by rw [hly, add_zero]), mean0, add_zero]
  have p4 : ∀ s, C.apgProfile cap (C.welfare l') s y = b - q + claimMean C (fun s => X s - κ s) s := fun s => by
    unfold Contract.apgProfile; rw [ite_eq_left hcy, cls (b - q) (fun s => X s - κ s) _ y (fun s => by rw [hsy]; ring)]
  have p5 : ∀ s z, z ≠ x → z ≠ y → C.apgProfile cap (C.welfare l') s z = C.apgProfile cap (C.welfare l) s z := fun s z h1 h2 => by
    unfold Contract.apgProfile
    split_ifs
    · exact conductPart_col (fun s => hrest s z h1 h2) s
    · exact hrest s z h1 h2
  have hle : ∀ s z, C.apgProfile cap (C.welfare l) s z ≤ C.apgProfile cap (C.welfare l') s z := fun s z => by
    by_cases h1 : z = x
    · subst h1; rw [p1, p2]; linarith [hsell s]
    · by_cases h2 : z = y
      · subst h2; rw [p3, p4]; linarith [hbuy s]
      · exact (p5 s z h1 h2).ge
  obtain ⟨r1, r2⟩ := BareAveraged.averaged_iff hle
  refine ⟨r1.trans ⟨fun ⟨s, z, hlt⟩ => ⟨s, ?_⟩, fun ⟨s, h⟩ => ?_⟩, r2⟩
  · by_cases h1 : z = x
    · subst h1; rw [p1, p2] at hlt; exact Or.inr (by linarith)
    · by_cases h2 : z = y
      · subst h2; rw [p3, p4] at hlt; exact Or.inl (by linarith)
      · exact absurd hlt (p5 s z h1 h2).not_gt
  · rcases h with h | h
    · exact ⟨s, y, by rw [p3, p4]; linarith⟩
    · exact ⟨s, x, by rw [p1, p2]; linarith⟩

theorem sale_pooled {G : Finset W.Being} {y : W.Being} (hy : y ∉ G) {a q v : W.Being → ℝ} {b κ : C.State → ℝ} {X : W.Being → C.State → ℝ}
    (hl : ∀ s, ∀ i ∈ G, C.welfare l s i = a i + X i s) (hly : ∀ s, C.welfare l s y = b s) (hs : ∀ s, ∀ i ∈ G, C.welfare l' s i = a i + v i)
    (hsy : ∀ s, C.welfare l' s y = b s + (∑ i ∈ G, X i s - κ s) - ∑ i ∈ G, q i) (hrest : ∀ s z, z ∉ G → z ≠ y → C.welfare l s z ≤ C.welfare l' s z)
    (hlot : ∀ s, ∑ i ∈ G, q i ≤ ∑ i ∈ G, X i s - κ s) (hv : ∀ i ∈ G, ∑ s ∈ C.states, C.prob s * X i s ≤ C.mass * v i) :
    C.Prefers l' l ∧ (((∃ i ∈ G, ∑ s ∈ C.states, C.prob s * X i s < C.mass * v i) ∨ ∃ s, ∑ i ∈ G, q i < ∑ i ∈ G, X i s - κ s) →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := by
  have e1 : ∀ i ∈ G, C.expWelfare l i = C.mass * a i + ∑ s ∈ C.states, C.prob s * X i s := fun i hi => by
    unfold Contract.expWelfare Contract.mass
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [hl s i hi]; ring
  have e2 : ∀ i ∈ G, C.expWelfare l' i = C.mass * a i + C.mass * v i := fun i hi => by
    unfold Contract.expWelfare Contract.mass
    rw [← mul_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [hs s i hi]
  have hy' : ∀ s, C.welfare l s y ≤ C.welfare l' s y := fun s => by rw [hly, hsy]; linarith [hlot s]
  have h : ∀ z, (∃ M, (∀ s, C.welfare l' s z = M) ∧ C.expWelfare l z ≤ C.expWelfare l' z) ∨ ∀ s, C.welfare l s z ≤ C.welfare l' s z := fun z => by
    by_cases h1 : z ∈ G
    · exact Or.inl ⟨a z + v z, fun s => hs s z h1, by rw [e1 z h1, e2 z h1]; linarith [hv z h1]⟩
    · by_cases h2 : z = y
      · subst h2; exact Or.inr hy'
      · exact Or.inr fun s => hrest s z h1 h2
  refine ⟨BareCivilCases.sure_prefers h, fun hs' => BareCivilCases.sure_superior h ?_⟩
  rcases hs' with ⟨i, hi, hlt⟩ | ⟨s, hlt⟩
  · exact ⟨i, by rw [e1 i hi, e2 i hi]; linarith⟩
  · refine ⟨y, ?_⟩
    unfold Contract.expWelfare
    exact Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (hy' t) (C.prob_pos t).le) ⟨s, C.mem_states s, mul_lt_mul_of_pos_left (by rw [hly, hsy]; linarith) (C.prob_pos s)⟩

theorem learns_best_iff {g u x k : ℝ} : max (g - u * x) 0 ≤ (1 - u) * g - k ↔ k ≤ u * (x - g) ∧ k ≤ (1 - u) * g := by
  rw [max_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem refrains : (2 : ℝ) < 3 / 4 * (20 - 4) ∧ (1 - 3 / 4) * (4 : ℝ) - 2 < 0 := by norm_num

noncomputable def wV : Fin 3 → Fin 3 → Fin 5 → ℝ := fun l _ b =>
  10 - if l = 0 then (if b = 0 then 3 else if b = 1 then 1 else 0) else if l = 1 then (if b = 0 then 1 else if b = 1 then 3 else 0) else (if b = 0 then 1 else if b = 1 then 1 else 0)

theorem numbers_presumption : ¬ (SmallTable.mk wV).Justified 0 ∧ ¬ (SmallTable.mk wV).Justified 1 := by
  have : Nonempty (SmallTable.mk wV).State := ⟨(0 : Fin 3)⟩
  have h := (presumption_facts (C := SmallTable.mk wV) (lAge := (0 : Fin 3)) (lTest := (1 : Fin 3)) (lHyb := (2 : Fin 3)) (base := fun _ _ => 10) (m := fun b : Fin 5 => if b = 0 then 3 else if b = 1 then 1 else 0)
    (c := fun b : Fin 5 => if b = 0 then 1 else if b = 1 then 3 else 0) (young := fun b : Fin 5 => b = 0 ∨ b = 1) (asks := fun b : Fin 5 => b = 0)
    (fun _ _ => by simp [wV]) (fun _ _ => by simp [wV]) (fun s b => by show wV 2 s b = _; fin_cases b <;> norm_num [wV, bears])
    (fun b hb => by rcases hb with rfl | rfl <;> norm_num) (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)).2 (Set.mem_univ _)
  exact ⟨h.1 ⟨(0 : Fin 5), by norm_num⟩, h.2 ⟨(1 : Fin 5), by norm_num⟩⟩

noncomputable def wW : Fin 3 → Fin 3 → Fin 5 → ℝ := fun l s b => if l = 2 ∧ b = 2 then 19 / 2 else wV l s b

theorem numbers_challenge : ¬ (SmallTable.mk wW).Superior 0 2 ∧ ¬ (SmallTable.mk wW).Superior 1 2 := by
  have e : ∀ (T : ℕ) (f : Fin 3 → Fin 5 → ℝ), ∑ s ∈ (SmallTable.mk wW).states, ∑ b ∈ Checks.TwoOffices.world.upto T, (SmallTable.mk wW).prob s * (SmallTable.mk wW).chance b * f s b = ∑ s : Fin 3, ∑ b : Fin 5, f s b := fun T f => by
    rw [Checks.TwoOffices.upto_eq T]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by show (1 : ℝ) * 1 * _ = _; ring
  refine presumption_total (C := SmallTable.mk wW) (lAge := (0 : Fin 3)) (lTest := (1 : Fin 3)) (lHyb := (2 : Fin 3)) (base := fun _ _ => 10) (pays := fun _ (b : Fin 5) => if b = 2 then 1 / 2 else 0) (m := fun b : Fin 5 => if b = 0 then 3 else if b = 1 then 1 else 0)
    (c := fun b : Fin 5 => if b = 0 then 1 else if b = 1 then 3 else 0) (young := fun b : Fin 5 => b = 0 ∨ b = 1) (asks := fun b : Fin 5 => b = 0)
    (fun _ _ => by simp [wW, wV]) (fun _ _ => by simp [wW, wV]) (fun s b => by show wW 2 s b = _; fin_cases b <;> norm_num [wW, wV, bears]) (Eventually.of_forall fun T => ?_).frequently (Eventually.of_forall fun T => ?_).frequently
  · refine (e T _).trans_lt (lt_of_lt_of_eq ?_ (e T _).symm)
    simp [Fin.sum_univ_five, bears]; norm_num
  · refine (e T _).trans_lt (lt_of_lt_of_eq ?_ (e T _).symm)
    simp [Fin.sum_univ_five, bears]; norm_num

noncomputable def wL : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b => if b = 0 then (if l then 9 else 7) else if b = 1 then 12 else 10

theorem numbers_leave : (SmallTable.mk wL).Superior true false ∧ ¬ (SmallTable.mk wL).Justified false := by
  have h := (leave_superior (C := SmallTable.mk wL) (l := false) (l' := true) (G := ({0, 1} : Finset (Fin 5))) (base := fun _ _ => 10) (g := fun _ (b : Fin 5) => if b = 0 then -3 else 2) (κ := fun _ _ => 1)
    (leaves := fun _ (b : Fin 5) => b = 0) (fun s b hb => by show wL _ s b = _; fin_cases hb <;> norm_num [wL]) (fun s b hb => by show wL _ s b = _; fin_cases hb <;> norm_num [wL])
    (fun s b hb hl => by subst hl; norm_num) (fun s b hb => by
      show wL _ s b ≤ wL _ s b
      have h0 : b ≠ 0 := fun e => hb (by subst e; decide)
      simp [wL, h0])).2 ⟨(0 : Fin 3), (0 : Fin 5), by decide, rfl, by norm_num⟩
  exact ⟨h.1, (h.2 (Set.mem_univ _)).1⟩

noncomputable def wC : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  if b = 0 then (if l then 5 + 3 else if s = 0 then 5 + 9 else 5) else if b = 1 then (if l then (if s = 0 then 20 - 3 + 9 else 20 - 3) else 20) else 0

theorem numbers_sale : ¬ (SmallTable.mk wC).Superior true false ∧ ¬ (SmallTable.mk wC).Superior false true :=
  sale_not_superior (C := SmallTable.mk wC) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (a := 5) (b := 20) (q := 3) (V := 9) (good := fun s : Fin 3 => s = 0) (by decide) rfl ⟨(0 : Fin 3), rfl⟩ ⟨(1 : Fin 3), by decide⟩
    (by norm_num) (by norm_num) (fun s => by simp [wC]) (fun s => by simp [wC]) (fun s => by simp [wC]) (fun s => by simp [wC]) (fun s z h0 h1 => by simp [wC, h0, h1])

noncomputable def wM : Bool → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s b => if b = 0 then (if l then 8 + 6 else 8 + if s.2 = 0 then 10 else 0) else (if l then 20 + ((if s.2 = 0 then 10 else 0) - 0) - 5 else 20)

theorem numbers_averaged : (CoreAPGCases.model Set.univ wM).SuperiorAPG (fun _ => True) true false := by
  have mean : ∀ s, claimMean (CoreAPGCases.model Set.univ wM) (fun s => if s.2 = 0 then 10 else 0) s = 5 := fun s => by
    unfold claimMean
    rw [CoreAPGCases.classSum_eq, CoreAPGCases.classWeight_eq]
    norm_num
  exact (sale_averaged (C := CoreAPGCases.model Set.univ wM) (l := false) (l' := true) (cap := fun _ => True) (x := (0 : Fin 2)) (y := (1 : Fin 2)) (by decide) trivial trivial (a := 8) (b := 20)
    (X := fun s => if s.2 = 0 then 10 else 0) (κ := fun _ => 0) (q := 5) (v := 6) (fun s => by simp [wM]) (fun s => by simp [wM]) (fun s => by simp [wM]) (fun s => by simp [wM])
    (fun s z h0 h1 => by fin_cases z <;> simp_all) (fun s => by simp only [sub_zero]; exact (mean s).ge) (fun s => by rw [mean]; norm_num)).1.2 ⟨((0 : Fin 2), (0 : Fin 2)), Or.inr (by rw [mean]; norm_num)⟩

noncomputable def wP : Bool → Fin 3 → Fin 5 → ℝ := fun l s b => if b.val < 3 then (if l then 5 + 4 else 5 + if s.val = b.val then 9 else 0) else 20

theorem numbers_pooled : (SmallTable.mk wP).Superior true false ∧ ¬ (SmallTable.mk wP).Justified false := by
  have e3 : ∀ f : Fin 5 → ℝ, ∑ i ∈ ({0, 1, 2} : Finset (Fin 5)), f i = f 0 + (f 1 + f 2) := fun f => by rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h := (sale_pooled (C := SmallTable.mk wP) (l := false) (l' := true) (G := ({0, 1, 2} : Finset (Fin 5))) (y := (3 : Fin 5)) (by decide) (a := fun _ => 5) (q := fun _ => 3) (v := fun _ => 4) (b := fun _ => 20) (κ := fun _ => 0)
    (X := fun (i : Fin 5) (s : Fin 3) => if s.val = i.val then 9 else 0) (fun s i hi => by show wP _ s i = _; fin_cases hi <;> simp [wP]) (fun s => by simp [wP])
    (fun s i hi => by show wP _ s i = _; fin_cases hi <;> norm_num [wP]) (fun s => by show wP true s 3 = _; rw [e3, e3]; fin_cases s <;> norm_num [wP])
    (fun s z hz h3 => by show wP _ s z ≤ wP _ s z; fin_cases z <;> simp_all [wP]) (fun s => by rw [e3, e3]; fin_cases s <;> norm_num)
    (fun i hi => by show ∑ s : Fin 3, (1 : ℝ) * _ ≤ (∑ s : Fin 3, (1 : ℝ)) * _; fin_cases hi <;> norm_num [Fin.sum_univ_three])).2
      (Or.inl ⟨(0 : Fin 5), by decide, by show ∑ s : Fin 3, (1 : ℝ) * _ < (∑ s : Fin 3, (1 : ℝ)) * _; norm_num [Fin.sum_univ_three]⟩)
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

end Lex.BareOwnChoice
