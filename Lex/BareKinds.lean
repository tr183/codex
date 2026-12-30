import Lex.BareRescue
import Lex.BareLifeFacts

namespace Lex.BareKinds

open Finset Filter BareAnyTwo BareLifeFacts BareLosses
open Contract hiding paid

variable {W : World} {C : Contract W}

section Main

variable {I : Type*} [DecidableEq I] {G : Finset W.Being} {u v g c : C.State → W.Being → ℝ} {P : C.State → W.Being → Prop}
  {kind : C.State → W.Being → I} {lo hi : I → ℝ}

structure KindFacts (C : Contract W) (G : Finset W.Being) (u v : C.State → W.Being → ℝ) (kind : C.State → W.Being → I) (lo hi : I → ℝ)
    (P : C.State → W.Being → Prop) (g c : C.State → W.Being → ℝ) : Prop where
  line : ∀ i, lo i < hi i
  amount : ∀ s b, P s b → 0 ≤ g s b
  spared : ∀ s b, P s b → v s b ≤ lo (kind s b) ∧ v s b + g s b ≤ u s b ∧ v s b + g s b ≤ hi (kind s b)
  pays : ∀ s b, u s b < v s b → b ∈ G ∧ lo (kind s b) ≤ u s b ∧ v s b ≤ u s b + c s b ∧ hi (kind s b) ≤ u s b + c s b
  total : ∀ i, paid C G u v (fun s b => if kind s b = i then c s b else 0) ≤
    sparedSum C G P (fun s b => if kind s b = i then g s b else 0)

theorem sum_kinds (G : Finset W.Being) (kind : C.State → W.Being → I) (f : C.State → W.Being → ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ G, f s b = ∑ i ∈ (C.states ×ˢ G).image (fun x => kind x.1 x.2),
      ∑ s ∈ C.states, ∑ b ∈ G, if kind s b = i then f s b else 0 := by
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun s hs => Finset.sum_comm.trans (Finset.sum_congr rfl fun b hb => ?_)))
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image.2 ⟨(s, b), Finset.mem_product.2 ⟨hs, hb⟩, rfl⟩)]

theorem KindFacts.prefers (F : KindFacts C G u v kind lo hi P g c) : PrefersP C u v := by
  classical
  have hv : PrefersP C (fun s b => if b ∈ G then v s b else u s b) v := by
    refine Eventually.of_forall fun T φ hφ => ?_
    unfold Contract.valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.weight_pos s b).le
    show v s b ≤ if b ∈ G then v s b else u s b
    split_ifs with hb
    · exact le_rfl
    · exact not_lt.1 fun hlt => hb (F.pays s b hlt).1
  have hu : PrefersP C u (fun s b => if b ∈ G then v s b else u s b) := by
    refine (prefersP_iff_caps (S := G) fun s b hb => by simp [hb]).2 fun k => ?_

    obtain ⟨r, hr⟩ : ∃ r : I → ℝ, ∀ i, r i = (min (hi i) k - min (lo i) k) / (hi i - lo i) := ⟨_, fun _ => rfl⟩
    have hr0 : ∀ i, 0 ≤ r i := fun i => by
      rw [hr]; exact div_nonneg (sub_nonneg.2 (min_le_min_right k (F.line i).le)) (sub_nonneg.2 (F.line i).le)
    have scale : ∀ i (x y : ℝ), (hi i - lo i) * x ≤ y * (min (hi i) k - min (lo i) k) → x ≤ y * r i := fun i x y hxy => by
      rw [hr, mul_div_assoc', le_div_iff₀ (sub_pos.2 (F.line i))]; linarith
    have one : ∀ s b, min (v s b) k - min (u s b) k ≤
        ((if u s b < v s b then c s b else 0) - if P s b then g s b else 0) * r (kind s b) := fun s b => by
      refine scale _ _ _ ?_
      by_cases hp : P s b
      · obtain ⟨h1, h2, h3⟩ := F.spared s b hp
        have hn : ¬ u s b < v s b := not_lt.2 (by linarith [F.amount s b hp])
        rw [ite_eq_right hn, ite_eq_left hp]
        have := band_gain (k := k) (F.line (kind s b)) (F.amount s b hp) h1 h2 h3
        nlinarith
      · rw [ite_eq_right hp]
        by_cases hl : u s b < v s b
        · obtain ⟨-, h1, h2, h3⟩ := F.pays s b hl
          rw [ite_eq_left hl, sub_zero]
          exact band_loss (F.line _) hl.le h1 h2 h3
        · rw [ite_eq_right hl, sub_zero, zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (F.line _).le) (by linarith [min_le_min_right k (not_lt.1 hl)])
    have neg : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b *
        (((if u s b < v s b then c s b else 0) - if P s b then g s b else 0) * r (kind s b)) ≤ 0 := by
      rw [sum_kinds G kind]
      refine Finset.sum_nonpos fun i _ => ?_
      have e : ∑ s ∈ C.states, ∑ b ∈ G, (if kind s b = i then C.prob s * C.chance b *
          (((if u s b < v s b then c s b else 0) - if P s b then g s b else 0) * r (kind s b)) else 0) =
          (paid C G u v (fun s b => if kind s b = i then c s b else 0) -
            sparedSum C G P (fun s b => if kind s b = i then g s b else 0)) * r i := by
        unfold paid sparedSum
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hk : kind s b = i
        · simp only [hk, ite_true]; ring
        · simp only [hk, ite_false, ite_self]; ring
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [F.total i]) (hr0 i)
    have all : ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (v s b) k -
        ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * min (u s b) k ≤ 0 := by
      refine le_trans ?_ neg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (one s b) (C.weight_pos s b).le
    rw [Finset.sum_product, Finset.sum_product]
    refine le_trans (le_of_eq ?_) (sub_nonpos.1 all)
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by simp only [ite_eq_left hb]
  exact (hu.and hv).mono fun T hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

theorem KindFacts.sums (F : KindFacts C G u v kind lo hi P g c)
    (less : ∃ i, paid C G u v (fun s b => if kind s b = i then c s b else 0) <
      sparedSum C G P (fun s b => if kind s b = i then g s b else 0)) : paid C G u v c < sparedSum C G P g := by
  classical
  have e1 : ∀ i, paid C G u v (fun s b => if kind s b = i then c s b else 0) = ∑ s ∈ C.states, ∑ b ∈ G,
      if kind s b = i then C.prob s * C.chance b * (if u s b < v s b then c s b else 0) else 0 := fun i => by
    unfold paid
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hk : kind s b = i <;> simp [hk]
  have e2 : ∀ i, sparedSum C G P (fun s b => if kind s b = i then g s b else 0) = ∑ s ∈ C.states, ∑ b ∈ G,
      if kind s b = i then C.prob s * C.chance b * (if P s b then g s b else 0) else 0 := fun i => by
    unfold sparedSum
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hk : kind s b = i <;> simp [hk]
  obtain ⟨i, h⟩ := less
  have hmem : i ∈ (C.states ×ˢ G).image (fun x => kind x.1 x.2) := by
    by_contra hn
    have none : ∀ s ∈ C.states, ∀ b ∈ G, kind s b ≠ i := fun s hs b hb hk =>
      hn (Finset.mem_image.2 ⟨(s, b), Finset.mem_product.2 ⟨hs, hb⟩, hk⟩)
    have z : ∀ f : C.State → W.Being → ℝ, ∑ s ∈ C.states, ∑ b ∈ G, (if kind s b = i then f s b else 0) = 0 := fun f =>
      Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun b hb => ite_eq_right (none s hs b hb)
    rw [e1, e2, z, z] at h
    exact lt_irrefl _ h
  have k1 : paid C G u v c = _ := sum_kinds G kind fun s b => C.prob s * C.chance b * (if u s b < v s b then c s b else 0)
  have k2 : sparedSum C G P g = _ := sum_kinds G kind fun s b => C.prob s * C.chance b * (if P s b then g s b else 0)
  rw [k1, k2]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, hmem, ?_⟩
  · have := F.total j; rwa [e1, e2] at this
  · rwa [e1, e2] at h

theorem KindFacts.superior (F : KindFacts C G u v kind lo hi P g c)
    (more : (∃ i, paid C G u v (fun s b => if kind s b = i then c s b else 0) <
        sparedSum C G P (fun s b => if kind s b = i then g s b else 0)) ∨
      ∃ s b, v s b < u s b ∧ (P s b → v s b + g s b < u s b)) : SuperiorP C u v := by
  classical
  rcases more with h | ⟨s₀, b₀, h1, h2⟩
  · refine ⟨F.prefers, id, chooser_id, ?_⟩
    refine (total_gain F.amount (fun s b h => (F.spared s b h).2.1)
      fun s b h => ⟨(F.pays s b h).1, (F.pays s b h).2.2.1⟩).mono fun T hT => ?_
    linarith [F.sums h]
  · refine ⟨F.prefers, id, chooser_id, ?_⟩

    obtain ⟨u', hu'⟩ : ∃ u' : C.State → W.Being → ℝ, ∀ s b, u' s b =
        if s = s₀ ∧ b = b₀ then v s b + (if P s b then g s b else 0) else u s b := ⟨_, fun _ _ => rfl⟩
    have at0 : u' s₀ b₀ = v s₀ b₀ + if P s₀ b₀ then g s₀ b₀ else 0 := by rw [hu']; simp
    have off : ∀ s b, ¬ (s = s₀ ∧ b = b₀) → u' s b = u s b := fun s b h => by rw [hu', ite_eq_right h]
    have same : ∀ s b, u' s b < v s b ↔ u s b < v s b := fun s b => by
      by_cases h : s = s₀ ∧ b = b₀
      · obtain ⟨rfl, rfl⟩ := h
        rw [at0]
        refine iff_of_false (not_lt.2 ?_) (not_lt.2 h1.le)
        by_cases hp : P s b
        · rw [ite_eq_left hp]; linarith [F.amount s b hp]
        · rw [ite_eq_right hp, add_zero]
      · rw [off s b h]
    have F' : KindFacts C G u' v kind lo hi P g c := by
      refine ⟨F.line, F.amount, fun s b hp => ?_, fun s b hl => ?_, fun i => ?_⟩
      · obtain ⟨a1, a2, a3⟩ := F.spared s b hp
        refine ⟨a1, ?_, a3⟩
        by_cases h : s = s₀ ∧ b = b₀
        · obtain ⟨rfl, rfl⟩ := h; rw [at0, ite_eq_left hp]
        · rw [off s b h]; exact a2
      · have hl' := (same s b).1 hl
        have hne : ¬ (s = s₀ ∧ b = b₀) := by rintro ⟨rfl, rfl⟩; exact absurd h1 (not_lt.2 hl'.le)
        rw [off s b hne]; exact F.pays s b hl'
      · have e : paid C G u' v (fun s b => if kind s b = i then c s b else 0) =
            paid C G u v (fun s b => if kind s b = i then c s b else 0) := by
          unfold paid
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by simp only [same]
        rw [e]; exact F.total i
    filter_upwards [F'.prefers, eventually_ge_atTop (W.gen b₀)] with T hT hg
    refine (hT id chooser_id).trans_lt ?_
    have le : ∀ s b, u' s b ≤ u s b := fun s b => by
      by_cases h : s = s₀ ∧ b = b₀
      · obtain ⟨rfl, rfl⟩ := h
        rw [at0]
        by_cases hp : P s b
        · rw [ite_eq_left hp]; exact (h2 hp).le
        · rw [ite_eq_right hp, add_zero]; exact h1.le
      · rw [off s b h]
    have lt : u' s₀ b₀ < u s₀ b₀ := by
      rw [at0]
      by_cases hp : P s₀ b₀
      · rw [ite_eq_left hp]; exact h2 hp
      · rw [ite_eq_right hp, add_zero]; exact h1
    unfold Contract.valueP
    exact Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le s b) (C.weight_pos s b).le)
      ⟨s₀, C.mem_states s₀, Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (le s₀ b) (C.weight_pos s₀ b).le)
        ⟨b₀, W.mem_upto.2 hg, mul_lt_mul_of_pos_left lt (C.weight_pos s₀ b₀)⟩⟩

theorem kinds_laws {lB lP : C.Law} (F : KindFacts C G (C.welfare lB) (C.welfare lP) kind lo hi P g c)
    (more : (∃ i, paid C G (C.welfare lB) (C.welfare lP) (fun s b => if kind s b = i then c s b else 0) <
        sparedSum C G P (fun s b => if kind s b = i then g s b else 0)) ∨
      ∃ s b, C.welfare lP s b < C.welfare lB s b ∧ (P s b → C.welfare lP s b + g s b < C.welfare lB s b)) :
    C.Superior lB lP ∧ (lB ∈ C.feasible → ¬ C.Justified lP) :=
  have h : C.Superior lB lP := F.superior more
  ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem kinds_averaged {cap : W.Being → Prop} {lB lP : C.Law}
    (F : KindFacts C G (C.apgProfile cap (C.welfare lB)) (C.apgProfile cap (C.welfare lP)) kind lo hi P g c)
    (more : (∃ i, paid C G (C.apgProfile cap (C.welfare lB)) (C.apgProfile cap (C.welfare lP)) (fun s b => if kind s b = i then c s b else 0) <
        sparedSum C G P (fun s b => if kind s b = i then g s b else 0)) ∨
      ∃ s b, C.apgProfile cap (C.welfare lP) s b < C.apgProfile cap (C.welfare lB) s b ∧
        (P s b → C.apgProfile cap (C.welfare lP) s b + g s b < C.apgProfile cap (C.welfare lB) s b)) :
    C.SuperiorAPG cap lB lP ∧ (lB ∈ C.feasible → ¬ C.JustifiedAPG cap lP) :=
  have h : C.SuperiorAPG cap lB lP := F.superior more
  ⟨h, fun hf hj => hj.2 lB hf h⟩

end Main

theorem pair_state {lB lP : C.Law} {s : C.State} {p q : W.Being} (hne : p ≠ q) {G : Finset W.Being} (hp : p ∈ G) (hq : q ∈ G)
    (others : ∀ b, b ≠ p → b ≠ q → C.welfare lP s b ≤ C.welfare lB s b)
    (h : (C.welfare lP s p ≤ C.welfare lB s p ∧ C.welfare lP s q ≤ C.welfare lB s q) ∨ Pays C lB lP s p q) :
    ∃ (lo hi : ℝ) (P : W.Being → Prop) (g c : W.Being → ℝ), lo < hi ∧ (∀ b, P b → 0 ≤ g b) ∧
      (∀ b, P b → C.welfare lP s b ≤ lo ∧ C.welfare lP s b + g b ≤ C.welfare lB s b ∧ C.welfare lP s b + g b ≤ hi) ∧
      (∀ b, C.welfare lB s b < C.welfare lP s b → b ∈ G ∧ lo ≤ C.welfare lB s b ∧
        C.welfare lP s b ≤ C.welfare lB s b + c b ∧ hi ≤ C.welfare lB s b + c b) ∧
      (∀ (_ : ∀ b, Decidable (C.welfare lB s b < C.welfare lP s b)) (_ : ∀ b, Decidable (P b)),
        ∑ b ∈ G, C.chance b * (if C.welfare lB s b < C.welfare lP s b then c b else 0) ≤
          ∑ b ∈ G, C.chance b * (if P b then g b else 0)) ∧
      (0 < C.chance p * (C.welfare lB s p - C.welfare lP s p) + C.chance q * (C.welfare lB s q - C.welfare lP s q) ∨
          (∃ b, b ≠ p ∧ b ≠ q ∧ C.welfare lP s b < C.welfare lB s b) →
        (∀ (_ : ∀ b, Decidable (C.welfare lB s b < C.welfare lP s b)) (_ : ∀ b, Decidable (P b)),
          ∑ b ∈ G, C.chance b * (if C.welfare lB s b < C.welfare lP s b then c b else 0) <
            ∑ b ∈ G, C.chance b * (if P b then g b else 0)) ∨
        ∃ b, C.welfare lP s b < C.welfare lB s b ∧ (P b → C.welfare lP s b + g b < C.welfare lB s b)) := by
  by_cases hl : C.welfare lP s p ≤ C.welfare lB s p
  ·
    have hq' : C.welfare lP s q ≤ C.welfare lB s q := h.elim (fun h => h.2) fun h => h.2.1
    have no : ∀ b, ¬ C.welfare lB s b < C.welfare lP s b := fun b => not_lt.2 (by
      by_cases h1 : b = p
      · rw [h1]; exact hl
      · by_cases h2 : b = q
        · rw [h2]; exact hq'
        · exact others b h1 h2)
    refine ⟨0, 1, fun _ => False, fun _ => 0, fun _ => 0, one_pos, fun _ h => h.elim, fun _ h => h.elim, fun b hb => absurd hb (no b),
      fun _ _ => le_of_eq (Finset.sum_congr rfl fun b _ => by rw [ite_eq_right (no b)]; simp), fun hg => Or.inr ?_⟩
    rcases hg with h1 | ⟨b, -, -, hb⟩
    · rcases hl.lt_or_eq with h2 | h2
      · exact ⟨p, h2, fun h => h.elim⟩
      · refine ⟨q, ?_, fun h => h.elim⟩
        rw [h2, sub_self, mul_zero, zero_add] at h1
        exact sub_pos.1 ((mul_pos_iff_of_pos_left (C.chance_pos q)).1 h1)
    · exact ⟨b, hb, fun h => h.elim⟩
  · have hl := not_le.1 hl
    obtain ⟨h1, h2, h3⟩ : Pays C lB lP s p q := h.resolve_left fun h => absurd h.1 (not_le.2 hl)
    have only : ∀ b, C.welfare lB s b < C.welfare lP s b → b = p := fun b hb => by
      by_contra hbp
      by_cases hbq : b = q
      · rw [hbq] at hb; exact absurd hb (not_lt.2 h2)
      · exact absurd hb (not_lt.2 (others b hbp hbq))
    refine ⟨C.welfare lP s q, C.welfare lP s p, fun b => b = q, fun _ => min (C.welfare lB s q) (C.welfare lP s p) - C.welfare lP s q,
      fun _ => C.welfare lP s p - C.welfare lB s p, h1.trans_lt hl, fun _ _ => sub_nonneg.2 (le_min h2 (h1.trans hl.le)), ?_, ?_, ?_, ?_⟩
    · rintro b rfl
      exact ⟨le_rfl, by linarith [min_le_left (C.welfare lB s b) (C.welfare lP s p)], by linarith [min_le_right (C.welfare lB s b) (C.welfare lP s p)]⟩
    · intro b hb
      obtain rfl := only b hb
      exact ⟨hp, h1, by linarith, by linarith⟩
    · intro _ _
      rw [Finset.sum_eq_single p (fun b _ hb => by rw [ite_eq_right fun hlt => hb (only b hlt), mul_zero]) fun hn => absurd hp hn,
        Finset.sum_eq_single q (fun b _ hb => by rw [ite_eq_right hb, mul_zero]) fun hn => absurd hq hn, ite_eq_left hl, ite_eq_left rfl]
      exact h3
    · rintro (h4 | ⟨b, -, h5, h6⟩)
      · rcases le_or_gt (C.welfare lB s q) (C.welfare lP s p) with h7 | h7
        · refine Or.inl fun _ _ => ?_
          rw [Finset.sum_eq_single p (fun b _ hb => by rw [ite_eq_right fun hlt => hb (only b hlt), mul_zero]) fun hn => absurd hp hn,
            Finset.sum_eq_single q (fun b _ hb => by rw [ite_eq_right hb, mul_zero]) fun hn => absurd hq hn, ite_eq_left hl,
            ite_eq_left rfl, min_eq_left h7]
          linarith
        · refine Or.inr ⟨q, by linarith, fun _ => ?_⟩
          rw [min_eq_right h7.le]; linarith
      · exact Or.inr ⟨b, h6, fun h => absurd h h5⟩

def More (C : Contract W) {I : Type*} [DecidableEq I] (G : Finset W.Being) (u v : C.State → W.Being → ℝ) (kind : C.State → W.Being → I)
    (P : C.State → W.Being → Prop) (g c : C.State → W.Being → ℝ) : Prop :=
  (∃ i, paid C G u v (fun s b => if kind s b = i then c s b else 0) < sparedSum C G P (fun s b => if kind s b = i then g s b else 0)) ∨
    ∃ s b, v s b < u s b ∧ (P s b → v s b + g s b < u s b)

theorem pair_gives {lB lP : C.Law} {x y : C.State → W.Being} (hne : ∀ s, x s ≠ y s)
    (others : ∀ s b, b ≠ x s → b ≠ y s → C.welfare lP s b ≤ C.welfare lB s b)
    (each : ∀ s, (C.welfare lP s (x s) ≤ C.welfare lB s (x s) ∧ C.welfare lP s (y s) ≤ C.welfare lB s (y s)) ∨
      Pays C lB lP s (x s) (y s) ∨ Pays C lB lP s (y s) (x s))
    (gain : ∃ s, 0 < C.chance (x s) * (C.welfare lB s (x s) - C.welfare lP s (x s)) +
        C.chance (y s) * (C.welfare lB s (y s) - C.welfare lP s (y s)) ∨
      ∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare lP s b < C.welfare lB s b) :
    ∃ (_ : DecidableEq C.State) (G : Finset W.Being) (lo hi : C.State → ℝ) (P : C.State → W.Being → Prop) (g c : C.State → W.Being → ℝ),
      KindFacts C G (C.welfare lB) (C.welfare lP) (fun s _ => s) lo hi P g c ∧
        More C G (C.welfare lB) (C.welfare lP) (fun s _ => s) P g c := by
  classical
  have hx : ∀ s, x s ∈ C.states.image x ∪ C.states.image y := fun s =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem x (C.mem_states s))
  have hy : ∀ s, y s ∈ C.states.image x ∪ C.states.image y := fun s =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem y (C.mem_states s))
  have key : ∀ s, ∃ (lo hi : ℝ) (P : W.Being → Prop) (g c : W.Being → ℝ), lo < hi ∧ (∀ b, P b → 0 ≤ g b) ∧
      (∀ b, P b → C.welfare lP s b ≤ lo ∧ C.welfare lP s b + g b ≤ C.welfare lB s b ∧ C.welfare lP s b + g b ≤ hi) ∧
      (∀ b, C.welfare lB s b < C.welfare lP s b → b ∈ C.states.image x ∪ C.states.image y ∧ lo ≤ C.welfare lB s b ∧
        C.welfare lP s b ≤ C.welfare lB s b + c b ∧ hi ≤ C.welfare lB s b + c b) ∧
      (∀ (_ : ∀ b, Decidable (C.welfare lB s b < C.welfare lP s b)) (_ : ∀ b, Decidable (P b)),
        ∑ b ∈ C.states.image x ∪ C.states.image y, C.chance b * (if C.welfare lB s b < C.welfare lP s b then c b else 0) ≤
          ∑ b ∈ C.states.image x ∪ C.states.image y, C.chance b * (if P b then g b else 0)) ∧
      (0 < C.chance (x s) * (C.welfare lB s (x s) - C.welfare lP s (x s)) + C.chance (y s) * (C.welfare lB s (y s) - C.welfare lP s (y s)) ∨
          (∃ b, b ≠ x s ∧ b ≠ y s ∧ C.welfare lP s b < C.welfare lB s b) →
        (∀ (_ : ∀ b, Decidable (C.welfare lB s b < C.welfare lP s b)) (_ : ∀ b, Decidable (P b)),
          ∑ b ∈ C.states.image x ∪ C.states.image y, C.chance b * (if C.welfare lB s b < C.welfare lP s b then c b else 0) <
            ∑ b ∈ C.states.image x ∪ C.states.image y, C.chance b * (if P b then g b else 0)) ∨
        ∃ b, C.welfare lP s b < C.welfare lB s b ∧ (P b → C.welfare lP s b + g b < C.welfare lB s b)) := fun s => by
    rcases each s with h | h | h
    · exact pair_state (hne s) (hx s) (hy s) (others s) (Or.inl h)
    · exact pair_state (hne s) (hx s) (hy s) (others s) (Or.inr h)
    · obtain ⟨lo, hi, P, g, c, h1, h2, h3, h4, h5, h6⟩ :=
        pair_state (hne s).symm (hy s) (hx s) (fun b h1 h2 => others s b h2 h1) (Or.inr h)
      refine ⟨lo, hi, P, g, c, h1, h2, h3, h4, h5, fun hg => h6 ?_⟩
      rcases hg with hg | ⟨b, h7, h8, h9⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨b, h8, h7, h9⟩
  choose lo hi P g c h1 h2 h3 h4 h5 h6 using key
  have at1 : ∀ i, paid C (C.states.image x ∪ C.states.image y) (C.welfare lB) (C.welfare lP) (fun s b => if s = i then c s b else 0) =
      C.prob i * ∑ b ∈ C.states.image x ∪ C.states.image y, C.chance b * (if C.welfare lB i b < C.welfare lP i b then c i b else 0) := fun i => by
    unfold paid
    rw [Finset.sum_eq_single i (fun s _ hs => Finset.sum_eq_zero fun b _ => by simp [hs]) fun hn => absurd (C.mem_states i) hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [ite_true, mul_assoc]
  have at2 : ∀ i, sparedSum C (C.states.image x ∪ C.states.image y) P (fun s b => if s = i then g s b else 0) =
      C.prob i * ∑ b ∈ C.states.image x ∪ C.states.image y, C.chance b * (if P i b then g i b else 0) := fun i => by
    unfold sparedSum
    rw [Finset.sum_eq_single i (fun s _ hs => Finset.sum_eq_zero fun b _ => by simp [hs]) fun hn => absurd (C.mem_states i) hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [ite_true, mul_assoc]
  refine ⟨inferInstance, _, lo, hi, P, g, c, ⟨h1, h2, h3, h4, fun i => ?_⟩, ?_⟩
  · rw [at1, at2]; exact mul_le_mul_of_nonneg_left (h5 i _ _) (C.prob_pos i).le
  · obtain ⟨s, hs⟩ := gain
    rcases h6 s hs with h | ⟨b, hb⟩
    · refine Or.inl ⟨s, ?_⟩
      rw [at1, at2]; exact mul_lt_mul_of_pos_left (h _ _) (C.prob_pos s)
    · exact Or.inr ⟨s, b, hb⟩

theorem pairShift_gives {l l' : C.Law} {x y : C.State → W.Being} (h : PairShift C l l' x y) :
    ∃ (_ : DecidableEq C.State) (G : Finset W.Being) (lo hi : C.State → ℝ) (P : C.State → W.Being → Prop) (g c : C.State → W.Being → ℝ),
      KindFacts C G (C.welfare l') (C.welfare l) (fun s _ => s) lo hi P g c ∧ More C G (C.welfare l') (C.welfare l) (fun s _ => s) P g c := by
  refine pair_gives h.ne h.others (pairShift_pays h) ?_
  obtain ⟨s, hs⟩ := h.gain
  refine ⟨s, hs.imp_left fun h1 => ?_⟩
  rw [h.alike s, ← mul_add]
  exact mul_pos (C.chance_pos _) (by linarith)

theorem easyRescue_gives {lN lD : C.Law} {x y : W.Being} (h : CriminalGeneral.EasyRescue C lN lD x y) :
    ∃ (_ : DecidableEq C.State) (G : Finset W.Being) (lo hi : C.State → ℝ) (P : C.State → W.Being → Prop) (g c : C.State → W.Being → ℝ),
      KindFacts C G (C.welfare lD) (C.welfare lN) (fun s _ => s) lo hi P g c ∧ More C G (C.welfare lD) (C.welfare lN) (fun s _ => s) P g c := by
  refine pair_gives (x := fun _ => x) (y := fun _ => y) (fun _ => h.ne) h.others (BareRescue.easyRescue_pays h) ?_
  obtain ⟨s, hs⟩ := h.gain
  refine ⟨s, Or.inl ?_⟩
  rw [h.chance_eq, ← mul_add]
  exact mul_pos (C.chance_pos _) (by linarith)

theorem lastResort_gives {lN lR : C.Law} {captured : C.State → Prop} {a b : C.State → W.Being} (h : Defence.LastResort C lN lR captured a b) :
    ∃ (_ : DecidableEq C.State) (G : Finset W.Being) (lo hi : C.State → ℝ) (P : C.State → W.Being → Prop) (g c : C.State → W.Being → ℝ),
      KindFacts C G (C.welfare lR) (C.welfare lN) (fun s _ => s) lo hi P g c ∧ More C G (C.welfare lR) (C.welfare lN) (fun s _ => s) P g c :=
  pairShift_gives h.toPairShift

section Numbers

open SmallTable

def help (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 2 then (if b = 0 then (if l then 28 else 30) else if b = 3 then (if l then 26 else 20) else 9)
  else if b = 1 ∨ b = 2 then (if l then 8 else 9)
  else if b = 4 then (if s = 0 ∧ l then 6 else 0) else 9

theorem paid_eq {w : Bool → Fin 3 → Fin 5 → ℝ} (L : Fin 3 → Fin 5 → Prop) [∀ s b, Decidable (L s b)]
    (hL : ∀ s b, w true s b < w false s b ↔ L s b) (c : Fin 3 → Fin 5 → ℝ) :
    paid (mk w) Finset.univ ((mk w).welfare true) ((mk w).welfare false) c = ∑ s : Fin 3, ∑ b : Fin 5, if L s b then c s b else 0 := by
  unfold paid
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  show (1 : ℝ) * 1 * _ = _
  rw [one_mul, one_mul]
  by_cases h : L s b
  · rw [ite_eq_left h, ite_eq_left ((hL s b).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hL s b).1 h')]

theorem spared_eq {w : Bool → Fin 3 → Fin 5 → ℝ} (P : Fin 3 → Fin 5 → Prop) [∀ s b, Decidable (P s b)] (g : Fin 3 → Fin 5 → ℝ) :
    sparedSum (mk w) Finset.univ P g = ∑ s : Fin 3, ∑ b : Fin 5, if P s b then g s b else 0 := by
  unfold sparedSum
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  show (1 : ℝ) * 1 * _ = _
  rw [one_mul, one_mul]
  by_cases h : P s b
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

def Payer (s : Fin 3) (b : Fin 5) : Prop := (s ≠ 2 ∧ (b = 1 ∨ b = 2)) ∨ (s = 2 ∧ b = 0)

instance (s : Fin 3) (b : Fin 5) : Decidable (Payer s b) := by unfold Payer; infer_instance

theorem help_payer (s : Fin 3) (b : Fin 5) : help true s b < help false s b ↔ Payer s b := by
  unfold Payer
  fin_cases s <;> fin_cases b <;> norm_num [help]

def two (s : Fin 3) (_ : Fin 5) : Bool := decide (s = 2)

def cost (s : Fin 3) (_ : Fin 5) : ℝ := if s = 2 then 2 else 1

theorem help_facts : KindFacts (mk help) Finset.univ ((mk help).welfare true) ((mk help).welfare false) two
    (fun i => if i then 20 else 0) (fun i => if i then 26 else 6) (fun s b => (s = (0 : Fin 3) ∧ b = (4 : Fin 5)) ∨ (s = (2 : Fin 3) ∧ b = (3 : Fin 5)))
    (fun _ _ => 6) cost := by
  refine ⟨fun i => by cases i <;> norm_num, fun _ _ _ => by norm_num, ?_, fun s b h => ?_, fun i => ?_⟩
  · rintro s b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · show help false 0 4 ≤ _ ∧ help false 0 4 + 6 ≤ help true 0 4 ∧ help false 0 4 + 6 ≤ _
      norm_num [help, two]
    · show help false 2 3 ≤ _ ∧ help false 2 3 + 6 ≤ help true 2 3 ∧ help false 2 3 + 6 ≤ _
      norm_num [help, two]
  · have h' : Payer s b := (help_payer s b).1 h
    refine ⟨Finset.mem_univ _, ?_⟩
    show _ ≤ help true s b ∧ help false s b ≤ help true s b + cost s b ∧ _ ≤ help true s b + cost s b
    revert h'
    unfold Payer
    fin_cases s <;> fin_cases b <;> norm_num [help, two, cost]
  · rw [paid_eq Payer help_payer, spared_eq]
    cases i <;> simp only [Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num [Payer, two, cost]

theorem help_superior : (mk help).Superior true false := by
  refine (kinds_laws help_facts (Or.inl ⟨false, ?_⟩)).1
  rw [paid_eq Payer help_payer, spared_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]
  norm_num [Payer, two, cost]

theorem duty_not_pair : ¬ ∃ x y : (mk help).State → Fin 5, PairShift (mk help) false true x y := by
  rintro ⟨x, y, h⟩
  have h1 : (1 : Fin 5) = x (1 : Fin 3) ∨ (1 : Fin 5) = y (1 : Fin 3) := by
    by_contra hn
    rw [not_or] at hn
    have := h.others (1 : Fin 3) (1 : Fin 5) hn.1 hn.2
    have : help false 1 1 ≤ help true 1 1 := this
    norm_num [help] at this
  have h2 : (2 : Fin 5) = x (1 : Fin 3) ∨ (2 : Fin 5) = y (1 : Fin 3) := by
    by_contra hn
    rw [not_or] at hn
    have := h.others (1 : Fin 3) (2 : Fin 5) hn.1 hn.2
    have : help false 1 2 ≤ help true 1 2 := this
    norm_num [help] at this
  have e := h.each (1 : Fin 3)
  have lose : ∀ b : Fin 5, b = 1 ∨ b = 2 → (mk help).welfare false (1 : Fin 3) b = 9 ∧ (mk help).welfare true (1 : Fin 3) b = 8 := by
    rintro b (rfl | rfl)
    · exact ⟨show help false 1 1 = 9 by norm_num [help], show help true 1 1 = 8 by norm_num [help]⟩
    · exact ⟨show help false 1 2 = 9 by norm_num [help], show help true 1 2 = 8 by norm_num [help]⟩
  have hx : x (1 : Fin 3) = 1 ∨ x (1 : Fin 3) = 2 := by
    rcases h1 with a | a
    · exact Or.inl a.symm
    · rcases h2 with b | b
      · exact Or.inr b.symm
      · exact absurd (a.trans b.symm) (by decide)
  have hy : y (1 : Fin 3) = 1 ∨ y (1 : Fin 3) = 2 := by
    rcases h1 with a | a
    · rcases h2 with b | b
      · exact absurd (a.trans b.symm) (by decide)
      · exact Or.inr b.symm
    · exact Or.inl a.symm
  obtain ⟨x1, x2⟩ := lose _ hx
  obtain ⟨y1, y2⟩ := lose _ hy
  rw [x1, x2, y1, y2] at e
  norm_num at e

theorem one_level_fails {lo hi : Unit → ℝ} {P : Fin 3 → Fin 5 → Prop} {g c : Fin 3 → Fin 5 → ℝ} (hP : P 2 3) :
    ¬ KindFacts (mk help) Finset.univ ((mk help).welfare true) ((mk help).welfare false) (fun _ _ => ()) lo hi P g c := fun F => by
  have h1 : help false 2 3 ≤ lo () := (F.spared (2 : Fin 3) (3 : Fin 5) hP).1
  have h2 : lo () ≤ help true 1 1 := (F.pays (1 : Fin 3) (1 : Fin 5) ((help_payer 1 1).2 (by decide))).2.1
  have := h1.trans h2
  norm_num [help] at this

end Numbers

end Lex.BareKinds

#print axioms Lex.BareKinds.KindFacts.prefers
#print axioms Lex.BareKinds.KindFacts.superior
#print axioms Lex.BareKinds.kinds_laws
#print axioms Lex.BareKinds.kinds_averaged
#print axioms Lex.BareKinds.pair_gives
#print axioms Lex.BareKinds.pairShift_gives
#print axioms Lex.BareKinds.easyRescue_gives
#print axioms Lex.BareKinds.lastResort_gives
#print axioms Lex.BareKinds.help_superior
#print axioms Lex.BareKinds.duty_not_pair
#print axioms Lex.BareKinds.one_level_fails
