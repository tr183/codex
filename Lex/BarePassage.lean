import Lex.BareLastDay

namespace Lex.BarePassage

open Finset Filter FiniteLots BareDoubt

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {keep move : C.Law} {D : ℕ}
  {Q : Finset W.Being} {ι : Type*} [Fintype ι] {e : ℕ → ι → W.Being} {w : ι → ℝ} {x y : C.State → ι → ℝ}

noncomputable abbrev brings (C : Contract W) (q : C.State → ℝ) (w : ι → ℝ) (x y : C.State → ι → ℝ) (t : ℝ) : ℝ :=
  each C q w x y (fun z => min z t)

noncomputable abbrev costs (C : Contract W) (keep move : C.Law) (Q : Finset W.Being) (q : C.State → ℝ) (t : ℝ) : ℝ :=
  -once C move keep Q q (fun z => min z t)

omit [Fintype ι] in
theorem back (h : Repeats C move keep D Q e w x y) : Repeats C keep move D Q e w y x :=
  ⟨h.inj, h.gen, h.chance, h.old, h.new, h.apart, fun s b h1 h2 => (h.same s b h1 h2).symm⟩

theorem each_back (q : C.State → ℝ) (φ : ℝ → ℝ) : each C q w y x φ = -each C q w x y φ := gain_swap φ

theorem once_back (q : C.State → ℝ) (φ : ℝ → ℝ) : once C keep move Q q φ = -once C move keep Q q φ := gain_swap φ

theorem keep_beats_iff (h : Repeats C move keep D Q e w x y) : AdmittedPriors.Beats C A p keep move ↔
    (∀ θ ∈ A, ∀ t, brings C (p θ) w x y t < 0 ∨ brings C (p θ) w x y t = 0 ∧ 0 ≤ costs C keep move Q (p θ) t) ∧
    ∃ θ ∈ A, ∃ t, brings C (p θ) w x y t < 0 ∨ brings C (p θ) w x y t = 0 ∧ 0 < costs C keep move Q (p θ) t := by
  rw [beats_repeats_iff (back h)]
  have e1 : ∀ θ t, each C (p θ) w y x (fun z => min z t) = -brings C (p θ) w x y t := fun θ t => each_back _ _
  have e2 : ∀ θ t, once C keep move Q (p θ) (fun z => min z t) = costs C keep move Q (p θ) t := fun θ t => once_back _ _
  simp only [e1, e2, neg_pos, neg_eq_zero]

theorem move_beats_iff (h : Repeats C move keep D Q e w x y) : AdmittedPriors.Beats C A p move keep ↔
    (∀ θ ∈ A, ∀ t, 0 < brings C (p θ) w x y t ∨ brings C (p θ) w x y t = 0 ∧ costs C keep move Q (p θ) t ≤ 0) ∧
    ∃ θ ∈ A, ∃ t, 0 < brings C (p θ) w x y t ∨ brings C (p θ) w x y t = 0 ∧ costs C keep move Q (p θ) t < 0 := by
  rw [beats_repeats_iff h]
  simp only [brings, costs, neg_nonpos, neg_lt_zero]

theorem costs_nonneg {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) (hpay : ∀ s, ∀ b ∈ Q, C.welfare move s b ≤ C.welfare keep s b)
    (t : ℝ) : 0 ≤ costs C keep move Q q t :=
  neg_nonneg.2 (sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq _) (C.chance_pos _).le)
    (sub_nonpos.2 (min_le_min_right t (hpay k.1 k.2 (mem_product.1 hk).2))))

theorem costs_pos {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) (hpay : ∀ s, ∀ b ∈ Q, C.welfare move s b ≤ C.welfare keep s b)
    {s : C.State} (hs : 0 < q s) {b : W.Being} (hb : b ∈ Q) (hlt : C.welfare move s b < C.welfare keep s b) {t : ℝ}
    (ht : C.welfare move s b < t) : 0 < costs C keep move Q q t := by
  refine neg_pos.2 (sum_neg' (fun k hk => ?_) ⟨(s, b), mem_product.2 ⟨C.mem_states s, hb⟩, ?_⟩)
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq _) (C.chance_pos _).le)
      (sub_nonpos.2 (min_le_min_right t (hpay k.1 k.2 (mem_product.1 hk).2)))
  · refine mul_neg_of_pos_of_neg (mul_pos hs (C.chance_pos b)) (sub_neg.2 ?_)
    show min (C.welfare move s b) t < min (C.welfare keep s b) t
    rw [min_eq_left ht.le]
    exact lt_min hlt ht

section Main

variable (h : Repeats C move keep D Q e w x y) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
  (hpay : ∀ s, ∀ b ∈ Q, C.welfare move s b ≤ C.welfare keep s b)
include h hp hpay

theorem tie_keeps (htie : ∀ θ ∈ A, ∀ t, brings C (p θ) w x y t = 0)
    (hcost : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b ∈ Q, C.welfare move s b < C.welfare keep s b) :
    AdmittedPriors.Beats C A p keep move := by
  refine (keep_beats_iff h).2 ⟨fun θ hθ t => Or.inr ⟨htie θ hθ t, costs_nonneg (hp θ hθ) hpay t⟩, ?_⟩
  obtain ⟨θ, hθ, s, hs, b, hb, hlt⟩ := hcost
  exact ⟨θ, hθ, C.welfare move s b + 1, Or.inr ⟨htie θ hθ _, costs_pos (hp θ hθ) hpay hs hb hlt (by linarith)⟩⟩

theorem no_gain_keeps (hno : ∀ θ ∈ A, ∀ t, brings C (p θ) w x y t ≤ 0)
    (hcost : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ b ∈ Q, C.welfare move s b < C.welfare keep s b) :
    AdmittedPriors.Beats C A p keep move := by
  refine (keep_beats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
  · exact (hno θ hθ t).lt_or_eq.imp_right fun h0 => ⟨h0, costs_nonneg (hp θ hθ) hpay t⟩
  · obtain ⟨θ, hθ, s, hs, b, hb, hlt⟩ := hcost
    exact ⟨θ, hθ, C.welfare move s b + 1, (hno θ hθ _).lt_or_eq.imp_right fun h0 =>
      ⟨h0, costs_pos (hp θ hθ) hpay hs hb hlt (by linarith)⟩⟩

omit hp in

theorem better_law_replaces (hA : A.Nonempty) {z : ℝ} (hz : ∀ s, ∀ b ∈ Q, z ≤ C.welfare move s b)
    (hge : ∀ θ ∈ A, ∀ t, 0 ≤ brings C (p θ) w x y t) (hgt : ∀ θ ∈ A, ∀ t, z < t → 0 < brings C (p θ) w x y t) :
    AdmittedPriors.Beats C A p move keep := by
  refine (move_beats_iff h).2 ⟨fun θ hθ t => ?_, ?_⟩
  · rcases le_or_gt t z with ht | ht
    · refine (hge θ hθ t).lt_or_eq.imp_right fun h0 => ⟨h0.symm, ?_⟩
      refine neg_nonpos.2 (sum_nonneg fun k hk => ?_)
      have h1 := hz k.1 k.2 (mem_product.1 hk).2
      have h2 := hpay k.1 k.2 (mem_product.1 hk).2
      dsimp only
      rw [min_eq_right (ht.trans h1), min_eq_right (ht.trans (h1.trans h2)), sub_self, mul_zero]
    · exact Or.inl (hgt θ hθ t ht)
  · obtain ⟨θ, hθ⟩ := hA
    exact ⟨θ, hθ, z + 1, Or.inl (hgt θ hθ _ (by linarith))⟩

end Main

theorem free_tie_open (h : Repeats C move keep D Q e w x y) (htie : ∀ θ ∈ A, ∀ t, brings C (p θ) w x y t = 0)
    (hfree : ∀ s, ∀ b ∈ Q, C.welfare move s b = C.welfare keep s b) : AdmittedPriors.Split C A p move keep := by
  have h0 : ∀ q t, costs C keep move Q q t = 0 := fun q t => neg_eq_zero.2 (sum_eq_zero fun k hk => by
    dsimp only
    rw [hfree k.1 k.2 (mem_product.1 hk).2, sub_self, mul_zero])
  constructor
  · intro hB
    obtain ⟨-, θ, hθ, t, h1⟩ := (move_beats_iff h).1 hB
    rw [htie θ hθ t, h0] at h1
    simp at h1
  · intro hB
    obtain ⟨-, θ, hθ, t, h1⟩ := (keep_beats_iff h).1 hB
    rw [htie θ hθ t, h0] at h1
    simp at h1

theorem cost_never_decides (h : Repeats C move keep D Q e w x y) {θ₁ θ₂ : Θ} (h1 : θ₁ ∈ A) (h2 : θ₂ ∈ A) {t₁ t₂ : ℝ}
    (hg : 0 < brings C (p θ₁) w x y t₁) (hl : brings C (p θ₂) w x y t₂ < 0) : AdmittedPriors.Split C A p move keep := by
  constructor
  · intro hB
    rcases ((move_beats_iff h).1 hB).1 θ₂ h2 t₂ with h3 | h3
    · linarith
    · exact hl.ne h3.1
  · intro hB
    rcases ((keep_beats_iff h).1 hB).1 θ₁ h1 t₁ with h3 | h3
    · linarith
    · exact hg.ne' h3.1

theorem move_needs_gain (h : Repeats C move keep D Q e w x y) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hpay : ∀ s, ∀ b ∈ Q, C.welfare move s b ≤ C.welfare keep s b) (hB : AdmittedPriors.Beats C A p move keep) :
    ∃ θ ∈ A, ∃ t, 0 < brings C (p θ) w x y t := by
  obtain ⟨-, θ, hθ, t, h1 | ⟨-, h1⟩⟩ := (move_beats_iff h).1 hB
  · exact ⟨θ, hθ, t, h1⟩
  · exact absurd (costs_nonneg (hp θ hθ) hpay t) (not_le.2 h1)

section Until

variable {wait now : C.Law} {B : Finset W.Being}

theorem until_day_keeps_iff (h : ∀ s b, b ∉ B → C.welfare wait s b = C.welfare now s b) :
    AdmittedPriors.Beats C A p wait now ↔ (∀ θ ∈ A, ∀ t, once C now wait B (p θ) (fun z => min z t) ≤ 0) ∧
      ∃ θ ∈ A, ∃ t, once C now wait B (p θ) (fun z => min z t) < 0 := by
  have e : ∀ θ t, once C wait now B (p θ) (fun z => min z t) = -once C now wait B (p θ) (fun z => min z t) := fun θ t =>
    gain_swap _
  rw [beats_finite_iff h]
  simp only [e, neg_nonneg, neg_pos]

theorem until_day_open (h : ∀ s b, b ∉ B → C.welfare wait s b = C.welfare now s b) {θ₁ θ₂ : Θ} (h1 : θ₁ ∈ A) (h2 : θ₂ ∈ A)
    {t₁ t₂ : ℝ} (hg : 0 < once C now wait B (p θ₁) (fun z => min z t₁))
    (hl : once C now wait B (p θ₂) (fun z => min z t₂) < 0) : AdmittedPriors.Split C A p wait now :=
  ⟨fun hB => absurd (((until_day_keeps_iff h).1 hB).1 θ₁ h1 t₁) (not_le.2 hg),
   fun hB => absurd (((beats_finite_iff fun s b hb => (h s b hb).symm).1 hB).1 θ₂ h2 t₂) (not_le.2 hl)⟩

end Until

namespace Example

abbrev world : World := BareLastDay.Example.world

def lev (u v : Fin 5 → ℝ) (l : Bool) (b : ℕ × Fin 5) : ℝ :=
  if l then (if 1 ≤ b.1 then u b.2 else if b.2 = 4 then v 4 - 3 else v b.2) else v b.2

structure Ok (u v : Fin 5 → ℝ) : Prop where
  u0 : ∀ i, 0 ≤ u i
  u1 : ∀ i, u i ≤ 12
  v0 : ∀ i, 0 ≤ v i
  v1 : ∀ i, v i ≤ 12
  v4 : 3 ≤ v 4

variable {u v : Fin 5 → ℝ}

theorem lev_nonneg (h : Ok u v) (l b) : 0 ≤ lev u v l b := by
  unfold lev
  split_ifs
  exacts [h.u0 _, by linarith [h.v4], h.v0 _, h.v0 _]

theorem lev_le (h : Ok u v) (l b) : lev u v l b ≤ 12 := by
  unfold lev
  split_ifs
  exacts [h.u1 _, by linarith [h.v1 4], h.v1 _, h.v1 _]

noncomputable abbrev con (h : Ok u v) : Contract world :=
  Assemble.assemble Bool Set.univ
    { State := Bool, states := Finset.univ
      bad := fun s b => b = if s then (0, 0) else (0, 2)
      bad_actor := fun s b hb => by subst hb; cases s <;> simp
      some_bad := fun s => ⟨_, rfl⟩
      some_good := fun s => by
        cases s
        · exact ⟨(0, 0), Or.inl rfl, by simp⟩
        · exact ⟨(0, 2), Or.inr rfl, by simp⟩
      bad_possible := fun b hb => by
        rcases hb with rfl | rfl
        · exact ⟨⟨true, by simp⟩, ⟨false, by simp⟩⟩
        · exact ⟨⟨false, by simp⟩, ⟨true, by simp⟩⟩
      animal_lower := fun _ _ hb _ => by cases hb }
    (Assemble.Economy.offset (fun l _ b => lev u v l b) 0 60 (fun l s b => by simpa using lev_nonneg h l b) (by norm_num)
      fun l s _ n g hg => by
        have h1 : g.card ≤ 5 := by
          refine (card_le_card_of_injOn (t := (univ : Finset (Fin 5))) (fun b => b.2) (fun _ _ => mem_coe.2 (mem_univ _))
            fun b hb b' hb' he => Prod.ext ?_ he).trans (by simp)
          rw [show b.1 = n from (hg b hb).2, show b'.1 = n from (hg b' hb').2]
        have h2 : ∑ b ∈ g, (lev u v l b + 0) ≤ g.card • (12 : ℝ) := sum_le_card_nsmul _ _ _ fun b _ => by
          rw [add_zero]; exact lev_le h l b
        have h3 : (g.card : ℝ) ≤ 5 := by exact_mod_cast h1
        rw [nsmul_eq_mul] at h2
        linarith)

theorem repeats (h : Ok u v) : Repeats (con h) true false 1 {(0, 4)} (fun g i => (1 + g, i)) (fun _ : Fin 5 => 1) (fun _ => u)
    fun _ => v where
  inj g i g' i' he := by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact ⟨by simpa using h1, h2⟩
  gen g i := rfl
  chance g i := rfl
  new s g i := by
    show lev u v true (1 + g, i) = _
    simp [lev]
  old s g i := rfl
  apart g i := by simp
  same s b hb hn := by
    obtain ⟨g, i⟩ := b
    show lev u v true (g, i) = lev u v false (g, i)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hi : i ≠ 4 := fun hi => hb (by rw [hi]; exact mem_singleton_self _)
      simp [lev, hi]
    · exact absurd (show ((g, i) : ℕ × Fin 5) = (1 + (g - 1), i) from Prod.ext (show g = 1 + (g - 1) by omega) rfl)
        (hn (g - 1) i)

noncomputable def q (_ : Unit) (_ : Bool) : ℝ := 1 / 2

theorem brings_eq (h : Ok u v) (t : ℝ) : brings (con h) (q ()) (fun _ : Fin 5 => 1) (fun _ => u) (fun _ => v) t =
    ∑ i, (min (u i) t - min (v i) t) := by
  show ∑ k ∈ (univ : Finset Bool) ×ˢ (univ : Finset (Fin 5)), q () k.1 * 1 * (min (u k.2) t - min (v k.2) t) = _
  rw [sum_product, Fintype.sum_bool]
  simp only [q, mul_one, ← mul_sum]
  ring

theorem pays (h : Ok u v) (s : Bool) {b : world.Being} (hb : b ∈ ({(0, 4)} : Finset world.Being)) :
    (con h).welfare true s b = v 4 - 3 ∧ (con h).welfare false s b = v 4 := by
  rw [mem_singleton.1 hb]
  exact ⟨rfl, rfl⟩

theorem ok₁ : Ok ![8, 9, 5, 5, 12] ![9, 8, 5, 5, 12] := by
  constructor <;> first | (intro i; fin_cases i <;> norm_num) | norm_num

theorem swap_keeps : AdmittedPriors.Beats (con ok₁) {()} q false true :=
  tie_keeps (repeats ok₁) (fun _ _ _ => by unfold q; norm_num)
    (fun s b hb => by obtain ⟨h1, h2⟩ := pays ok₁ s hb; rw [h1, h2]; norm_num)
    (fun _ _ t => by rw [brings_eq]; simp [Fin.sum_univ_five]; ring)
    ⟨(), mem_singleton_self _, true, by unfold q; norm_num, (0, 4), mem_singleton_self _, by
      obtain ⟨h1, h2⟩ := pays ok₁ true (mem_singleton_self _); rw [h1, h2]; norm_num⟩

theorem ok₂ : Ok ![9, 9, 5, 5, 12] ![8, 8, 5, 5, 12] := by
  constructor <;> first | (intro i; fin_cases i <;> norm_num) | norm_num

theorem better_moves : AdmittedPriors.Beats (con ok₂) {()} q true false := by
  have e : ∀ t : ℝ, brings (con ok₂) (q ()) (fun _ : Fin 5 => 1) (fun _ => ![9, 9, 5, 5, 12]) (fun _ => ![8, 8, 5, 5, 12]) t =
      2 * (min 9 t - min 8 t) := fun t => by rw [brings_eq]; simp [Fin.sum_univ_five]; ring
  refine better_law_replaces (z := 9) (repeats ok₂)
    (fun s b hb => by obtain ⟨h1, h2⟩ := pays ok₂ s hb; rw [h1, h2]; norm_num) (singleton_nonempty _)
    (fun s b hb => by obtain ⟨h1, -⟩ := pays ok₂ s hb; rw [h1]; norm_num) (fun _ _ t => ?_) fun _ _ t ht => ?_
  · rw [e]; exact mul_nonneg zero_le_two (sub_nonneg.2 (min_le_min_right t (by norm_num)))
  · rw [e, min_eq_left ht.le, min_eq_left (show (8 : ℝ) ≤ t by linarith)]; norm_num

theorem ok₃ : Ok ![4, 4, 5, 5, 12] ![9, 0, 5, 5, 12] := by
  constructor <;> first | (intro i; fin_cases i <;> norm_num) | norm_num

theorem split_open : AdmittedPriors.Split (con ok₃) {()} q true false := by
  refine cost_never_decides (t₁ := 4) (t₂ := 9) (repeats ok₃) (mem_singleton_self ()) (mem_singleton_self ()) ?_ ?_
  · rw [brings_eq]; simp only [Fin.sum_univ_five]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [brings_eq]; simp only [Fin.sum_univ_five]; norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

end Example

end Lex.BarePassage
