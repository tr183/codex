import Lex.Elections

open Finset

namespace Lex.CoreExtElections

section Product

theorem card_even (m : ℕ) :
    ((univ : Finset (Finset (Fin (2 * m)))).filter (fun T => T.card = m)).card = Nat.centralBinom m := by
  rw [← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.centralBinom_eq_two_mul_choose]

theorem even_chance (m : ℕ) :
    ∑ T : Finset (Fin (2 * m)), (1 / 2 ^ (2 * m) : ℝ) * (if T.card = m then 1 else 0) = Elections.psi m := by
  rw [← Finset.mul_sum, Finset.sum_boole, card_even, Elections.psi, pow_mul]
  norm_num
  ring

def polityVote (m : ℕ) (v : Bool) (T : Finset (Fin (2 * m))) : Bool :=
  decide (m + 1 ≤ T.card + (if v then 1 else 0))

theorem pv_true_of_even {m : ℕ} {T : Finset (Fin (2 * m))} (h : T.card = m) : polityVote m true T = true := by
  simp [polityVote, h]

theorem pv_false_of_even {m : ℕ} {T : Finset (Fin (2 * m))} (h : T.card = m) : polityVote m false T = false := by
  simp [polityVote, h]

theorem pv_eq_of_uneven {m : ℕ} {T : Finset (Fin (2 * m))} (h : T.card ≠ m) :
    polityVote m true T = polityVote m false T := by
  unfold polityVote
  rw [decide_eq_decide]
  simp only [if_true, Bool.false_eq_true, if_false]
  constructor <;> intro <;> omega

theorem polity_pivot_iff (m : ℕ) (T : Finset (Fin (2 * m))) :
    polityVote m true T ≠ polityVote m false T ↔ T.card = m := by
  constructor
  · intro h
    by_contra hT
    exact h (pv_eq_of_uneven hT)
  · intro h
    rw [pv_true_of_even h, pv_false_of_even h]
    decide

theorem decisive_iff {m : ℕ} {Ω : Type*} (f : Bool → Ω → Bool) (T : Finset (Fin (2 * m))) (ω : Ω) :
    f (polityVote m true T) ω ≠ f (polityVote m false T) ω ↔ T.card = m ∧ f true ω ≠ f false ω := by
  by_cases h : T.card = m
  · rw [pv_true_of_even h, pv_false_of_even h]
    exact ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
  · rw [pv_eq_of_uneven h]
    exact ⟨fun k => absurd rfl k, fun k => absurd k.1 h⟩

theorem decide_chance_product (m : ℕ) {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (f : Bool → Ω → Bool) :
    ∑ T : Finset (Fin (2 * m)), ∑ ω : Ω, (1 / 2 ^ (2 * m) : ℝ) * q ω *
        (if f (polityVote m true T) ω ≠ f (polityVote m false T) ω then 1 else 0) =
      Elections.psi m * ∑ ω : Ω, q ω * (if f true ω ≠ f false ω then 1 else 0) := by
  have e : ∀ (T : Finset (Fin (2 * m))) (ω : Ω), (1 / 2 ^ (2 * m) : ℝ) * q ω *
      (if f (polityVote m true T) ω ≠ f (polityVote m false T) ω then 1 else 0) =
      ((1 / 2 ^ (2 * m) : ℝ) * (if T.card = m then 1 else 0)) *
        (q ω * (if f true ω ≠ f false ω then 1 else 0)) := by
    intro T ω
    by_cases h : T.card = m
    · rw [pv_true_of_even h, pv_false_of_even h, if_pos h]
      ring
    · rw [pv_eq_of_uneven h, if_neg h, if_neg (fun k => k rfl)]
      ring
  rw [Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun ω _ => e T ω, ← Finset.sum_mul_sum, even_chance]

theorem power_eq_product {K : Type*} (Q : Elections.Council K) (k : K) {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    (f : Bool → Ω → Bool) (hβ : Q.beta k = ∑ ω : Ω, q ω * (if f true ω ≠ f false ω then 1 else 0)) :
    Q.power k = ∑ T : Finset (Fin (2 * Q.m k)), ∑ ω : Ω, (1 / 2 ^ (2 * Q.m k) : ℝ) * q ω *
      (if f (polityVote (Q.m k) true T) ω ≠ f (polityVote (Q.m k) false T) ω then 1 else 0) := by
  rw [decide_chance_product, ← hβ]
  rfl

end Product

section Varying

variable {W : World} {C : Contract W}

theorem not_superior_of_prefers {l l' : C.Law} (h : C.Prefers l' l) : ¬ C.Superior l l' := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, h1, h2⟩ := ((h.apply φ hφ).and hev).exists
  linarith

def Drawing.swap {l l' : C.Law} (D : Elections.Drawing C l l') : Elections.Drawing C l' l where
  E := D.E'
  E' := D.E
  base := D.base
  harm := D.harm
  harm_nonneg := D.harm_nonneg
  wel := D.wel'
  wel' := D.wel

theorem Drawing.superior_iff {l l' : C.Law} (D : Elections.Drawing C l l') {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C.Superior l l' ↔ Contract.chanceOf C D.E < Contract.chanceOf C D.E' := by
  refine ⟨fun hs => ?_, fun h => D.superior h hb₀⟩
  by_contra hn
  exact not_superior_of_prefers ((Drawing.swap D).prefers (not_lt.1 hn)) hs

theorem independent_superior_iff {l l' : C.Law} (D : Elections.Drawing C l l') {ind inc : W.Being}
    (hE : D.E = fun s => C.bad s ind) (hE' : D.E' = fun s => C.selfish s inc) {b₀ : W.Being} (hb₀ : 0 < D.harm b₀) :
    C.Superior l l' ↔ Contract.pBad C ind < Contract.chanceOf C (fun s => C.selfish s inc) := by
  rw [Drawing.superior_iff D hb₀, hE, hE']
  rfl

namespace Varying

open Worlds

abbrev kd : Fin 3 → Kind := fun _ => .human

theorem kd_ne (b : Fin 3) : kd b ≠ .animal := by simp [kd]

def σv (l s b : Fin 3) : ℝ := if b = 2 ∧ ((l = 0 ∧ s ≠ 2) ∨ (l = 1 ∧ s = 1)) then 1 else 0

def selv (s b : Fin 3) : Prop := s ≠ b + 2

noncomputable abbrev Cv : Contract (pers 3 kd kd_ne) :=
  mkPers (Fin 3) (Fin 3) Unit (fun _ => 1) (fun _ => one_pos) (oneBad 3) oneBad_some_bad
    (oneBad_some_good (by norm_num)) (oneBad_possible (by norm_num)) (fun b b' => oneBad_chance_eq b b')
    (fun l s b => -σv l s b) (fun _ _ _ => ()) (fun l s b _ => -σv l s b) (fun _ _ _ => 0) selv
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun b => by
      simp only [Finset.sum_filter]
      fin_cases b <;> simp [selv, Fin.sum_univ_three] <;> norm_num)
    (fun _ _ => True)

theorem not_extreme : ¬ Cv.selfish 2 0 := by simp [selv]

theorem badMinority : BadMinority Cv :=
  ⟨fun b _ => by
    simp only [Contract.pBad, Finset.sum_filter]
    fin_cases b <;> simp [oneBad, Fin.sum_univ_three] <;> norm_num⟩

def harmV (b : Fin 3) : ℝ := if b = 2 then 1 else 0

noncomputable def drawing : Elections.Drawing Cv 1 0 where
  E s := Cv.bad s 1
  E' s := Cv.selfish s 0
  base _ := 0
  harm := harmV
  harm_nonneg b := by unfold harmV; split_ifs <;> norm_num
  wel s b := by
    show -σv 1 s b = _
    fin_cases s <;> fin_cases b <;> simp [σv, harmV, oneBad]
  wel' s b := by
    show -σv 0 s b = _
    fin_cases s <;> fin_cases b <;> simp [σv, harmV, selv]

theorem drawing_varying : Cv.Superior 1 0 ∧ ¬ Cv.selfish 2 0 :=
  ⟨drawing.independent_superior badMinority (ind := 1) (inc := 0) trivial trivial rfl rfl (b₀ := 2)
    (by simp [drawing, harmV]), not_extreme⟩

theorem own_stake_gt_half : 1 / 2 < Contract.chanceOf Cv (fun s => Cv.selfish s 0) / Contract.mass Cv := by
  have h := Contract.selfish_gt_half (C := Cv) (b := 0) trivial
  have hm : 0 < Contract.mass Cv := Contract.mass_pos_of (0 : Fin 3)
  rw [lt_div_iff₀ hm]
  linarith

end Varying

end Varying

end Lex.CoreExtElections
