import Lex.Freedom
import Lex.EqualRights
import Lex.Proportionality
import Lex.Majority
import Lex.Elections
import Lex.Defences
import Lex.ThreeActorsII

open Finset Filter

namespace Lex.CounterConst

section Art8

open EqualRights.Worlds EqualRights.Worlds.Indivisible

theorem art8_kind_difference_justified :
    Indivisible.C.Justified .u ∧ kindW 0 = .human ∧ kindW 1 = .merged ∧
      Indivisible.C.chance 0 = Indivisible.C.chance 1 ∧
      (world Indivisible.cap).capable 0 0 ∧ (world Indivisible.cap).capable 1 0 ∧
      Indivisible.C.holds .u 0 0 ∧ ¬ Indivisible.C.holds .u 1 0 := by
  refine ⟨justified_u, rfl, rfl, by simp [chanceW], ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩, rfl, show ¬ ((1 : Fin 4) = 0) by decide⟩

end Art8

section Art12

open Freedom Freedom.Small Contract

noncomputable def libW (l : Bool) (s : S4) (b : B3) : ℝ :=
  if b = 0 then (if l then 3 else 2) else if b = 1 then (if l ∧ s.1 = 0 then -1 else 0) else 5

noncomputable abbrev libM : Contract world3 := mk Bool Set.univ libW (freeR 0)

theorem lib_util : V3 id (libW false) < V3 id (libW true) := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, libW]
  norm_num

theorem lib_cautious : V3 (fun x => min x 0) (libW true) < V3 (fun x => min x 0) (libW false) := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, libW]

theorem art12_curtailment_justified :
    Sovereign libM capAll liftB ∧ libM.Justified false ∧ libM.Justified true ∧
      ExAnteFreedom libM capAll liftB false ∧
      libM.chance 0 * (libM.expWelfare true 0 - libM.expWelfare false 0) = 8 ∧
      libM.chance 1 * (libM.expWelfare false 1 - libM.expWelfare true 1) = 4 ∧
      libM.expWelfare false 2 = libM.expWelfare true 2 := by
  have hS : Sovereign libM capAll liftB := sovereign_R fun s _ => by norm_num [libW]
  have hF : libM.Justified false :=
    justified_bool false (not_superior_mk ⟨fun x => min x 0, chooser_min 0, lib_cautious⟩)
  refine ⟨hS, hF, justified_bool true (not_superior_mk ⟨id, chooser_id, lib_util⟩),
    exAnteFreedom_of_justified hS hF, ?_, ?_, ?_⟩
  · rw [expWelfare_mk, expWelfare_mk]
    show chance3 0 * _ = _
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, libW, chance3]
    norm_num
  · rw [expWelfare_mk, expWelfare_mk]
    show chance3 1 * _ = _
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, libW, chance3]
    norm_num
  · rw [expWelfare_mk, expWelfare_mk]
    simp [libW]

end Art12

section Art23

open Freedom.Small Contract

noncomputable def necW (l : Bool) (s : S4) (b : B3) : ℝ :=
  if b = 0 then (if s.2 = 0 ∧ l = false then 0 else 5)
  else if b = 1 then (if l ∧ (s.2 = 0 ∨ s.1 = 0) then 4 else 5) else 5

noncomputable abbrev necM : Contract world3 := mk Bool Set.univ necW (freeR 1)

theorem nec_V3 (φ : ℝ → ℝ) :
    V3 φ (necW true) = 2 * (2 * φ 5 + 2 * φ 4 + φ 5) + (2 * φ 5 + 2 * φ 4 + φ 5) + (2 * φ 5 + 2 * φ 5 + φ 5) ∧
    V3 φ (necW false) = 2 * (2 * φ 0 + 2 * φ 5 + φ 5) + 2 * (2 * φ 5 + 2 * φ 5 + φ 5) := by
  constructor <;> simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, necW] <;> ring

theorem art23_necessity_superior : necM.Superior true false ∧ ¬ necM.Justified false := by
  have hsup : necM.Superior true false := by
    refine superior_mk (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩
    · obtain ⟨h1, h2⟩ := nec_V3 φ
      rw [h1, h2]
      have hc := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (5 : ℝ))
        (show (0 : ℝ) ≤ 1 / 5 by norm_num) (show (0 : ℝ) ≤ 4 / 5 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hc
      norm_num at hc
      have hm := hφ.1 (show (0 : ℝ) ≤ 4 by norm_num)
      linarith
    · obtain ⟨h1, h2⟩ := nec_V3 id
      rw [h1, h2]
      norm_num
  exact ⟨hsup, fun h => h.2 true (Set.mem_univ _) hsup⟩

end Art23

section Art42

open Proportionality

noncomputable def flat : Setting 2 where
  harm := ![0, 1, 2]
  gain := ![0, 1, 1]
  σ := 3
  ρ := fun _ => 1
  harm_zero := rfl
  harm_mono := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp <;> norm_num
  gain_zero := rfl
  gain_nonneg := fun i => by fin_cases i <;> simp
  σ_pos := by norm_num
  ρ_pos := fun _ => one_pos

theorem flat_D : flat.DeterrencePays := by
  intro k hk
  fin_cases k
  · exact absurd rfl hk
  all_goals simp [flat, Fin.sum_univ_three]; norm_num

theorem art42_least_not_increasing :
    BadMinority flat.contract3 ∧ flat.contract3.Justified flat.least ∧
      ¬ IncreasingInHarm flat.harm flat.least.1 ∧
      ∀ L : Sched 2, flat.contract3.Justified L → flat.Deters L.1 → ¬ IncreasingInHarm flat.harm L.1 := by
  obtain ⟨hG, hJ, huniq, -⟩ := flat.veil_chooses_least3 flat_D
  have hni : ¬ IncreasingInHarm flat.harm flat.least.1 := fun h => by
    have := h 1 2 (by simp [flat])
    simp [flat] at this
  exact ⟨hG, hJ, hni, fun L hL hd => by rw [huniq L hL hd]; exact hni⟩

end Art42

section Art51

open Majority

noncomputable def veilValueB {V : Type*} [Fintype V] [DecidableEq V] (base : V → ℝ) (w : V → ℝ)
    (μ : Finset V → ℝ) (φ : ℝ → ℝ) (f : Decision V) : ℝ :=
  ∑ S, μ S * ∑ v, w v * φ (base v + if Wins f S v then 1 else 0)

noncomputable def baseV : Fin 3 → ℝ := ![10, 10, 0]

noncomputable def maj : Decision (Fin 3) := majorityOn (fun _ => (1 : ℝ)) univ

def dict2 : Decision (Fin 3) := fun S => decide (2 ∈ S)

theorem maj_isMajority : IsMajority (only (fun _ => (1 : ℝ)) univ) maj :=
  majorityOn_isMajority _ _

theorem inner_cautious (f : Decision (Fin 3)) (S : Finset (Fin 3)) :
    ∑ v, min (baseV v + if Wins f S v then 1 else 0) 1 = 2 + if Wins f S 2 then 1 else 0 := by
  simp only [Fin.sum_univ_three, baseV]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  split_ifs <;> norm_num

theorem maj01 : maj {0, 1} = true := by
  rw [maj, majorityOn, decide_eq_true_iff]
  simp only [Finset.inter_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast

theorem wins_dict2 (S : Finset (Fin 3)) : Wins dict2 S 2 := by
  simp [Wins, dict2]

theorem art51_unequal_levels :
    (∀ (μ : Finset (Fin 3) → ℝ), (∀ S, 0 ≤ μ S) → ∀ f : Decision (Fin 3),
      veilValueB baseV (fun _ => 1) μ (fun x => min x 1) f ≤
        veilValueB baseV (fun _ => 1) μ (fun x => min x 1) dict2) ∧
    veilValueB baseV (fun _ => 1) (fun S => if S = {0, 1} then 1 else 0) (fun x => min x 1) maj <
      veilValueB baseV (fun _ => 1) (fun S => if S = {0, 1} then 1 else 0) (fun x => min x 1) dict2 ∧
    veilValueB baseV (fun _ => 1) (fun S => if S = {0, 1} then 1 else 0) id dict2 <
      veilValueB baseV (fun _ => 1) (fun S => if S = {0, 1} then 1 else 0) id maj := by
  refine ⟨fun μ hμ f => ?_, ?_, ?_⟩
  · unfold veilValueB
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hμ S)
    simp only [one_mul]
    rw [inner_cautious, inner_cautious, if_pos (wins_dict2 S)]
    split_ifs <;> norm_num
  · unfold veilValueB
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [inner_cautious, inner_cautious, if_pos (wins_dict2 _)]
    have : ¬ Wins maj {0, 1} 2 := by
      simp only [Wins, maj01, iff_true]
      decide
    rw [if_neg this]
    norm_num
  · unfold veilValueB
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [Fin.sum_univ_three, Wins, maj01, dict2, baseV]
    norm_num

end Art51

section Jury

open Majority

theorem art51_jury_even {p : ℝ} (h1 : 1 / 2 < p) (h2 : p < 1) :
    tail p 1 1 = p ∧ tail p 2 2 = p ^ 2 ∧ tail p 2 2 < tail p 1 1 := by
  have e1 : tail p 1 1 = p := by simp [tail]
  have e2 : tail p 2 2 = p ^ 2 := by simp [tail]; ring
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2]
  nlinarith

end Jury

section Art92

open Majority

noncomputable def stL : Fin 2 → ℝ := ![3, 2]

noncomputable def seatsL : Fin 2 → ℝ := ![1, 1]

theorem art92_whole_seats :
    ¬ IsMajority stL (Elections.assembly seatsL) ∧
    ∀ φ : ℝ → ℝ, StrictMono φ →
      veilValue stL (fun S => if S = {0} then 1 else 0) φ (Elections.assembly seatsL) <
        veilValue stL (fun S => if S = {0} then 1 else 0) φ (majorityOn stL univ) := by
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  have hA : Elections.assembly seatsL {0} = false := by
    simp [Elections.assembly, majorityOn, seatsL, hc]
  have hM : majorityOn stL univ {0} = true := by
    simp [majorityOn, stL, hc]
    norm_num
  refine ⟨fun h => ?_, fun φ hφ => ?_⟩
  · have := (h {0}).1 (by simp [stL, hc]; norm_num)
    rw [hA] at this
    exact Bool.false_ne_true this
  · unfold veilValue
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [Fin.sum_univ_two, Wins, hA, hM]
    simp [stL]
    have := hφ (show (0 : ℝ) < 1 by norm_num)
    norm_num
    linarith

end Art92

section Art131

open Freedom.Small Contract

noncomputable def incA (l : Bool) : ℝ := if l then 8 else 20
noncomputable def incB (l : Bool) : ℝ := if l then 12 else 0
noncomputable def rateA (l : Bool) : ℝ := if l then 4 / 5 else 1 / 2
noncomputable def rateB : ℝ := 3 / 5

noncomputable def revA (l : Bool) : ℝ := rateA l * incA l
noncomputable def revTot (l : Bool) : ℝ := revA l + rateB * incB l

noncomputable def kept (l : Bool) : ℝ := (1 - rateA l) * incA l + (1 - rateB) * incB l

noncomputable def taxW (l : Bool) (_ : S4) (b : B3) : ℝ :=
  if b = 0 then kept l + revTot l / 2 else if b = 1 then revTot l / 2 else 5

noncomputable abbrev taxM : Contract world3 := mk Bool Set.univ taxW (fun _ _ _ => True)

theorem tax_numbers : revA true < revA false ∧ revTot false < revTot true ∧
    kept false + revTot false / 2 = 15 ∧ revTot false / 2 = 5 ∧
    kept true + revTot true / 2 = 66 / 5 ∧ revTot true / 2 = 34 / 5 := by
  simp only [revA, revTot, kept, rateA, incA, incB, rateB, if_true, Bool.false_eq_true, if_false]
  norm_num

theorem taxV3 (φ : ℝ → ℝ) (l : Bool) :
    V3 φ (taxW l) = 4 * (2 * φ (kept l + revTot l / 2) + 2 * φ (revTot l / 2) + φ 5) := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, taxW]
  ring

theorem art131_past_base_peak :
    revA true < revA false ∧ revTot false < revTot true ∧ taxM.Superior true false ∧ ¬ taxM.Justified false := by
  obtain ⟨h1, h2, a0, a1, b0, b1⟩ := tax_numbers
  have hsup : taxM.Superior true false := by
    refine superior_mk (fun φ hφ => ?_) ⟨fun x => min x 6, chooser_min 6, ?_⟩
    · rw [taxV3, taxV3, a0, a1, b0, b1]
      have := chooser_incr hφ (a := 5) (b := 34 / 5) (c := 66 / 5) (d := 15) (by norm_num) (by norm_num)
        (by norm_num)
      linarith
    · rw [taxV3, taxV3, a0, a1, b0, b1]
      norm_num
  exact ⟨h1, h2, hsup, fun h => h.2 true (Set.mem_univ _) hsup⟩

end Art131

section G3

open ThreeActorsII ThreeActorsII.Freedom Freedom.Small

noncomputable abbrev libG := g3 libM half_mk 0 (by decide) (0, 0)
noncomputable abbrev necG := g3 necM half_mk 0 (by decide) (0, 0)
noncomputable abbrev taxG := g3 taxM half_mk 0 (by decide) (0, 0)

theorem g3_forms :
    BadMinority libG ∧ libG.Justified false ∧ BadMinority necG ∧ ¬ necG.Justified false ∧
      BadMinority taxG ∧ ¬ taxG.Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_, g3_badMinority _ _ _ _ _, ?_, g3_badMinority _ _ _ _ _, ?_⟩
  · rw [g3_justified_iff]; exact art12_curtailment_justified.2.1
  · rw [g3_justified_iff]; exact art23_necessity_superior.2
  · rw [g3_justified_iff]; exact art131_past_base_peak.2.2.2

end G3

end Lex.CounterConst
