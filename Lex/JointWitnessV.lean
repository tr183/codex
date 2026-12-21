import Lex.JointWitnessIV
import Lex.TRulesCut
import Lex.APGRows

open Finset Filter

namespace Lex.JointWitnessV

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open JointWitness (JL wJ)
open JointAllII (LawT baseT mapT KeepsD keepsD_check keepsD_measure keepsD_liberty)
open HybridRisk APCommonFactor

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {lam : ℝ}

theorem sep_contractL (lam : ℝ) (F : Frame) : APGRows.Sep (contractL lam F) := by
  intro s s' h
  have h0 : (contractL lam F).bad s (F.ind s.val) :=
    ⟨F.ind_actor _, by rw [F.ind_key]; exact Nat.mod_eq_of_lt s.isLt⟩
  have h1 : (F.key (F.ind s.val)).1 % 3 = s'.val := ((h _).1 h0).2
  rw [F.ind_key] at h1
  exact Fin.ext (by rw [← h1]; exact (Nat.mod_eq_of_lt s.isLt).symm)

theorem apG_contractL (lam : ℝ) (F : Frame) (cap : F.W.Being → Prop) (l l' : LawT) :
    ((PrefersFL (contractL lam F) cap (kG (contractL lam F)) l l' ↔ (contractL lam F).Prefers l l') ∧
      (SuperiorFL (contractL lam F) cap (kG (contractL lam F)) l l' ↔ (contractL lam F).Superior l l')) ∧
    ∀ b, ConductOnly (contractL lam F) ((contractL lam F).welfare l) b :=
  ⟨iff_core_of_sep (sep_contractL lam F) l l', fun b => conductOnly_of_sep (sep_contractL lam F) _ b⟩

section Spread

variable {W : World} {C : Contract W}

def Spread (C : Contract W) (x y : C.Law) : Prop :=
  ∀ s b, cmean C (kG C) (C.welfare x) s b = C.welfare y s b

theorem value_le_of_spread {x y : C.Law} (h : Spread C x y) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
    C.value T φ x ≤ C.value T φ y := by
  have h1 := post_le_valueF (cap := fun _ => True) (κ := kG C) hφ T (C.welfare x)
  have e : valueF C (fun _ => True) (kG C) T φ (C.welfare x) = Contract.valueP C T φ (C.welfare y) := by
    rw [VeilRobust.valueP_eq_beings]
    unfold valueF posF
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [if_true]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [h s b]
  have e1 : C.value T φ x = Contract.valueP C T φ (C.welfare x) := rfl
  have e2 : C.value T φ y = Contract.valueP C T φ (C.welfare y) := rfl
  rw [e1, e2, ← e]
  exact h1

theorem superior_of_spread {x y z : C.Law} (h : Spread C x y) (hs : C.Superior x z) : C.Superior y z := by
  obtain ⟨hp, φ, hφ, hlt⟩ := hs
  refine ⟨hp.mono fun T hT ψ hψ => le_trans (hT ψ hψ) (value_le_of_spread h hψ T), φ, hφ,
    hlt.mono fun T hT => lt_of_lt_of_le hT (value_le_of_spread h hφ T)⟩

theorem justified_of_spreads {z : C.Law} (hz : z ∈ C.feasible)
    (hno : ∀ l ∈ C.feasible, (∃ y ∈ C.feasible, Spread C l y) ∨ ¬ C.Superior l z)
    (hbase : ∀ y ∈ C.feasible, ¬ C.Superior y z) : C.Justified z := by
  refine ⟨hz, fun l hl hs => ?_⟩
  rcases hno l hl with ⟨y, hy, hsp⟩ | hn
  · exact hbase y hy (superior_of_spread hsp hs)
  · exact hn hs

theorem valueF_spread {x y : C.Law} (h : Spread C x y) (T : ℕ) (φ : ℝ → ℝ) :
    valueF C (fun _ => True) (kG C) T φ (C.welfare x) = valueF C (fun _ => True) (kG C) T φ (C.welfare y) := by
  unfold valueF posF
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [if_true]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hy : cmean C (kG C) (C.welfare y) s b = C.welfare y s b := by
    rw [cmean_col (κ := kG C) (v := fun t a => cmean C (kG C) (C.welfare x) t a) (fun t => (h t b).symm),
      cmean_cmean, h s b]
  rw [h s b, hy]

theorem tieG_of_spread {x y : C.Law} (h : Spread C x y) :
    PrefersFL C (fun _ => True) (kG C) x y ∧ PrefersFL C (fun _ => True) (kG C) y x ∧
      ¬ SuperiorFL C (fun _ => True) (kG C) x y ∧ ¬ SuperiorFL C (fun _ => True) (kG C) y x := by
  have e := valueF_spread h
  refine ⟨Eventually.of_forall fun T φ _ => (e T φ).ge, Eventually.of_forall fun T φ _ => (e T φ).le, ?_, ?_⟩
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [e T φ] at hT; exact lt_irrefl _ hT
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [e T φ] at hT; exact lt_irrefl _ hT

end Spread

namespace Nature

open Classical

abbrev St := Fin 3 × Fin 2 × Fin 2

def badN (st : St) (b : ℕ × Fin 3) : Prop :=
  if b.2 = 1 then (st.2.1 = 0 ∧ b.1 % 3 = st.1.val) ∨ (st.2.1 = 1 ∧ b.1 % 3 = (st.1.val + 1) % 3)
  else b.1 % 3 = st.1.val

def flip (st : St) : St := (st.1, st.2.1, st.2.2 + 1)

theorem flip_flip (st : St) : flip (flip st) = st := by
  obtain ⟨s, c, n⟩ := st
  simp only [flip, Prod.mk.injEq, true_and]
  fin_cases n <;> decide

theorem badN_flip (st : St) (b : ℕ × Fin 3) : badN (flip st) b ↔ badN st b := Iff.rfl

theorem card_bad (b : ℕ × Fin 3) :
    ∑ st : St, (if badN st b then (1 : ℝ) / 12 else 0) = 1 / 3 := by
  obtain ⟨g, i⟩ := b
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  have h : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  fin_cases i <;> rcases h with h | h | h <;> simp [badN, h] <;> norm_num

theorem card_both (g : ℕ) :
    ∑ st : St, (if badN st (g, 1) ∧ badN st (g, 2) then (1 : ℝ) / 12 else 0) = 1 / 6 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  have h : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [badN, h] <;> norm_num

noncomputable abbrev veilN : Assemble.Veil socWorldM where
  State := St
  states := univ
  prob _ := 1 / 12
  prob_pos _ := by norm_num
  bad := badN
  some_bad st := ⟨(st.1.val, 0), by simp [badN, Nat.mod_eq_of_lt st.1.isLt]⟩
  some_good st := ⟨(st.1.val + 1, 0), trivial, by
    have := st.1.isLt
    simp only [badN]
    simp
    omega⟩
  bad_possible b _ := by
    obtain ⟨g, i⟩ := b
    refine ⟨⟨(⟨g % 3, Nat.mod_lt _ (by norm_num)⟩, 0, 0), ?_⟩, ⟨(⟨(g + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, 0, 0), ?_⟩⟩
    · unfold badN; split_ifs <;> simp
    · unfold badN; split_ifs <;> simp <;> omega
  chance := F₃.ch
  chance_pos := F₃.ch_pos
  standing := F₃.st
  standing_split := F₃.standing_split
  copies_equal := F₃.copies_equal
  persons_equal := F₃.persons_equal
  animal_lower := F₃.animal_lower

inductive NL
  | cur | lib | ins | cnd
  deriving DecidableEq

noncomputable def wN : NL → St → ℝ
  | .cur, _ => -3
  | .lib, st => if st.2.2 = 0 then -1 else -4
  | .ins, _ => -5 / 2
  | .cnd, st => if st.1 = 1 then -4 else -2

theorem wN_nonpos (l : NL) (st : St) : wN l st ≤ 0 := by
  cases l <;> simp only [wN] <;> (try split_ifs) <;> norm_num

noncomputable def σN (l : NL) (st : St) (b : ℕ × Fin 3) : ℝ := if b = (0, 0) then -wN l st else 0

theorem σN_nonneg (l : NL) (st : St) (b : ℕ × Fin 3) : 0 ≤ σN l st b := by
  unfold σN; split_ifs
  · linarith [wN_nonpos l st]
  · exact le_rfl

noncomputable abbrev CN : Contract socWorldM :=
  Assemble.assemble NL Set.univ veilN (Assemble.Economy.pain σN σN_nonneg fun _ _ _ h => absurd trivial h)

abbrev bS : ℕ × Fin 3 := (0, 0)

theorem welN (l : NL) (st : St) (b : ℕ × Fin 3) : CN.welfare l st b = if b = bS then wN l st else 0 := by
  show -σN l st b = _
  unfold σN; split_ifs <;> simp

theorem badCN (st : St) (b : ℕ × Fin 3) : CN.bad st b ↔ badN st b := Iff.rfl

theorem welN_bS (l : NL) (st : St) : CN.welfare l st bS = wN l st := by rw [welN, if_pos rfl]

theorem welN_ne (l : NL) (st : St) {b : ℕ × Fin 3} (hb : b ≠ bS) : CN.welfare l st b = 0 := by
  rw [welN, if_neg hb]

theorem massN : ∑ st ∈ CN.states, CN.prob st = 1 := by
  show ∑ _st : St, (1 : ℝ) / 12 = 1
  simp

theorem pBadN (b : ℕ × Fin 3) : CN.pBad b = 1 / 3 := by
  unfold Contract.pBad
  rw [Finset.sum_filter]; exact card_bad b

theorem badMinority_N : BadMinority CN :=
  ⟨fun b _ => by rw [pBadN, massN]; norm_num⟩

theorem kG_flip (b : socWorldM.Being) (st : St) : kG CN b (flip st) = kG CN b st := rfl

theorem cmean_of_flip {w : St → socWorldM.Being → ℝ} {b : socWorldM.Being} {m : ℝ}
    (hw : ∀ st, w st b + w (flip st) b = 2 * m) (st : St) : cmean CN (kG CN) w st b = m := by
  unfold cmean
  set F := (CN.states).filter (fun s' => kG CN b s' = kG CN b st) with hF
  have hmem : ∀ s' ∈ F, flip s' ∈ F := fun s' hs' => by
    rw [hF, Finset.mem_filter] at hs' ⊢
    exact ⟨Finset.mem_univ _, by rw [kG_flip]; exact hs'.2⟩
  have hsum : ∑ s' ∈ F, CN.prob s' * w s' b = ∑ s' ∈ F, CN.prob s' * w (flip s') b :=
    Finset.sum_nbij' flip flip hmem hmem (fun a _ => flip_flip a) (fun a _ => flip_flip a) (fun a _ => by
      show (1 : ℝ) / 12 * w a b = 1 / 12 * w (flip (flip a)) b
      rw [flip_flip])
  have hpos : 0 < ∑ s' ∈ F, CN.prob s' :=
    Finset.sum_pos (fun _ _ => CN.prob_pos _) ⟨st, by rw [hF, Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩⟩
  have h2 : ∑ s' ∈ F, CN.prob s' * w s' b = m * ∑ s' ∈ F, CN.prob s' := by
    have hA : ∑ s' ∈ F, CN.prob s' * w s' b + ∑ s' ∈ F, CN.prob s' * w (flip s') b =
        2 * m * ∑ s' ∈ F, CN.prob s' := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s' _ => by rw [← mul_add, hw s']; ring
    linarith [hsum]
  rw [h2, mul_div_assoc, div_self hpos.ne', mul_one]

abbrev capN : socWorldM.Being → Prop := fun _ => True

theorem ownPair (l l' : NL) : OwnPair CN bS (CN.welfare l) (CN.welfare l') := fun st a ha => by
  rw [welN_ne _ _ ha, welN_ne _ _ ha]

theorem exN (l : NL) : ex CN (CN.welfare l) bS = ∑ st : St, (1 : ℝ) / 12 * wN l st := by
  unfold ex
  exact Finset.sum_congr rfl fun st _ => by rw [welN_bS]

theorem exN_ne (l : NL) {b : ℕ × Fin 3} (hb : b ≠ bS) : ex CN (CN.welfare l) b = 0 := by
  unfold ex
  exact Finset.sum_eq_zero fun st _ => by rw [welN_ne _ _ hb, mul_zero]

theorem ex_lib : ex CN (CN.welfare .lib) bS = -5 / 2 := by
  rw [exN]; simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num

theorem ex_cur : ex CN (CN.welfare .cur) bS = -3 := by
  rw [exN]; simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN]

theorem ex_cnd : ex CN (CN.welfare .cnd) bS = -8 / 3 := by
  rw [exN]; simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num

theorem lib_indep (b : socWorldM.Being) (st : St) :
    cmean CN (kG CN) (CN.welfare .lib) st b = ex CN (CN.welfare .lib) b := by
  by_cases hb : b = bS
  · subst hb
    rw [ex_lib]
    refine cmean_of_flip (fun st => ?_) st
    obtain ⟨s, c, n⟩ := st
    rw [welN_bS, welN_bS]
    fin_cases n <;> simp [wN, flip] <;> norm_num
  · exact indep_of_sure massN (fun s s' => by rw [welN_ne _ _ hb, welN_ne _ _ hb]) st

theorem fst_of_bad_iff {st st' : St} (h : ∀ a, CN.bad st a ↔ CN.bad st' a) : st.1 = st'.1 := by
  have h0 : CN.bad st (st.1.val, 0) := by
    rw [badCN]; simp [badN, Nat.mod_eq_of_lt st.1.isLt]
  have h1 : st.1.val % 3 = st'.1.val := by
    have := (h _).1 h0
    rw [badCN] at this
    simpa [badN] using this
  exact Fin.ext (by rw [← h1, Nat.mod_eq_of_lt st.1.isLt])

theorem conduct_N (l : NL) (hl : l ≠ .lib) (b : socWorldM.Being) : ConductOnly CN (CN.welfare l) b := by
  intro st st' h
  by_cases hb : b = bS
  · subst hb
    rw [welN_bS, welN_bS]
    have e := fst_of_bad_iff h
    cases l <;> simp [wN, e] at hl ⊢
  · rw [welN_ne _ _ hb, welN_ne _ _ hb]

theorem lib_not_conduct : ¬ ConductOnly CN (CN.welfare .lib) bS := by
  intro h
  have := h ((0 : Fin 3), (0 : Fin 2), (0 : Fin 2)) ((0 : Fin 3), (0 : Fin 2), (1 : Fin 2)) (fun a => Iff.rfl)
  rw [welN_bS, welN_bS] at this
  norm_num [wN] at this

theorem not_sep_N : ¬ APGRows.Sep CN := by
  intro h
  have := h ((0 : Fin 3), (0 : Fin 2), (0 : Fin 2)) ((0 : Fin 3), (0 : Fin 2), (1 : Fin 2)) (fun a => Iff.rfl)
  exact absurd this (by decide)

theorem ni_N : (∀ b st, cmean CN (kG CN) (CN.welfare .lib) st b = ex CN (CN.welfare .lib) b) ∧
    ∀ l, l ≠ .lib → ∀ b, ConductOnly CN (CN.welfare l) b :=
  ⟨lib_indep, conduct_N⟩

theorem consent_N : PrefersFL CN capN (kG CN) .lib .cur ∧ ¬ CN.Prefers .lib .cur := by
  have h := freeSolo_G (cap := capN) massN (b := bS) trivial (ownPair .lib .cur) (w₀ := -3)
    (fun st => by rw [welN_bS]; rfl) (fun st => lib_indep bS st) (by rw [ex_lib]; norm_num)
    (s₀ := ((0 : Fin 3), (0 : Fin 2), (1 : Fin 2))) (by rw [welN_bS]; norm_num [wN])
  exact ⟨h.1, h.2⟩

theorem conduct_post_N : ¬ PrefersFL CN capN (kG CN) .cnd .cur ∧ ¬ CN.Prefers .cnd .cur ∧
    ex CN (CN.welfare .cur) bS < ex CN (CN.welfare .cnd) bS := by
  have hs : ∀ st, CN.welfare .cur st bS = -3 := fun st => by rw [welN_bS]; rfl
  have hd : CN.welfare .cnd ((1 : Fin 3), (0 : Fin 2), (0 : Fin 2)) bS < -3 := by rw [welN_bS]; norm_num [wN]
  refine ⟨victim_post_G (ownPair .cnd .cur) hs (fun a _ => conduct_N .cnd (by decide) a) hd,
    post_not_prefers_of_downside (ownPair .cnd .cur) hs hd, ?_⟩
  rw [ex_cur, ex_cnd]; norm_num

theorem ins_eq (st : St) (b : ℕ × Fin 3) :
    CN.welfare .ins st b = (∑ t ∈ CN.states, CN.prob t * CN.welfare .lib t b) / Contract.mass CN := by
  have hm : Contract.mass CN = 1 := massN
  rw [hm, div_one]
  show CN.welfare .ins st b = ex CN (CN.welfare .lib) b
  by_cases hb : b = bS
  · subst hb; rw [welN_bS, ex_lib]; rfl
  · rw [welN_ne _ _ hb, exN_ne _ hb]

theorem insurance_N : CN.Superior .ins .lib ∧ ¬ SuperiorFL CN capN (kG CN) .ins .lib ∧
    ¬ SuperiorFL CN capN (kG CN) .lib .ins := by
  refine ⟨Contract.superior_of_fullInsurance ins_eq (s0 := ((0 : Fin 3), (0 : Fin 2), (1 : Fin 2))) (b0 := bS)
    (by rw [welN_bS, welN_bS]; norm_num [wN]), ?_⟩
  exact APGRows.superior_of_fullInsurance_nature massN ins_eq (fun b _ st => lib_indep b st)
    (fun b hb => absurd trivial hb)

theorem value_sub (T : ℕ) (φ : ℝ → ℝ) (l l' : NL) :
    CN.value T φ l - CN.value T φ l' = CN.chance bS * ∑ st : St, (1 : ℝ) / 12 * (φ (wN l st) - φ (wN l' st)) := by
  have e : ∀ l : NL, CN.value T φ l = ∑ b ∈ socWorldM.upto T, CN.chance b *
      ∑ st ∈ CN.states, CN.prob st * φ (CN.welfare l st b) := fun l => VeilRobust.valueP_eq_beings T φ _
  rw [e, e, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem bS (socWorldM.mem_upto.2 (Nat.zero_le T))]
  · rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun st _ => by rw [welN_bS, welN_bS, ← mul_sub]
  · intro b _ hb
    simp [σN, hb]

theorem value_lt {l l' : NL} {φ : ℝ → ℝ} (h : 0 < ∑ st : St, (1 : ℝ) / 12 * (φ (wN l st) - φ (wN l' st))) (T : ℕ) :
    CN.value T φ l' < CN.value T φ l := by
  have := value_sub T φ l l'
  have hc := CN.chance_pos bS
  nlinarith [mul_pos hc h]

theorem not_superiorFL_of_id {l l' : NL} (h : ∀ T, CN.value T id l' < CN.value T id l) :
    ¬ SuperiorFL CN capN (kG CN) l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  have h1 := hT id chooser_id
  rw [valueF_id, valueF_id] at h1
  exact absurd h1 (not_le.2 (h T))

theorem not_superiorFL_self (l : NL) : ¬ SuperiorFL CN capN (kG CN) l l := by
  rintro ⟨-, φ, -, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  exact lt_irrefl _ hT

theorem ins_beats_cur (T : ℕ) : CN.value T id .cur < CN.value T id .ins :=
  value_lt (by simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num) T

theorem ins_beats_cnd (T : ℕ) : CN.value T id .cnd < CN.value T id .ins :=
  value_lt (by simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num) T

theorem ins_beats_lib (T : ℕ) : CN.value T (fun x => min x (-5 / 2)) .lib < CN.value T (fun x => min x (-5 / 2)) .ins :=
  value_lt (by simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num) T

theorem lib_beats_cur (T : ℕ) : CN.value T id .cur < CN.value T id .lib :=
  value_lt (by simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num) T

theorem lib_beats_cnd (T : ℕ) : CN.value T id .cnd < CN.value T id .lib :=
  value_lt (by simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, wN] ; norm_num) T

theorem justified_N : CN.Justified .ins ∧ JustifiedF CN capN (kG CN) .ins ∧ JustifiedF CN capN (kG CN) .lib ∧
    ¬ CN.Justified .lib := by
  have hins : ∀ l : NL, ¬ CN.Superior l .ins := fun l => by
    cases l
    · exact Contract.not_superior_of_lt chooser_id (Eventually.of_forall ins_beats_cur)
    · exact Contract.not_superior_of_lt (chooser_min (-5 / 2)) (Eventually.of_forall ins_beats_lib)
    · exact Contract.superior_irrefl _
    · exact Contract.not_superior_of_lt chooser_id (Eventually.of_forall ins_beats_cnd)
  refine ⟨⟨Set.mem_univ _, fun l _ => hins l⟩, ⟨Set.mem_univ _, fun l _ => ?_⟩, ⟨Set.mem_univ _, fun l _ => ?_⟩,
    fun hj => hj.2 .ins (Set.mem_univ _) insurance_N.1⟩
  · cases l
    · rw [(conduct_iff_G (fun b _ => conduct_N .cur (by decide) b) (fun b _ => conduct_N .ins (by decide) b)).2]
      exact hins .cur
    · exact insurance_N.2.2
    · exact not_superiorFL_self _
    · rw [(conduct_iff_G (fun b _ => conduct_N .cnd (by decide) b) (fun b _ => conduct_N .ins (by decide) b)).2]
      exact hins .cnd
  · cases l
    · exact not_superiorFL_of_id lib_beats_cur
    · exact not_superiorFL_self _
    · exact insurance_N.2.1
    · exact not_superiorFL_of_id lib_beats_cnd

theorem lib_spread : Spread CN .lib .ins := fun st b => by
  rw [lib_indep]
  by_cases hb : b = bS
  · subst hb; rw [ex_lib, welN_bS]; rfl
  · rw [exN_ne _ hb, welN_ne _ _ hb]

theorem cl_N (g : ℕ) :
    RankFree.pBad CN (g, 1) = 1 / 3 ∧ RankFree.pBad CN (g, 2) = 1 / 3 ∧ RankFree.pBoth CN (g, 1) (g, 2) = 1 / 6 ∧
      (RankFree.pBad CN (g, 1)) ^ 2 ≤ RankFree.pBoth CN (g, 1) (g, 2) ∧
      RankFree.pBoth CN (g, 1) (g, 2) < RankFree.pBad CN (g, 1) ∧
      RankFree.NotNegCorr CN (g, 1) (g, 2) ∧ ¬ (∀ st, CN.bad st (g, 1) ↔ CN.bad st (g, 2)) ∧
      socWorldM.lineage (g, 1) = socWorldM.lineage (g, 2) ∧ Contract.mass CN = 1 := by
  have h1 : RankFree.pBad CN (g, 1) = 1 / 3 := by
    unfold RankFree.pBad; rw [Finset.sum_filter]; convert card_bad (g, 1)
  have h2 : RankFree.pBad CN (g, 2) = 1 / 3 := by
    unfold RankFree.pBad; rw [Finset.sum_filter]; convert card_bad (g, 2)
  have h12 : RankFree.pBoth CN (g, 1) (g, 2) = 1 / 6 := by
    unfold RankFree.pBoth; rw [Finset.sum_filter]; convert card_both g
  refine ⟨h1, h2, h12, by rw [h1, h12]; norm_num, by rw [h1, h12]; norm_num, ?_, ?_, rfl, massN⟩
  · unfold RankFree.NotNegCorr; rw [h1, h2, h12]; norm_num
  · intro h
    have := (h (⟨g % 3, Nat.mod_lt _ (by norm_num)⟩, 1, 0)).2 (by rw [badCN]; simp [badN])
    rw [badCN] at this
    simp [badN] at this
    omega

end Nature

section Cert

open Unverifiable

theorem welP_gb0 (s : Fin 3) : (CLM lam).welfare (bJ .tP) s (gb 0) = 1 := by
  show (CL lam).welfare (bJ .tP) s (gb 0) = 1
  rw [welB_gb]; norm_num [wJ]

theorem welB_gb0 (s : Fin 3) : (CLM lam).welfare (bJ .tB) s (gb 0) = 5 / 2 := by
  show (CL lam).welfare (bJ .tB) s (gb 0) = 5 / 2
  rw [welB_gb]; norm_num [wJ]

theorem welPB_out (s : Fin 3) {b : ℕ × Fin 3} (hb : b ≠ gb 0) :
    (CLM lam).welfare (bJ .tP) s b = (CLM lam).welfare (bJ .tB) s b := by
  show (CL lam).welfare (bJ .tP) s b = (CL lam).welfare (bJ .tB) s b
  rcases cases_GB b with ⟨i, rfl⟩ | hb'
  · rw [welB_gb, welB_gb]
    have hi : i ≠ 0 := fun h => hb (by rw [h])
    simp [wJ, hi]
  · rw [welB_out hb', welB_out hb']

theorem chance_gb0 : (CLM lam).chance (gb 0) = 1 / 2 := chance_gb (lam := lam) 0

theorem excM : Contract.Exception (CLM lam) (bJ .tP) (bJ .tB) (0, 0) {gb 0} (3 / 4) (fun _ => -3 / 4) where
  official := trivial
  outside s b hb := welPB_out s (by simpa using hb)
  bad_net s _ := by rw [Finset.sum_singleton, welP_gb0, welB_gb0, chance_gb0]; norm_num
  good_net s _ := by rw [Finset.sum_singleton, welP_gb0, welB_gb0, chance_gb0]; norm_num

theorem bandedM : Contract.Banded (CLM lam) (bJ .tP) (bJ .tB) 1 (5 / 2) := by
  intro s b
  by_cases hb : b = gb 0
  · subst hb
    rw [welP_gb0, welB_gb0]
    constructor
    · intro _; norm_num
    · intro h; norm_num at h
  · rw [welPB_out s hb]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

noncomputable def certM (lam : ℝ) : CertInstance (pairM lam) where
  o := (0, 0)
  G := {gb 0}
  A := 3 / 4
  hon _ := -3 / 4
  lo := 1
  hi := 5 / 2
  c := 1
  e := 1
  S := 1
  D := 3 / 4
  exc := excM
  banded := bandedM
  lo_hi := by norm_num
  cert _ _ := by norm_num [PersonalRights.useGain]
  c0 := by norm_num
  A_pos := by norm_num
  S_pos := by norm_num
  q_pos := by
    show 0 < Contract.pBad (CLM lam) (0, 0) / Contract.mass (CLM lam)
    rw [pBadM, massM]; norm_num
  q_le := by
    show Contract.pBad (CLM lam) (0, 0) / Contract.mass (CLM lam) ≤ 1
    rw [pBadM, massM]; norm_num

theorem certM_nv : 1 - (certM lam).e ≤ (certM lam).breakEven := by
  show 1 - (1 : ℝ) ≤ (3 / 4) / 1
  norm_num

theorem ut_cert_M : PremiseUT.UT {pairM lam} ∧ PremiseUT.Unreliable (pairM lam) :=
  ⟨ut_of_nv fun M hM => by
      rw [Set.mem_singleton_iff] at hM
      subst hM
      exact Or.inr ⟨certM lam, certM_nv⟩,
    unreliable_of_nv (certM lam) certM_nv⟩

end Cert

section V10

theorem welfare_measure_true {l : LawS} (hl : l.measure = false) (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare {l with measure := true} s c = C₁.welfare l s c + if c = (0, 0) then 1 else 0 := by
  have h := welfare_measure (l := {l with measure := true}) rfl s c
  have e : ({ {l with measure := true} with measure := false } : LawS) = l := by cases l; simp_all
  rw [e] at h
  linarith

theorem justified_liberty {x : LawT} (hj : (CLM lam).Justified x) : (baseT x).liberty = true := by
  by_contra h
  have hf : (baseT x).liberty = false := by simpa using h
  refine hj.2 (mapT (fun l => {l with liberty := true}) x) (FeasL.mapT (keepsD_liberty true) hj.1)
    (Contract.superior_of_paretoBetter ⟨fun s b => le_libertyT (lam := lam) x s b, 0, (0, 0), ?_⟩)
  show (CL lam).welfare x 0 (0, 0) < (CL lam).welfare (mapT (fun l => {l with liberty := true}) x) 0 (0, 0)
  have h2 : welS {baseT x with liberty := true} 0 (linS (0, 0)) =
      welS (baseT x) 0 (linS (0, 0)) + if ((0, 0) : ℕ × Fin 3) = (0, 0) then 1 else 0 := welfare_liberty hf 0 (0, 0)
  rw [welfare_mapT (keepsD_liberty true)]
  show _ < _ + (welS {baseT x with liberty := true} 0 (linS (0, 0)) - welS (baseT x) 0 (linS (0, 0)))
  rw [h2]
  norm_num

theorem justified_measure {x : LawT} (hj : (CLM lam).Justified x) : (baseT x).measure = true := by
  by_contra h
  have hf : (baseT x).measure = false := by simpa using h
  have hd : ∀ s c, (CL lam).welfare (mapT (fun l => {l with measure := true}) x) s c =
      (CL lam).welfare x s c + if c = (0, 0) then 1 else 0 := fun s c => by
    have h2 : welS {baseT x with measure := true} s (linS c) =
        welS (baseT x) s (linS c) + if c = (0, 0) then 1 else 0 := welfare_measure_true hf s c
    rw [welfare_mapT (keepsD_measure true)]
    show _ + (welS {baseT x with measure := true} s (linS c) - welS (baseT x) s (linS c)) = _
    rw [h2]
    ring
  refine hj.2 (mapT (fun l => {l with measure := true}) x) (FeasL.mapT (keepsD_measure true) hj.1)
    (Contract.superior_of_paretoBetter ⟨fun s c => ?_, 0, (0, 0), ?_⟩)
  · show (CL lam).welfare x s c ≤ (CL lam).welfare (mapT (fun l => {l with measure := true}) x) s c
    rw [hd]; split_ifs <;> linarith
  · show (CL lam).welfare x 0 (0, 0) < (CL lam).welfare (mapT (fun l => {l with measure := true}) x) 0 (0, 0)
    rw [hd]; norm_num

theorem order10_M :
    (.inl lStar : LawT) ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT) ∧
    ∀ x ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT),
      x ∈ (CLM lam).PaternalismRules (instM lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
        ¬ permitsT x ∧ ¬ killsT x := by
  refine ⟨?_, fun x hx => ?_⟩
  · have hP := Derived.justified_principlesV3 (instM lam) (justified_star (lam := lam)) premisesV3M
    exact Contract.mem_orderL_tRules (justified_star (lam := lam))
      (Derived.justified_veiledV3 (instM lam) (justified_star (lam := lam)) premisesV3M)
      (Contract.weighedFreedomStrict_of_free (star_freeT (lam := lam))) hP.checks_and_balances hP.equal_rights
      (floor_starT (lam := lam))
  · have hj : (CLM lam).Justified x :=
      Contract.cascade_justified ((Contract.orderL_tRules (instM lam) 2 permitsT) ▸ hx)
    refine ⟨Contract.mem_paternalismRules_of_free _ fun b y => Or.inl (justified_liberty hj), fun hp => ?_,
      fun hk => ?_⟩
    · exact hj.2 _ (FeasL.mapT (keepsD_check true) hj.1) ((remedyT lam x hp).superior (progressiveT x hp) (worthT x hp))
    · have := justified_measure hj
      rw [show (baseT x).measure = false from hk] at this
      exact Bool.false_ne_true this

theorem order10_meets_v5 {x : LawT} (hx : x ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT)) :
    ∀ R ∈ (CLM lam).TRulesV5 (instM lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsT killsT, x ∈ R := by
  obtain ⟨h1, h2, h3⟩ := order10_M.2 x hx
  intro R hR
  simp only [Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

end V10

open Nature in

theorem whole_consistentV (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) :
    type_of% (whole_consistentIV hlam1 hlam4) ∧

    ((.inl lStar : LawT) ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT) ∧
      ∀ x ∈ (CLM lam).OrderL (instM lam) 2 ((CLM lam).TRules permitsT),
        x ∈ (CLM lam).PaternalismRules (instM lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
          ¬ permitsT x ∧ ¬ killsT x) ∧

    (PremiseUT.UT {pairM lam} ∧ 1 - (certM lam).e ≤ (certM lam).breakEven) ∧

    (BadMinority CN ∧ ¬ APGRows.Sep CN ∧ ¬ ConductOnly CN (CN.welfare .lib) bS ∧
      (∀ b st, cmean CN (kG CN) (CN.welfare .lib) st b = ex CN (CN.welfare .lib) b) ∧
      (∀ l, l ≠ .lib → ∀ b, ConductOnly CN (CN.welfare l) b) ∧
      (PrefersFL CN capN (kG CN) .lib .cur ∧ ¬ CN.Prefers .lib .cur) ∧
      (¬ PrefersFL CN capN (kG CN) .cnd .cur ∧ ¬ CN.Prefers .cnd .cur ∧
        ex CN (CN.welfare .cur) bS < ex CN (CN.welfare .cnd) bS) ∧
      (CN.Superior .ins .lib ∧ ¬ SuperiorFL CN capN (kG CN) .ins .lib ∧ ¬ SuperiorFL CN capN (kG CN) .lib .ins) ∧
      (CN.Justified .ins ∧ JustifiedF CN capN (kG CN) .ins ∧ JustifiedF CN capN (kG CN) .lib ∧ ¬ CN.Justified .lib) ∧
      (∀ g : ℕ, RankFree.pBad CN (g, 1) ^ 2 ≤ RankFree.pBoth CN (g, 1) (g, 2) ∧
        RankFree.pBoth CN (g, 1) (g, 2) < RankFree.pBad CN (g, 1) ∧ RankFree.NotNegCorr CN (g, 1) (g, 2))) ∧

    (∀ F : Frame, APGRows.Sep (contractL lam F)) := by
  refine ⟨whole_consistentIV hlam1 hlam4, order10_M, ⟨ut_cert_M.1, certM_nv⟩,
    ⟨badMinority_N, not_sep_N, lib_not_conduct, ni_N.1, ni_N.2, consent_N, conduct_post_N, insurance_N, justified_N,
      fun g => ⟨(cl_N g).2.2.2.1, (cl_N g).2.2.2.2.1, (cl_N g).2.2.2.2.2.1⟩⟩, fun F => sep_contractL lam F⟩

end Lex.JointWitnessV
