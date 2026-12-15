import Lex.Regulation
import Lex.Adjudication
import Lex.Speech
import Lex.Family

open Finset Filter

namespace Lex.EducationII

section Tenure

def payTen (b q : ℝ) : ℝ := b * q

noncomputable def payNo (b w ρ q₀ q : ℝ) : ℝ := b * q - if q₀ < q then ρ * w else 0

theorem carmichael_noTenure {b w ρ q₀ qL qH : ℝ} (hL : qL ≤ q₀) (hH : q₀ < qH) (h : b * (qH - qL) < ρ * w) :
    payNo b w ρ q₀ qH < payNo b w ρ q₀ qL := by
  unfold payNo
  simp only [hH, show ¬ q₀ < qL from not_lt.2 hL, ↓reduceIte]
  have e : b * (qH - qL) = b * qH - b * qL := by ring
  linarith

theorem carmichael_tenure {b qL qH : ℝ} (hb : 0 < b) (h : qL < qH) : payTen b qL < payTen b qH :=
  mul_lt_mul_of_pos_left h hb

theorem carmichael_needed {b w ρ q₀ qL qH : ℝ} (hL : qL ≤ q₀) (hH : q₀ < qH) (h : ρ * w < b * (qH - qL)) :
    payNo b w ρ q₀ qL < payNo b w ρ q₀ qH := by
  unfold payNo
  simp only [hH, show ¬ q₀ < qL from not_lt.2 hL, ↓reduceIte]
  have e : b * (qH - qL) = b * qH - b * qL := by ring
  linarith

variable {W : World} {C : Contract W}

theorem incumbent_blocks {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {hireH hireL : C.Action} {b w ρ q₀ qL qH : ℝ} (hpH : C.payoffIf l s j hireH = payNo b w ρ q₀ qH)
    (hpL : C.payoffIf l s j hireL = payNo b w ρ q₀ qL) (hL : qL ≤ q₀) (hH : q₀ < qH)
    (h : b * (qH - qL) < ρ * w) : C.act l s j ≠ hireH :=
  Contract.act_ne_of_lt hj hs (a' := hireL) (by rw [hpH, hpL]; exact carmichael_noTenure hL hH h)

theorem tenured_hires_better {l : C.Law} {s : C.State} {j : W.Being} (hj : W.actor j) (hs : C.selfish s j)
    {hireH hireL : C.Action} {b qL qH : ℝ} (hpH : C.payoffIf l s j hireH = payTen b qH)
    (hpL : C.payoffIf l s j hireL = payTen b qL) (hb : 0 < b) (h : qL < qH) : C.act l s j ≠ hireL :=
  Contract.act_ne_of_lt hj hs (a' := hireH) (by rw [hpH, hpL]; exact carmichael_tenure hb h)

end Tenure

section Freedom

variable {W : World} {C : Contract W}

alias academicFreedom_superior := Courts.insulation_superior

theorem dependent_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (academicFreedom_superior R hp hc hβ he₀ h hlt)

noncomputable def causeErr (e₀ β ε : ℝ) : ℝ := e₀ + ε * β * (1 - e₀)

theorem causeErr_self (e₀ β : ℝ) : causeErr e₀ β 1 = e₀ + β * (1 - e₀) := by
  unfold causeErr
  ring

theorem cause_gap (e₀ β ε : ℝ) : causeErr e₀ β 1 - causeErr e₀ β ε = (1 - ε) * β * (1 - e₀) := by
  unfold causeErr
  ring

theorem independent_cause_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β ε : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (hε : ε ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = causeErr e₀ β 1 * case b ∧
      Courts.mass C R.wrong' b = causeErr e₀ β ε * case b)
    (hlt : R.burden < (1 - ε) * β * (1 - e₀) * R.stake case) : C.Superior l' l := by
  have hg := cause_gap e₀ β ε
  have h0 : 0 ≤ (1 - ε) * β * (1 - e₀) := mul_nonneg (mul_nonneg (by linarith) hβ) (by linarith)
  exact Courts.Reform.superior_of_rates R hp hc h (by linarith) (by rw [hg]; exact hlt)

theorem insulation_idle {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E * case b)
    (hpos : 0 < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h (by rw [sub_self, zero_mul]; exact hpos)

end Freedom

section Speech

variable {W : World} {C : Contract W}

theorem viewpoint_superior (D : Disapproval C) {l l' : C.Law} {k t : W.Being} (hc : Speech.InterestedCensor C l l' k t)
    (hD : D.Only l l' t) : C.Superior l' l :=
  Speech.censorship_superior hc (Speech.directHarmOnly_of_only D hD)

theorem viewpoint_not_justified (D : Disapproval C) {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : Speech.InterestedCensor C l l' k t) (hD : D.Only l l' t) : ¬ C.Justified l :=
  Speech.not_justified_censorship hf hc (Speech.directHarmOnly_of_only D hD)

theorem viewpoint_not_weighed {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ} (D : Disapproval C)
    (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hc : Speech.HolderCost C l (lift l b x) b k err v)
    (hv : 0 < v) (hD : D.Only l (lift l b x) b) : ¬ C.WeighedFreedom compt lift l :=
  Speech.not_weighed_of_harmless hcur hf hc hv fun _ hc' => Disapproval.expWelfare_le_of_only D hD hc'

theorem viewpoint_not_weighedStrict {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being}
    {err : C.State → Prop} {v : ℝ} (D : Disapproval C) (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : Speech.HolderCost C l (lift l b x) b k err v) (hv : 0 < v) (hD : D.Only l (lift l b x) b) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  fun hw => viewpoint_not_weighed D hcur hf hc hv hD hw.weighed

end Speech

section Discipline

def findLoss (A π : ℝ) : ℝ := (1 - π) * A

def clearLoss (B π : ℝ) : ℝ := π * B

noncomputable def discThr (A B : ℝ) : ℝ := A / (A + B)

theorem find_better_iff {A B π : ℝ} (hA : 0 < A) (hB : 0 < B) :
    findLoss A π < clearLoss B π ↔ discThr A B < π :=
  Chooser.two_error_lt_iff (by linarith)

theorem find_le_iff {A B π : ℝ} (hA : 0 < A) (hB : 0 < B) :
    findLoss A π ≤ clearLoss B π ↔ discThr A B ≤ π :=
  Chooser.two_error_le_iff (by linarith)

noncomputable def ruleLoss (A B t π : ℝ) : ℝ := if t < π then findLoss A π else clearLoss B π

theorem thr_rule_best {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t π : ℝ) :
    ruleLoss A B (discThr A B) π ≤ ruleLoss A B t π := by
  unfold ruleLoss
  by_cases h1 : discThr A B < π
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact ((find_better_iff hA hB).2 h1).le
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact not_lt.1 fun hlt => h1 ((find_better_iff hA hB).1 hlt)
    · exact le_rfl

theorem discThr_strictMono {A A' B : ℝ} (hA : 0 < A) (hB : 0 < B) (h : A < A') : discThr A B < discThr A' B := by
  unfold discThr
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right h hB]

theorem discThr_self {A : ℝ} (hA : 0 < A) : discThr A A = 1 / 2 := by
  unfold discThr
  field_simp
  ring

theorem single_standard_worse {A₁ A₂ B : ℝ} (hA₁ : 0 < A₁) (hB : 0 < B) (h : A₁ < A₂) (t : ℝ) :
    ∃ π, ruleLoss A₁ B (discThr A₁ B) π < ruleLoss A₁ B t π ∨
      ruleLoss A₂ B (discThr A₂ B) π < ruleLoss A₂ B t π := by
  have hA₂ : 0 < A₂ := by linarith
  have h12 := discThr_strictMono hA₁ hB h
  unfold ruleLoss
  rcases lt_or_ge t (discThr A₂ B) with ht | ht
  · refine ⟨(t + discThr A₂ B) / 2, Or.inr ?_⟩
    have c1 : ¬ discThr A₂ B < (t + discThr A₂ B) / 2 := by linarith
    have c2 : t < (t + discThr A₂ B) / 2 := by linarith
    simp only [c1, c2, ↓reduceIte]
    exact not_le.1 fun hle => by linarith [(find_le_iff hA₂ hB).1 hle]
  · refine ⟨(discThr A₁ B + discThr A₂ B) / 2, Or.inl ?_⟩
    have c1 : discThr A₁ B < (discThr A₁ B + discThr A₂ B) / 2 := by linarith
    have c2 : ¬ t < (discThr A₁ B + discThr A₂ B) / 2 := by linarith
    simp only [c1, c2, ↓reduceIte]
    exact (find_better_iff hA₁ hB).2 (by linarith)

variable {W : World} {C : Contract W}

theorem graded_tOf {E₁ E₂ : Type} [DecidableEq E₁] [DecidableEq E₂] (T₁ : Evidence.CivilTrial C E₁)
    (T₂ : Evidence.CivilTrial C E₂) (hD : C.chance T₁.defendant = C.chance T₂.defendant)
    (hCl : C.chance T₁.claimant = C.chance T₂.claimant) (hL : T₁.lossC = T₂.lossC) (hlt : T₁.lossD < T₂.lossD) :
    T₁.tOf id < T₂.tOf id := by
  rw [T₁.tOf_id_eq, T₂.tOf_id_eq, hD, hCl, hL]
  have hd := C.chance_pos T₂.defendant
  have hc := C.chance_pos T₂.claimant
  exact discThr_strictMono (mul_pos hd T₁.lossD_pos) (mul_pos hc T₂.lossC_pos)
    (mul_lt_mul_of_pos_left hlt hd)

def qLoss (e δ L k : ℝ) : ℝ := (e - δ) * L + k

theorem indirect_better_iff (e δ θ L k k' : ℝ) :
    qLoss e (θ * δ) L k' < qLoss e δ L k ↔ (1 - θ) * δ * L < k - k' := by
  have hd : qLoss e δ L k - qLoss e (θ * δ) L k' = (k - k') - (1 - θ) * δ * L := by
    unfold qLoss
    ring
  constructor <;> intro h <;> linarith

end Discipline

section Special

theorem school_led_fails {α v c c₀ : ℝ} (h : c₀ < c - α * v) (m : ℝ) : m < c - α * v ∨ c₀ < m := by
  by_contra hn
  push Not at hn
  linarith [hn.1, hn.2]

theorem school_bears_cost {α v c : ℝ} (hlo : α * v < c) (hhi : c < v) : α * v - c < 0 ∧ 0 < v - c :=
  Regulation.office_omits hlo hhi

end Special

namespace Models

open ThreeActors.Courts3

theorem freedom_model : BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧
    (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : (1 / 4 : ℝ) + 1 / 3 * (1 - 1 / 4) = 1 / 2 := by norm_num
  refine ⟨court_badMinority _ _ _ _ _ _ _, ?_⟩
  refine academicFreedom_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 1 / 4) (β := 1 / 3)
    (by norm_num) (by norm_num) (fun b hb => by rw [e1]; exact hr b hb) ?_
  rw [RD_burden, RD_stake]
  norm_num

theorem cause_model : (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : causeErr 0 (1 / 2) 1 = 1 / 2 := by norm_num [causeErr]
  have e2 : causeErr 0 (1 / 2) (1 / 2) = 1 / 4 := by norm_num [causeErr]
  refine independent_cause_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e₀ := 0) (β := 1 / 2)
    (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (fun b hb => by rw [e1, e2]; exact hr b hb) ?_
  rw [RD_burden, RD_stake]
  norm_num

open Worlds.Small

noncomputable def vpW (l : Bool) (_ : S) (b : B) : ℝ := if b = 0 ∧ l = true then 1 else 0

def vpFree (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ b ≠ 0

noncomputable abbrev vpM : Contract world := mk Bool Set.univ vpW vpFree

noncomputable def vpD : Disapproval vpM where
  felt l s c := vpW l s c - (if l = true ∧ c = 2 then 1 else 0)
  disapproval l _ c := if l = true ∧ c = 2 then 1 else 0
  disapproval_nonneg l _ c := by split_ifs <;> norm_num
  welfare_eq l s c := by show vpW l s c = _; ring

theorem vp_only : vpD.Only false true 0 := by
  intro s c hc
  show (vpW false s c - (if false = true ∧ c = 2 then 1 else 0)) -
      (vpW true s c - (if true = true ∧ c = 2 then 1 else 0)) ≤
    (if true = true ∧ c = 2 then 1 else 0) - (if false = true ∧ c = 2 then 1 else 0)
  by_cases h2 : c = 2 <;> simp [vpW, hc, h2]

theorem vp_interested : Speech.InterestedCensor vpM false true 1 0 where
  censor_actor := by decide
  never_worse s := by show vpW false s 0 ≤ vpW true s 0; simp [vpW]
  bad_suppresses s _ := by show vpW false s 0 < vpW true s 0; simp [vpW]

theorem vp_holderCost : Speech.HolderCost vpM false true 0 1 (fun _ => False) 1 where
  holder_actor := by decide
  never_gains s := by show vpW false s 0 ≤ vpW true s 0; simp [vpW]
  bad_cost s _ := by show vpW false s 0 + 1 ≤ vpW true s 0; simp [vpW]
  err_cost _ h := h.elim

theorem vp_badMinority : BadMinority vpM := badMinority_mk

theorem vp_superior : vpM.Superior true false := viewpoint_superior vpD vp_interested vp_only

theorem vp_not_justified : ¬ vpM.Justified false :=
  viewpoint_not_justified vpD (Set.mem_univ _) vp_interested vp_only

theorem vp_cur : ¬ vpM.free false 0 () := by
  show ¬ vpFree false 0 ()
  simp [vpFree]

theorem vp_not_weighed : ¬ vpM.WeighedFreedom (fun _ _ => True) (fun _ _ _ => true) false :=
  viewpoint_not_weighed (C := vpM) (compt := fun _ _ => True) (lift := fun _ _ _ => true) (l := false) (b := 0)
    (x := ()) (k := 1) (err := fun _ => False) (v := 1) vpD vp_cur (Set.mem_univ _) vp_holderCost one_pos vp_only

noncomputable def hrW (l : Bool) (_ : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then 1 else if b = 2 then -3 else 0) else 0

noncomputable abbrev hrM : Contract world := mk Bool Set.univ hrW vpFree

theorem harassment_restriction : BadMinority hrM ∧ hrM.Justified false ∧ ¬ hrM.free false 0 () := by
  refine ⟨badMinority_mk, ⟨Set.mem_univ _, fun l' _ => ?_⟩, by show ¬ vpFree false 0 (); simp [vpFree]⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨id, chooser_id, by simp [V, hrW]⟩

theorem carmichael_example : payNo 1 10 (1 / 2) 1 3 < payNo 1 10 (1 / 2) 1 1 ∧ payTen 1 1 < payTen 1 3 := by
  refine ⟨carmichael_noTenure le_rfl (by norm_num) (by norm_num), carmichael_tenure one_pos (by norm_num)⟩

theorem threshold_example : discThr 1 1 = 1 / 2 ∧ discThr 3 1 = 3 / 4 ∧ discThr (1 / 3) 1 = 1 / 4 := by
  refine ⟨discThr_self one_pos, ?_, ?_⟩ <;> norm_num [discThr]

theorem questioning_example : qLoss (1 / 2) (1 / 2 * (1 / 4)) 4 (1 / 4) < qLoss (1 / 2) (1 / 4) 4 1 ∧
    ¬ qLoss (1 / 2) (1 / 2 * (1 / 4)) 8 (1 / 4) < qLoss (1 / 2) (1 / 4) 8 1 := by
  norm_num [qLoss]

theorem school_example (m : ℝ) : m < 5 - 1 * 1 ∨ 2 < m := school_led_fails (by norm_num) m

end Models

@[deprecated (since := "2026-12-11")] alias expWelfare_le_of_only := Disapproval.expWelfare_le_of_only
@[deprecated (since := "2026-12-11")] alias directHarmOnly_of_only := Speech.directHarmOnly_of_only

end Lex.EducationII
