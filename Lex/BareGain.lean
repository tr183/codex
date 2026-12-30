import Lex.BareTransfersForms
import Lex.BareTransfersConst
import Lex.BareTransfersCivil
import Lex.BareTransfersMarket
import Lex.BareTransfersTax
import Lex.BareTransfersIntl
import Lex.BareAccounts
import Lex.APGAssoc
import Lex.MarketGaps
import Lex.GroupLiftMarkets

namespace Lex.BareGain

open Finset Lex.Contract Lex.BareTransfers

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem rejected {D : C.State → ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ s, D s ≤ total C G l' s - total C G l s)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ D s) (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < D s) :
    ¬ C.Justified l :=
  not_justified_of_redistribution hP hout (fun s => (hc s).trans (hD s)) (hgt.imp fun s h => h.trans_le (hD s))

theorem rejected_cover {D : C.State → ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ s, D s ≤ total C G l' s - total C G l s)
    (hc : ∀ s, (lam - 1) * lossOf C G l l' s ≤ D s) (hgt : ∃ s, (lam - 1) * lossOf C G l l' s < D s) :
    ¬ C.Justified l := by
  have h := fun s => gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  exact not_justified_of_repaid hP hout (fun s => by linarith [h s, hc s, hD s])
    (hgt.imp fun s hs => by linarith [h s, hD s])

theorem rejected_mean {d : ℝ} (hP : Repaid C G lam l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hD : d ≤ ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s))
    (hc : (lam - 1) * ∑ s ∈ C.states, C.prob s * lossOf C G l l' s < d) : ¬ C.Justified l := by
  refine not_justified_of_repaid_mean hP hout ?_
  have e : ∑ s ∈ C.states, C.prob s * (total C G l' s - total C G l s) =
      ∑ s ∈ C.states, C.prob s * gainOf C G l l' s - ∑ s ∈ C.states, C.prob s * lossOf C G l l' s := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [← gainOf_sub_lossOf]; ring
  have e' : ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s) = lam * ∑ s ∈ C.states, C.prob s * lossOf C G l l' s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e']; linarith

theorem rejected_bound {D L : C.State → ℝ} (hP : Repaid C G lam l l') (hlam : 0 ≤ lam - 1)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ s, D s ≤ total C G l' s - total C G l s)
    (hL : ∀ s, lossOf C G l l' s ≤ L s) (hc : ∀ s, (lam - 1) * L s ≤ D s) (hgt : ∃ s, (lam - 1) * L s < D s) :
    ¬ C.Justified l :=
  have h := fun s => mul_le_mul_of_nonneg_left (hL s) hlam
  rejected_cover hP hout hD (fun s => (h s).trans (hc s)) (hgt.imp fun s hs => (h s).trans_lt hs)

theorem rejected_const [Nonempty C.State] {d L : ℝ} (hP : Repaid C G lam l l')
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ s, d ≤ total C G l' s - total C G l s)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : max (lam - 1) 0 * L < d) : ¬ C.Justified l :=
  have h := fun s => (mul_le_mul_of_nonneg_left (hL s) (le_max_right (lam - 1) 0)).trans_lt hc
  rejected hP hout hD (fun s => (h s).le) ⟨Classical.arbitrary _, h _⟩

theorem rejected_one [Nonempty C.State] {d : ℝ} (hP : Repaid C G 1 l l')
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ s, d ≤ total C G l' s - total C G l s)
    (hc : 0 < d) : ¬ C.Justified l :=
  rejected hP hout hD (fun s => by simpa using hc.le) ⟨Classical.arbitrary _, by simpa using hc⟩

macro "cover" : tactic => `(tactic| first
  | assumption
  | linarith
  | (simp only [Migrate.AxiomsW.CoverW] at *; first | assumption | linarith)
  | (rw [max_eq_left (by linarith)]; first | assumption | linarith | nlinarith))

example : ¬ (BareTransfers.Models.cThree 2).Justified (some false) := by
  have : Nonempty (BareTransfers.Models.cThree 2).State := ⟨(0 : Fin 3)⟩
  refine rejected_const (G := {0, 1}) (l' := some true) (lam := 2) (d := 3 / 2) (L := 1 / 2) ?_
    (fun s b hb => ?_) (fun s => ?_) (fun s => (BareTransfers.Models.loss_three 2 s).le) (by norm_num)
  · refine (BareTransfers.Models.pair_without_premise (by norm_num) (by norm_num)).1.repaid (by norm_num) fun s => ?_
    rw [BareTransfers.Models.gain_three, BareTransfers.Models.loss_three]; norm_num
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [BareTransfers.Models.wThree, BareTransfers.Models.wTwo]
  · unfold total
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num [BareTransfers.Models.wThree, BareTransfers.Models.wTwo]

theorem Alloc.not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {goX :
    C.State → ι → Prop} {lX lE : C.Law} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (goX s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i)
    (v s i) - ∑ i ∈ I, gated (goX s i) (v s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s
    i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i)) : ¬C.Justified lX :=
  rejected hP hout hD hc hgt

theorem Antitrust.blocking_not_justified
    {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State] {G : Finset W.Being} {lBlock lMerge : C.Law} {x y M : ℝ} (hP
    : Repaid C G lam lBlock lMerge) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), y - x ≤ C.total G lMerge s - C.total G lBlock
    s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lBlock s b ≤ C.welfare lMerge s b) (hM : ∀ (s : C.State), C.lossOf G
    lBlock lMerge s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬C.Justified lBlock :=
  rejected_const hP hout hD hM (by cover)

theorem Antitrust.cartel_fine_required
    {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State] {G : Finset W.Being} {lVoid lFine : C.Law} {a b c QM QE E M
    : ℝ} (hP : Repaid C G lam lVoid lFine) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), ((a - c) * QE - b * QE ^ 2 / 2 - E) -
    ((a - c) * QM - b * QM ^ 2 / 2) ≤ C.total G lFine s - C.total G lVoid s) (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare
    lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b) (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hM : ∀ (s : C.State),
    C.lossOf G lVoid lFine s ≤ M) (hcov : (lam - 1) * M < (a - c) ^ 2 / (8 * b) - E) : ¬C.Justified lVoid :=
  rejected_const hP hout hD hM <| by
    rw [max_eq_left (by linarith)]
    have h1 : QM = (a - c) / (2 * b) := by field_simp; linarith
    have h2 : QE = (a - c) / b := by field_simp; linarith
    have h3 : (a - c) * QE - b * QE ^ 2 / 2 - E - ((a - c) * QM - b * QM ^ 2 / 2) = (a - c) ^ 2 / (8 * b) - E := by
      rw [h1, h2]; field_simp; ring
    linarith

theorem Antitrust.separation_not_justified
    {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State] {G : Finset W.Being} {lSep lInt : C.Law} {πS πI M : ℝ} (hP :
    Repaid C G lam lSep lInt) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), πI - πS ≤ C.total G lInt s - C.total G lSep s) (hout
    : ∀ (s : C.State), ∀ b ∉ G, C.welfare lSep s b ≤ C.welfare lInt s b) (hM : ∀ (s : C.State), C.lossOf G lSep lInt s ≤
    M) (hcov : (lam - 1) * M < πI - πS) : ¬C.Justified lSep :=
  rejected_const hP hout hD hM (by cover)

theorem Antitrust.subsidy_race_not_justified
    {W : World} {C : Contract W} {lam : ℝ} [Nonempty C.State] {G : Finset W.Being} {lRace lDisc : C.Law} {x B μ M : ℝ} (hP
    : Repaid C G lam lRace lDisc) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), (x + B) - (x + B / (1 + μ)) ≤ C.total G lDisc s
    - C.total G lRace s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lRace s b ≤ C.welfare lDisc s b) (hM : ∀ (s :
    C.State), C.lossOf G lRace lDisc s ≤ M) (hcov : (lam - 1) * M < B - B / (1 + μ)) : ¬C.Justified lRace :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.duty_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lN lD : C.Law} {g V e x0 lam M : ℝ} (hP : Repaid
    C G lam lD lN) (hD : ∀ (s : C.State), x0 - (x0 + (min V e - g)) ≤ C.total G lN s - C.total G lD s) (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lN s b) (hM : ∀ (s : C.State), C.lossOf G lD lN s ≤ M) (hcov : max
    (lam - 1) 0 * M < g - min V e) : ¬C.Justified lD :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.forcedAdmission_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lA lE : C.Law} {v c n x0 lam M : ℝ} (hP : Repaid
    C G lam lA lE) (hD : ∀ (s : C.State), x0 - (x0 + Associations.entrySurplus v c n) ≤ C.total G lE s - C.total G lA s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lE s b) (hM : ∀ (s : C.State), C.lossOf G lA lE s ≤ M)
    (hcov : max (lam - 1) 0 * M < -Associations.entrySurplus v c n) : ¬C.Justified lA :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.noDuty_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lN lD : C.Law} {g V e x0 lam M : ℝ} (hP : Repaid
    C G lam lN lD) (hD : ∀ (s : C.State), (x0 + (min V e - g)) - x0 ≤ C.total G lD s - C.total G lN s) (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lD s b) (hM : ∀ (s : C.State), C.lossOf G lN lD s ≤ M) (hcov : max
    (lam - 1) 0 * M < min V e - g) : ¬C.Justified lN :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.noReview_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lD lR : C.Law} {q r L e h x0 lam M : ℝ} (hP :
    Repaid C G lam lD lR) (hD : ∀ (s : C.State), (x0 - Courts.withReview q r L e h) - (x0 - Courts.noReview q L e) ≤
    C.total G lR s - C.total G lD s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lR s b) (hM : ∀ (s :
    C.State), C.lossOf G lD lR s ≤ M) (hcov : max (lam - 1) 0 * M < q * r * min L e - h) : ¬C.Justified lD :=
  rejected_const hP hout hD hM (by unfold Courts.withReview Courts.noReview; linarith)

theorem Associations.nonuniform_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lQ lC : C.Law} {Δ x0 lam M : ℝ} (hP : Repaid C G
    lam lQ lC) (hD : ∀ (s : C.State), x0 - (x0 + Δ) ≤ C.total G lC s - C.total G lQ s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lQ s b ≤ C.welfare lC s b) (hM : ∀ (s : C.State), C.lossOf G lQ lC s ≤ M) (hcov : max (lam - 1) 0 * M < -Δ)
    : ¬C.Justified lQ :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.review_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lD lR : C.Law} {q r L e h x0 lam M : ℝ} (hP :
    Repaid C G lam lR lD) (hD : ∀ (s : C.State), (x0 - Courts.noReview q L e) - (x0 - Courts.withReview q r L e h) ≤
    C.total G lD s - C.total G lR s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lR s b ≤ C.welfare lD s b) (hM : ∀ (s :
    C.State), C.lossOf G lR lD s ≤ M) (hcov : max (lam - 1) 0 * M < h - q * r * min L e) : ¬C.Justified lR :=
  rejected_const hP hout hD hM (by unfold Courts.withReview Courts.noReview; linarith)

theorem Associations.summaryExpulsion_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lS lH : C.Law} {e₀ e₁ V h x0 lam M : ℝ} (hP :
    Repaid C G lam lS lH) (hD : ∀ (s : C.State), (x0 - (e₁ * V + h)) - (x0 - e₀ * V) ≤ C.total G lH s - C.total G lS s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lH s b) (hM : ∀ (s : C.State), C.lossOf G lS lH s ≤ M)
    (hcov : max (lam - 1) 0 * M < (e₀ - e₁) * V - h) : ¬C.Justified lS :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.unfairTerms_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lX lD : C.Law} {d x0 lam M : ℝ} (hP : Repaid C G
    lam lX lD) (hD : ∀ (s : C.State), x0 - (x0 - d) ≤ C.total G lD s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lX s b ≤ C.welfare lD s b) (hM : ∀ (s : C.State), C.lossOf G lX lD s ≤ M) (hcov : max (lam - 1) 0 * M < d) :
    ¬C.Justified lX :=
  rejected_const hP hout hD hM (by cover)

theorem Associations.vetoByStake_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lV lC : C.Law} {E k x0 lam M : ℝ} (hP : Repaid C
    G lam lV lC) (hD : ∀ (s : C.State), (x0 + (E - k)) - x0 ≤ C.total G lC s - C.total G lV s) (hout : ∀ (s : C.State), ∀
    b ∉ G, C.welfare lV s b ≤ C.welfare lC s b) (hM : ∀ (s : C.State), C.lossOf G lV lC s ≤ M) (hcov : max (lam - 1) 0 * M
    < E - k) : ¬C.Justified lV :=
  rejected_const hP hout hD hM (by cover)

theorem CommercialFinance.hiddenLien_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lS lN : C.Law} {κ L : C.State → ℝ} (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lN s b) (hD : ∀ (s : C.State), κ s ≤ C.total G lN s - C.total G lS s)
    (hP : Repaid C G lam lS lN) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lS lN s ≤ L s) (hcov : ∀ (s : C.State),
    (lam - 1) * L s ≤ κ s) (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬C.Justified lS :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CommercialFinance.uptier_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lD lA : C.Law} {κ L : C.State → ℝ} (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lA s b) (hD : ∀ (s : C.State), κ s ≤ C.total G lA s - C.total G lD s)
    (hP : Repaid C G lam lD lA) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lD lA s ≤ L s) (hcov : ∀ (s : C.State),
    (lam - 1) * L s ≤ κ s) (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬C.Justified lD :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.capitalRule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lam : ℝ} {L :
    C.State → ℝ} {lK lS : C.Law} {d : C.State → ι → ℝ} {slack : C.State → ℝ} {K : ℝ} (hD : ∀ (s : C.State),
    Migrate.ReachA.allocGain I v (fun s i ↦ d s i ≤ slack s - K) (fun s i ↦ d s i ≤ slack s) s ≤ C.total G lS s - C.total
    G lK s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lS s b) (hP : Repaid C G lam lK lS) (hlam : 1 ≤
    lam) (hL : ∀ (s : C.State), C.lossOf G lK lS s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤
    Migrate.ReachA.allocGain I v (fun s i ↦ d s i ≤ slack s - K) (fun s i ↦ d s i ≤ slack s) s) (hstr : ∃ s, (lam - 1) * L
    s < Migrate.ReachA.allocGain I v (fun s i ↦ d s i ≤ slack s - K) (fun s i ↦ d s i ≤ slack s) s) : ¬C.Justified lK :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.codeterminationBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {L : C.State → ℝ} {passes : C.State → ι → Prop} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v (fun _ _
    ↦ False) passes s ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE
    s b) (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s) (hcov : ∀ (s :
    C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) passes s) (hstr : ∃ s, (lam - 1) * L s <
    Migrate.ReachA.allocGain I v (fun _ _ ↦ False) passes s) : ¬C.Justified lX :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.codeterminationMandate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {L : C.State → ℝ} {passes : C.State → ι → Prop} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v (fun _ _
    ↦ True) passes s ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE
    s b) (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s) (hcov : ∀ (s :
    C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ True) passes s) (hstr : ∃ s, (lam - 1) * L s <
    Migrate.ReachA.allocGain I v (fun _ _ ↦ True) passes s) : ¬C.Justified lX :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.investorOnly_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {L : C.State → ℝ} {cheaper : C.State → ι → Prop} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v (fun _
    _ ↦ False) cheaper s ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare
    lE s b) (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s) (hcov : ∀ (s :
    C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) cheaper s) (hstr : ∃ s, (lam - 1) * L s <
    Migrate.ReachA.allocGain I v (fun _ _ ↦ False) cheaper s) : ¬C.Justified lX :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.majorityFundamental_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {L : C.State → ℝ} {lM lU :
    C.Law} {g : C.State → ι → ℝ} {maj : C.State → ι → Prop} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I g maj (fun s
    i ↦ 0 < g s i) s ≤ C.total G lU s - C.total G lM s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lU
    s b) (hP : Repaid C G lam lM lU) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lM lU s ≤ L s) (hcov : ∀ (s :
    C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I g maj (fun s i ↦ 0 < g s i) s) (hstr : ∃ s, (lam - 1) * L s <
    Migrate.ReachA.allocGain I g maj (fun s i ↦ 0 < g s i) s) : ¬C.Justified lM :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.noAvoidance_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lam : ℝ} {L :
    C.State → ℝ} {lN lS : C.Law} {t val assets debt : C.State → ι → ℝ} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v
    (fun _ _ ↦ True) (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s ≤ C.total G lS s - C.total
    G lN s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lS s b) (hP : Repaid C G lam lN lS) (hlam : 1 ≤
    lam) (hL : ∀ (s : C.State), C.lossOf G lN lS s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤
    Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i))
    s) (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ ¬(val s i < t s i ∧ assets
    s i - t s i + val s i < debt s i)) s) : ¬C.Justified lN :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.noTest_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lam : ℝ} {L :
    C.State → ℝ} {lN lS : C.Law} {d : C.State → ι → ℝ} {slack : C.State → ℝ} (hD : ∀ (s : C.State),
    Migrate.ReachA.allocGain I v (fun _ _ ↦ True) (fun s i ↦ d s i ≤ slack s) s ≤ C.total G lS s - C.total G lN s) (hout :
    ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lS s b) (hP : Repaid C G lam lN lS) (hlam : 1 ≤ lam) (hL : ∀ (s
    : C.State), C.lossOf G lN lS s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _
    ↦ True) (fun s i ↦ d s i ≤ slack s) s) (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ True)
    (fun s i ↦ d s i ≤ slack s) s) : ¬C.Justified lN :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.nonprofitBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {L : C.State → ℝ} {unver : C.State → ι → Prop} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v (fun _ _
    ↦ False) unver s ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE
    s b) (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s) (hcov : ∀ (s :
    C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ False) unver s) (hstr : ∃ s, (lam - 1) * L s <
    Migrate.ReachA.allocGain I v (fun _ _ ↦ False) unver s) : ¬C.Justified lX :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.nonprofitMandate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {L : C.State → ℝ} {unver : C.State → ι → Prop} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v (fun _ _
    ↦ True) unver s ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s
    b) (hP : Repaid C G lam lX lE) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lX lE s ≤ L s) (hcov : ∀ (s :
    C.State), (lam - 1) * L s ≤ Migrate.ReachA.allocGain I v (fun _ _ ↦ True) unver s) (hstr : ∃ s, (lam - 1) * L s <
    Migrate.ReachA.allocGain I v (fun _ _ ↦ True) unver s) : ¬C.Justified lX :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsII.overAvoidance_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {lam : ℝ} {L :
    C.State → ℝ} {lK lS : C.Law} {t val assets debt : C.State → ι → ℝ} (hD : ∀ (s : C.State), Migrate.ReachA.allocGain I v
    (fun _ _ ↦ False) (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) s ≤ C.total G lS s -
    C.total G lK s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤ C.welfare lS s b) (hP : Repaid C G lam lK lS)
    (hlam : 1 ≤ lam) (hL : ∀ (s : C.State), C.lossOf G lK lS s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤
    Migrate.ReachA.allocGain I v (fun _ _ ↦ False) (fun s i ↦ ¬(val s i < t s i ∧ assets s i - t s i + val s i < debt s
    i)) s) (hstr : ∃ s, (lam - 1) * L s < Migrate.ReachA.allocGain I v (fun _ _ ↦ False) (fun s i ↦ ¬(val s i < t s i ∧
    assets s i - t s i + val s i < debt s i)) s) : ¬C.Justified lK :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem CorporationsIII.anyHolder_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {go ok : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
    - ∑ i ∈ I, gated (go s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i
    ∈ I, gated (go s i) (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem CorporationsIII.boardAlways_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {go ok : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
    - ∑ i ∈ I, gated (go s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i
    ∈ I, gated (go s i) (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem CorporationsIII.deferConflicted_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {go : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s
    i) - ∑ i ∈ I, gated (go s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i)
    - ∑ i ∈ I, gated (go s i) (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem CorporationsIII.freezeoutBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {ok : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (False) (v
    s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP :
    Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i
    ∈ I, gated False (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I,
    gated False (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem CorporationsIII.managerReincorporation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {go : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s
    i) - ∑ i ∈ I, gated (go s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i)
    - ∑ i ∈ I, gated (go s i) (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem CorporationsIII.outcomeLiability_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {go : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (0 < v s i) (v s
    i) - ∑ i ∈ I, gated (go s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (0 < v s i) (v s i)
    - ∑ i ∈ I, gated (go s i) (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem CorporationsIII.payCap_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ}
    {lam : ℝ} {go ok : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (go s
    i) (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b)
    (hP : Repaid C G lam lX lE) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
    - ∑ i ∈ I, gated (go s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i
    ∈ I, gated (go s i) (v s i)) : ¬C.Justified lX :=
  rejected_cover hP hout hD hcov hgt

theorem Cyberspace.dst_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law} {σ lam M : ℝ} (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lP s b) (hD : ∀ (s : C.State), σ - 0 ≤ C.total G lP s - C.total G lD
    s) (hP : Repaid C G lam lD lP) (hM : ∀ (s : C.State), C.lossOf G lD lP s ≤ M) (hcov : max (lam - 1) 0 * M < σ) :
    ¬C.Justified lD :=
  rejected_const hP hout hD hM (by cover)

theorem Cyberspace.standard_beats_liability
    {W : World} {C : Contract W} [Nonempty C.State] {X : Type*} {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being} {lL
    lS : C.Law} {lam M : ℝ} (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lS s b) (hD : ∀ (s : C.State),
    (Torts.socialCost c π H xA) - (Torts.socialCost c π H xs) ≤ C.total G lS s - C.total G lL s) (hP : Repaid C G lam lL
    lS) (hM : ∀ (s : C.State), C.lossOf G lL lS s ≤ M) (hcov : max (lam - 1) 0 * M < Torts.socialCost c π H xA -
    Torts.socialCost c π H xs) : ¬C.Justified lL :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.atWill_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lA lP : C.Law} {β g k D x0 : ℝ} (hP
    : Repaid C G lam lA lP) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)) -
    (x0 + Employment.gainAt β g k 0) ≤ C.total G lP s - C.total G lA s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lA s b
    ≤ C.welfare lP s b) (hM : ∀ (s : C.State), C.lossOf G lA lP s ≤ M) (hcov : (lam - 1) * M < x0 + (Employment.gainAt β g
    k ((1 - β) * g) - D) - (x0 + Employment.gainAt β g k 0)) : ¬C.Justified lA :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.cartel_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lU lB : C.Law} {a c p LU Lstar : ℝ}
    (hP : Repaid C G lam lU lB) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), ((p - a) * Lstar - c * Lstar ^ 2 / 2) - ((p - a) *
    LU - c * LU ^ 2 / 2) ≤ C.total G lB s - C.total G lU s) (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lU s x ≤ C.welfare
    lB s x) (hM : ∀ (s : C.State), C.lossOf G lU lB s ≤ M) (hcov : (lam - 1) * M < (p - a) * Lstar - c * Lstar ^ 2 / 2 -
    ((p - a) * LU - c * LU ^ 2 / 2)) : ¬C.Justified lU :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.groupRule_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lG lI : C.Law} {ι : Type*} {I :
    Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (hP : Repaid C G lam lG lI) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State),
    (x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - (x0 + matchSurplus I θ c d) ≤ C.total G lI s - C.total G lG s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lG s b ≤ C.welfare lI s b) (hM : ∀ (s : C.State), C.lossOf G lG lI s ≤ M)
    (hcov : (lam - 1) * M < (matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c d) : ¬C.Justified lG :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.minimumWage_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lF lW : C.Law} {a b c p Ls Ld : ℝ}
    (hP : Repaid C G lam lW lF) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), ((p - a) * Ls - (b + c) * Ls ^ 2 / 2) - ((p - a) *
    Ld - (b + c) * Ld ^ 2 / 2) ≤ C.total G lF s - C.total G lW s) (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lW s x ≤
    C.welfare lF s x) (hM : ∀ (s : C.State), C.lossOf G lW lF s ≤ M) (hcov : (lam - 1) * M < (p - a) * Ls - (b + c) * Ls ^
    2 / 2 - ((p - a) * Ld - (b + c) * Ld ^ 2 / 2)) : ¬C.Justified lW :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.monopsony_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lM lW : C.Law} {a b p Lm LM : ℝ} (hP
    : Repaid C G lam lM lW) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), ((p - a) * Lm - b * Lm ^ 2 / 2) - ((p - a) * LM - b *
    LM ^ 2 / 2) ≤ C.total G lW s - C.total G lM s) (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lM s x ≤ C.welfare lW s x)
    (hM : ∀ (s : C.State), C.lossOf G lM lW s ≤ M) (hcov : (lam - 1) * M < (p - a) * Lm - b * Lm ^ 2 / 2 - ((p - a) * LM -
    b * LM ^ 2 / 2)) : ¬C.Justified lM :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.noRepayment_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lN lR : C.Law} {a t x0 : ℝ} (hP :
    Repaid C G lam lN lR) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), (x0 + (a - t)) - x0 ≤ C.total G lR s - C.total G lN s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lR s b) (hM : ∀ (s : C.State), C.lossOf G lN lR s ≤ M)
    (hcov : (lam - 1) * M < a - t) : ¬C.Justified lN :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.nondisclosure_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lN lD : C.Law} {X : Type*} {cs π : X
    → ℝ} {H x0 : ℝ} {x xs : X} (hP : Repaid C G lam lN lD) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), (x0 - (cs xs + π xs *
    H)) - (x0 - (cs x + π x * H)) ≤ C.total G lD s - C.total G lN s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤
    C.welfare lD s b) (hM : ∀ (s : C.State), C.lossOf G lN lD s ≤ M) (hcov : (lam - 1) * M < cs x + π x * H - (cs xs + π
    xs * H)) : ¬C.Justified lN :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.protection_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lA lP : C.Law} {β g k D x0 : ℝ} (hP
    : Repaid C G lam lP lA) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), (x0 + Employment.gainAt β g k 0) - (x0 +
    (Employment.gainAt β g k ((1 - β) * g) - D)) ≤ C.total G lA s - C.total G lP s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lP s b ≤ C.welfare lA s b) (hM : ∀ (s : C.State), C.lossOf G lP lA s ≤ M) (hcov : (lam - 1) * M < x0 +
    Employment.gainAt β g k 0 - (x0 + (Employment.gainAt β g k ((1 - β) * g) - D))) : ¬C.Justified lP :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.standard_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lS lD : C.Law} {X : Type*} {ι :
    Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X} (hP : Repaid C G lam lS lD) (hlam : 1 ≤
    lam) (hD : ∀ (s : C.State), (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)) - (x0 - ∑ i ∈ E, (cs i xbar + π i xbar *
    H)) ≤ C.total G lD s - C.total G lS s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lD s b) (hM : ∀
    (s : C.State), C.lossOf G lS lD s ≤ M) (hcov : (lam - 1) * M < ∑ i ∈ E, (cs i xbar + π i xbar * H) - ∑ i ∈ E, (cs i
    (xo i) + π i (xo i) * H)) : ¬C.Justified lS :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.unionBan_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam M : ℝ} [Nonempty C.State] {lB lU : C.Law} {a b p Lw LM : ℝ} (hP
    : Repaid C G lam lB lU) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), ((p - a) * Lw - b * Lw ^ 2 / 2) - ((p - a) * LM - b *
    LM ^ 2 / 2) ≤ C.total G lU s - C.total G lB s) (hout : ∀ (s : C.State), ∀ x ∉ G, C.welfare lB s x ≤ C.welfare lU s x)
    (hM : ∀ (s : C.State), C.lossOf G lB lU s ≤ M) (hcov : (lam - 1) * M < (p - a) * Lw - b * Lw ^ 2 / 2 - ((p - a) * LM -
    b * LM ^ 2 / 2)) : ¬C.Justified lB :=
  rejected_const hP hout hD hM (by cover)

theorem Employment.unpaid_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] {lam M : ℝ} [Nonempty C.State] {o a : W.Being} {lU lP : C.Law} {x y
    : ℝ} (hP : Repaid C {o, a} lam lU lP) (hlam : 1 ≤ lam) (hD : ∀ (s : C.State), y - x ≤ C.total {o, a} lP s - C.total
    {o, a} lU s) (hout : ∀ (s : C.State), ∀ b ∉ ({o, a} : Finset W.Being), C.welfare lU s b ≤ C.welfare lP s b) (hM : ∀ (s
    : C.State), C.lossOf {o, a} lU lP s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬C.Justified lU :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.groupTarget_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lG lI : C.Law} {ι : Type*} {κ : Type*} {I :
    Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ} (g : ι → κ) (D : κ → Bool) (hP : Repaid C G lam lG lI) (hD : ∀ (s : C.State),
    (x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - (x0 + matchSurplus I θ c fun i ↦ D (g i)) ≤ C.total G lI s -
    C.total G lG s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lG s b ≤ C.welfare lI s b) (hM : ∀ (s : C.State), C.lossOf
    G lG lI s ≤ M) (hcov : max (lam - 1) 0 * M < (matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c fun i
    ↦ D (g i)) : ¬C.Justified lG :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.kindAccommodation_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lK lR : C.Law} {ι : Type*} {I : Finset ι} {gain
    cost : ι → ℝ} {x0 lam M : ℝ} (kindOf : ι → Kind) (D : Kind → Bool) (hP : Repaid C G lam lK lR) (hD : ∀ (s : C.State),
    (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)) - (x0 + matchSurplus I (fun i ↦
    gain i - cost i) 0 fun i ↦ D (kindOf i)) ≤ C.total G lR s - C.total G lK s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lK s b ≤ C.welfare lR s b) (hM : ∀ (s : C.State), C.lossOf G lK lR s ≤ M) (hcov : max (lam - 1) 0 * M <
    (matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)) - matchSurplus I (fun i ↦ gain i -
    cost i) 0 fun i ↦ D (kindOf i)) : ¬C.Justified lK :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.permanentPreference_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lP lM : C.Law} {x0 Sp Sgood K lam M : ℝ} (hP :
    Repaid C G lam lP lM) (hD : ∀ (s : C.State), (x0 + Sgood - K) - (x0 + Sp) ≤ C.total G lM s - C.total G lP s) (hout : ∀
    (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) (hM : ∀ (s : C.State), C.lossOf G lP lM s ≤ M) (hcov :
    max (lam - 1) 0 * M < Sgood - K - Sp) : ¬C.Justified lP :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.proxyByGroup_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lZ lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι
    → ℝ} {c x0 lam M : ℝ} {d : ι → Bool} (hP : Repaid C G lam lZ lI) (hD : ∀ (s : C.State), (x0 + matchSurplus I θ c fun i
    ↦ decide (c ≤ θ i)) - (x0 + matchSurplus I θ c d) ≤ C.total G lI s - C.total G lZ s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lZ s b ≤ C.welfare lI s b) (hM : ∀ (s : C.State), C.lossOf G lZ lI s ≤ M) (hcov : max (lam - 1) 0 * M <
    (matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c d) : ¬C.Justified lZ :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.proxyCategory_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lP lK : C.Law} {ι : Type*} {κ : Type*} {I :
    Finset ι} {θ : ι → ℝ} {x0 lam M : ℝ} (g : ι → κ) (D : κ → Bool) (hP : Repaid C G lam lP lK) (hD : ∀ (s : C.State), (x0
    + matchSurplus I θ 0 fun i ↦ decide (0 ≤ θ i)) - (x0 + matchSurplus I θ 0 fun i ↦ D (g i)) ≤ C.total G lK s - C.total
    G lP s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lK s b) (hM : ∀ (s : C.State), C.lossOf G lP lK
    s ≤ M) (hcov : max (lam - 1) 0 * M < (matchSurplus I θ 0 fun i ↦ decide (0 ≤ θ i)) - matchSurplus I θ 0 fun i ↦ D (g
    i)) : ¬C.Justified lP :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.proxy_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lZ lA : C.Law} {ι : Type*} {I : Finset ι} {θ : ι
    → ℝ} {c x0 lam M : ℝ} {d d' : ι → Bool} (hP : Repaid C G lam lZ lA) (hD : ∀ (s : C.State), (x0 + matchSurplus I θ c
    d') - (x0 + matchSurplus I θ c d) ≤ C.total G lA s - C.total G lZ s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s
    b ≤ C.welfare lA s b) (hM : ∀ (s : C.State), C.lossOf G lZ lA s ≤ M) (hcov : max (lam - 1) 0 * M < matchSurplus I θ c
    d' - matchSurplus I θ c d) : ¬C.Justified lZ :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.stuck_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lN lM : C.Law} {x0 Sbad Sgood K lam M : ℝ} (hP :
    Repaid C G lam lN lM) (hD : ∀ (s : C.State), (x0 + Sgood - K) - (x0 + Sbad) ≤ C.total G lM s - C.total G lN s) (hout :
    ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lM s b) (hM : ∀ (s : C.State), C.lossOf G lN lM s ≤ M) (hcov :
    max (lam - 1) 0 * M < Sgood - K - Sbad) : ¬C.Justified lN :=
  rejected_const hP hout hD hM (by cover)

theorem EqualityII.unconditionalDuty_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lU lR : C.Law} {ι : Type*} {I : Finset ι} {gain
    cost : ι → ℝ} {x0 lam M : ℝ} (hP : Repaid C G lam lU lR) (hD : ∀ (s : C.State), (x0 + matchSurplus I (fun i ↦ gain i -
    cost i) 0 fun i ↦ decide (0 ≤ gain i - cost i)) - (x0 + matchSurplus I (fun i ↦ gain i - cost i) 0 fun _ ↦ true) ≤
    C.total G lR s - C.total G lU s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lR s b) (hM : ∀ (s :
    C.State), C.lossOf G lU lR s ≤ M) (hcov : max (lam - 1) 0 * M < (matchSurplus I (fun i ↦ gain i - cost i) 0 fun i ↦
    decide (0 ≤ gain i - cost i)) - matchSurplus I (fun i ↦ gain i - cost i) 0 fun _ ↦ true) : ¬C.Justified lU :=
  rejected_const hP hout hD hM (by cover)

theorem Immigration.free_entry_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {lF lC : C.Law} {N : Finset ι} {v e :
    ι → ℝ} {lam M : ℝ} (hP : Repaid C G lam lF lC) (hD : ∀ (s : C.State), (Immigration.chargeSurplus N v e) -
    (Immigration.admitSurplus N v e) ≤ C.total G lC s - C.total G lF s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b
    ≤ C.welfare lC s b) (hM : ∀ (s : C.State), C.lossOf G lF lC s ≤ M) (hcov : max (lam - 1) 0 * M <
    Immigration.chargeSurplus N v e - Immigration.admitSurplus N v e) : ¬C.Justified lF :=
  rejected_const hP hout hD hM (by cover)

theorem Immigration.quota_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {ι : Type*} {G : Finset W.Being} {lQ lC : C.Law} {N S : Finset ι} {v e
    : ι → ℝ} {lam M : ℝ} (hP : Repaid C G lam lQ lC) (hD : ∀ (s : C.State), (Immigration.chargeSurplus N v e) -
    (Immigration.admitSurplus S v e) ≤ C.total G lC s - C.total G lQ s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lQ s b
    ≤ C.welfare lC s b) (hM : ∀ (s : C.State), C.lossOf G lQ lC s ≤ M) (hcov : max (lam - 1) 0 * M <
    Immigration.chargeSurplus N v e - Immigration.admitSurplus S v e) : ¬C.Justified lQ :=
  rejected_const hP hout hD hM (by cover)

theorem Insolvency.deviation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lD lA : C.Law} {lam : ℝ} (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lD s b ≤ C.welfare lA s b) (hP : Repaid C G lam lD lA) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G
    lD lA s ≤ C.total G lA s - C.total G lD s) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lD lA s < C.total G lA s - C.total
    G lD s) : ¬C.Justified lD :=
  not_justified_of_redistribution hP hout hc hgt

theorem Insolvency.valuation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lV lM : C.Law} {lam : ℝ} (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lV s b ≤ C.welfare lM s b) (hP : Repaid C G lam lV lM) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G
    lV lM s ≤ C.total G lM s - C.total G lV s) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lV lM s < C.total G lM s - C.total
    G lV s) : ¬C.Justified lV :=
  not_justified_of_redistribution hP hout hc hgt

theorem Insurance.wager_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lW lI : C.Law} {L : C.State → ℝ} (hout : ∀ (s : C.State),
    ∀ b ∉ G, C.welfare lW s b ≤ C.welfare lI s b) (hP : Repaid C G lam lW lI) (hlam : 1 ≤ lam) (hL : ∀ (s : C.State),
    C.lossOf G lW lI s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ C.total G lI s - C.total G lW s) (hstr : ∃ s,
    (lam - 1) * L s < C.total G lI s - C.total G lW s) : ¬C.Justified lW :=
  rejected_bound hP (by linarith) hout (fun _ => le_rfl) hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem Intermediaries.blocking_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lB lN : C.Law} {x Δ e lam M : ℝ} (hP : Repaid C
    G lam lB lN) (hD : ∀ (s : C.State), (x - e) - (x - Δ) ≤ C.total G lN s - C.total G lB s) (hout : ∀ (s : C.State), ∀ b
    ∉ G, C.welfare lB s b ≤ C.welfare lN s b) (hM : ∀ (s : C.State), C.lossOf G lB lN s ≤ M) (hcov : max (lam - 1) 0 * M <
    Δ - e) : ¬C.Justified lB :=
  rejected_const hP hout hD hM (by cover)

theorem Intermediaries.immunity_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lI lN : C.Law} {x n q v H ν φ κ c lam M : ℝ} (hP
    : Repaid C G lam lI lN) (hD : ∀ (s : C.State), (x + n * Intermediaries.ntW q v H ν φ κ c) - (x + n *
    Intermediaries.immW q v H) ≤ C.total G lN s - C.total G lI s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤
    C.welfare lN s b) (hM : ∀ (s : C.State), C.lossOf G lI lN s ≤ M) (hcov : max (lam - 1) 0 * M < n * Intermediaries.ntW
    q v H ν φ κ c - n * Intermediaries.immW q v H) : ¬C.Justified lI :=
  rejected_const hP hout hD hM (by cover)

theorem Intermediaries.lottery_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law} {x mean vmax e lam M : ℝ} (hP :
    Repaid C G lam lL lA) (hD : ∀ (s : C.State), (x + (vmax - e)) - (x + mean) ≤ C.total G lA s - C.total G lL s) (hout :
    ∀ (s : C.State), ∀ b ∉ G, C.welfare lL s b ≤ C.welfare lA s b) (hM : ∀ (s : C.State), C.lossOf G lL lA s ≤ M) (hcov :
    max (lam - 1) 0 * M < vmax - e - mean) : ¬C.Justified lL :=
  rejected_const hP hout hD hM (by cover)

theorem Intermediaries.moderation_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lF lMC : C.Law} {x u L lam M : ℝ} (hP : Repaid C
    G lam lF lMC) (hD : ∀ (s : C.State), (x - u) - (x - L) ≤ C.total G lMC s - C.total G lF s) (hout : ∀ (s : C.State), ∀
    b ∉ G, C.welfare lF s b ≤ C.welfare lMC s b) (hM : ∀ (s : C.State), C.lossOf G lF lMC s ≤ M) (hcov : max (lam - 1) 0 *
    M < L - u) : ¬C.Justified lF :=
  rejected_const hP hout hD hM (by cover)

theorem Intermediaries.mustcarry_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lMC lF : C.Law} {x u L lam M : ℝ} (hP : Repaid C
    G lam lMC lF) (hD : ∀ (s : C.State), (x - L) - (x - u) ≤ C.total G lF s - C.total G lMC s) (hout : ∀ (s : C.State), ∀
    b ∉ G, C.welfare lMC s b ≤ C.welfare lF s b) (hM : ∀ (s : C.State), C.lossOf G lMC lF s ≤ M) (hcov : max (lam - 1) 0 *
    M < u - L) : ¬C.Justified lMC :=
  rejected_const hP hout hD hM (by cover)

theorem Intermediaries.nt_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lI lN : C.Law} {x n q v H ν φ κ c lam M : ℝ} (hP
    : Repaid C G lam lN lI) (hD : ∀ (s : C.State), (x + n * Intermediaries.immW q v H) - (x + n * Intermediaries.ntW q v H
    ν φ κ c) ≤ C.total G lI s - C.total G lN s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lI s b) (hM
    : ∀ (s : C.State), C.lossOf G lN lI s ≤ M) (hcov : max (lam - 1) 0 * M < n * Intermediaries.immW q v H - n *
    Intermediaries.ntW q v H ν φ κ c) : ¬C.Justified lN :=
  rejected_const hP hout hD hM (by cover)

theorem Intermediaries.priority_ban_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lBan lP : C.Law} {x n c₁ c₂ e lam M : ℝ} (hP :
    Repaid C G lam lBan lP) (hD : ∀ (s : C.State), (x - (n * Intermediaries.prioCost c₁ c₂ + e)) - (x - n *
    Intermediaries.fifoCost c₁ c₂) ≤ C.total G lP s - C.total G lBan s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lBan s
    b ≤ C.welfare lP s b) (hM : ∀ (s : C.State), C.lossOf G lBan lP s ≤ M) (hcov : max (lam - 1) 0 * M < n * ((c₁ - c₂) /
    2) - e) : ¬C.Justified lBan :=
  rejected_const hP hout hD hM (by unfold Intermediaries.prioCost Intermediaries.fifoCost; linarith)

theorem Intermediaries.priority_without_floor_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lU lBan : C.Law} {x n c₁ c₂ D lam M : ℝ} (hP :
    Repaid C G lam lU lBan) (hD : ∀ (s : C.State), (x - n * Intermediaries.fifoCost c₁ c₂) - (x - (n *
    Intermediaries.prioCost c₁ c₂ + D)) ≤ C.total G lBan s - C.total G lU s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare
    lU s b ≤ C.welfare lBan s b) (hM : ∀ (s : C.State), C.lossOf G lU lBan s ≤ M) (hcov : max (lam - 1) 0 * M < D - n *
    ((c₁ - c₂) / 2)) : ¬C.Justified lU :=
  rejected_const hP hout hD hM (by unfold Intermediaries.prioCost Intermediaries.fifoCost; linarith)

theorem Intermediaries.strict_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lS lI : C.Law} {x n α q v H lam M : ℝ} (hP :
    Repaid C G lam lS lI) (hD : ∀ (s : C.State), (x + n * Intermediaries.immW q v H) - (x + n * Intermediaries.strictW α q
    v H) ≤ C.total G lI s - C.total G lS s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lS s b ≤ C.welfare lI s b) (hM : ∀
    (s : C.State), C.lossOf G lS lI s ≤ M) (hcov : max (lam - 1) 0 * M < n * Intermediaries.immW q v H - n *
    Intermediaries.strictW α q v H) : ¬C.Justified lS :=
  rejected_const hP hout hD hM (by cover)

theorem JointCost.not_justified
    {W : World} {C : Contract W} {l l' : C.Law} {lam : ℝ} [DecidableEq W.Being] {x y : W.Being} {c c' : C.State → ℝ} (hout
    : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ (s : C.State), c s -
    c' s ≤ C.total {x, y} l' s - C.total {x, y} l s) (hP : Repaid C {x, y} lam l l') (hc : ∀ (s : C.State), max (lam - 1)
    0 * C.lossOf {x, y} l l' s ≤ c s - c' s) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf {x, y} l l' s < c s - c' s) :
    ¬C.Justified l :=
  rejected hP hout hD hc hgt

theorem JointCost.not_justified_costly
    {W : World} {C : Contract W} {l l' : C.Law} {lam : ℝ} [DecidableEq W.Being] {x y : W.Being} {c c' : C.State → ℝ} (hout
    : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare l s b ≤ C.welfare l' s b) (hD : ∀ (s : C.State), c s -
    c' s ≤ C.total {x, y} l' s - C.total {x, y} l s) (hP : Repaid C {x, y} lam l l') (hcover : ∀ (s : C.State), (lam - 1)
    * C.lossOf {x, y} l l' s ≤ c s - c' s) (hgt : ∃ s, (lam - 1) * C.lossOf {x, y} l l' s < c s - c' s) : ¬C.Justified l
    :=
  rejected_cover hP hout hD hcover hgt

theorem Litigation.ban_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {lB lC : C.Law} {lam M : ℝ}
    [Nonempty C.State] (hD : ∀ (s : C.State), Selection.gain I w v (Selection.best v) - Selection.gain I w v (fun _ ↦
    false) ≤ C.total G lC s - C.total G lB s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lC s b) (hP :
    Repaid C G lam lB lC) (hM : ∀ (s : C.State), C.lossOf G lB lC s ≤ M) (hcov : max (lam - 1) 0 * M < Selection.gain I w
    v (Selection.best v) - Selection.gain I w v fun _ ↦ false) : ¬C.Justified lB :=
  rejected_const hP hout hD hM (by cover)

theorem Litigation.collective_required
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {lI lA : C.Law} {lam M : ℝ}
    [Nonempty C.State] (hD : ∀ (s : C.State), Selection.gain I w v (Selection.best v) - Selection.gain I w v (fun _ ↦
    false) ≤ C.total G lA s - C.total G lI s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lA s b) (hP :
    Repaid C G lam lI lA) (hM : ∀ (s : C.State), C.lossOf G lI lA s ≤ M) (hcov : max (lam - 1) 0 * M < Selection.gain I w
    v (Selection.best v) - Selection.gain I w v fun _ ↦ false) : ¬C.Justified lI :=
  rejected_const hP hout hD hM (by cover)

theorem Litigation.limitation_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {lX lP : C.Law} {d : ℕ → Bool} {lam M : ℝ}
    [Nonempty C.State] (hD : ∀ (s : C.State), Selection.gain (range N) w D (Selection.best D) - Selection.gain (range N) w
    D d ≤ C.total G lP s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lP s b) (hP2 :
    Repaid C G lam lX lP) (hM : ∀ (s : C.State), C.lossOf G lX lP s ≤ M) (hcov : max (lam - 1) 0 * M < Selection.gain
    (range N) w D (Selection.best D) - Selection.gain (range N) w D d) : ¬C.Justified lX :=
  rejected_const hP2 hout hD hM (by cover)

theorem Litigation.suit_fee_not_justified
    {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ} {J Δ cp cd cs : ι → ℝ} {τ lam
    M : ℝ} {l l' : C.Law} [Nonempty C.State] (hD : ∀ (s : C.State), Selection.gain I w (fun i ↦ Litigation.socialValue (Δ
    i) (cp i) (cd i) (cs i)) (Selection.best fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) - Selection.gain I
    w (fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ) ≤ C.total G l' s - C.total
    G l s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hP : Repaid C G lam l l') (hM : ∀ (s :
    C.State), C.lossOf G l l' s ≤ M) (hcov : max (lam - 1) 0 * M < Selection.gain I w (fun i ↦ Litigation.socialValue (Δ
    i) (cp i) (cd i) (cs i)) (Selection.best fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) - Selection.gain I
    w (fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ)) : ¬C.Justified l :=
  rejected_const hP hout hD hM (by cover)

theorem MarketFailures.ban_not_justified_of_harmless
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lBan lScoped : C.Law} {x e lam L : ℝ} (hP :
    Repaid C G lam lBan lScoped) (hD : ∀ (s : C.State), x - (x - e) ≤ C.total G lScoped s - C.total G lBan s) (hout : ∀ (s
    : C.State), ∀ b ∉ G, C.welfare lBan s b ≤ C.welfare lScoped s b) (hL : ∀ (s : C.State), C.lossOf G lBan lScoped s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L e) : ¬C.Justified lBan :=
  rejected_const hP hout hD hL (by cover)

theorem MarketFailures.rule_required
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lFree lRule : C.Law} {x D e lam L : ℝ} (hP :
    Repaid C G lam lFree lRule) (hD : ∀ (s : C.State), (x - e) - (x - D) ≤ C.total G lRule s - C.total G lFree s) (hout :
    ∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) (hL : ∀ (s : C.State), C.lossOf G lFree lRule s ≤
    L) (hc : Migrate.AxiomsW.CoverW lam L (D - e)) : ¬C.Justified lFree :=
  rejected_const hP hout hD hL (by cover)

theorem MarketGapsIII.discretion_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lDisc lCommit : C.Law} {x Δ H k lam M : ℝ} (hP :
    Repaid C G lam lDisc lCommit) (hD : ∀ (s : C.State), (x + Δ * H - k) - x ≤ C.total G lCommit s - C.total G lDisc s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lDisc s b ≤ C.welfare lCommit s b) (hM : ∀ (s : C.State), C.lossOf G lDisc
    lCommit s ≤ M) (hcov : max (lam - 1) 0 * M < Δ * H - k) : ¬C.Justified lDisc :=
  rejected_const hP hout hD hM (by cover)

theorem MarketGapsIII.selfpref_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lFree lRule : C.Law} {v₀ k₀ v₁ k₁ e lam M : ℝ}
    (hP : Repaid C G lam lFree lRule) (hD : ∀ (s : C.State), (v₁ - k₁ - e) - (v₀ - k₀) ≤ C.total G lRule s - C.total G
    lFree s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lFree s b ≤ C.welfare lRule s b) (hM : ∀ (s : C.State), C.lossOf
    G lFree lRule s ≤ M) (hcov : max (lam - 1) 0 * M < v₁ - k₁ - e - (v₀ - k₀)) : ¬C.Justified lFree :=
  rejected_const hP hout hD hM (by cover)

theorem Obligations.cheaper_bearer_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] [Nonempty C.State] {x y : W.Being} {lE lB : C.Law} {cE cB lam M :
    ℝ} (hout : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare lE s b ≤ C.welfare lB s b) (hD : ∀ (s :
    C.State), cE - cB ≤ C.total {x, y} lB s - C.total {x, y} lE s) (hP : Repaid C {x, y} lam lE lB) (hM : ∀ (s : C.State),
    C.lossOf {x, y} lE lB s ≤ M) (hcov : max (lam - 1) 0 * M < cE - cB) : ¬C.Justified lE :=
  rejected_const hP hout hD hM (by cover)

theorem Obligations.unrequested_not_justified
    {W : World} {C : Contract W} [DecidableEq W.Being] [Nonempty C.State] {x y : W.Being} {lC lN : C.Law} {v c m lam M :
    ℝ} (hout : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare lC s b ≤ C.welfare lN s b) (hD : ∀ (s :
    C.State), -Obligations.claimSurplus v c m - -Obligations.contractSurplus v c ≤ C.total {x, y} lN s - C.total {x, y} lC
    s) (hP : Repaid C {x, y} lam lC lN) (hM : ∀ (s : C.State), C.lossOf {x, y} lC lN s ≤ M) (hcov : max (lam - 1) 0 * M <
    Obligations.contractSurplus v c - Obligations.claimSurplus v c m) : ¬C.Justified lC :=
  rejected_const hP hout hD hM (by cover)

theorem Securities.defence_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lD lN : C.Law} {v : C.State →
    ι → ℝ} {allow : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (allow
    s i ∧ 0 < v s i) (v s i) ≤ C.total G lN s - C.total G lD s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lD s b ≤
    C.welfare lN s b) (hP : Repaid C G lam lD lN) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lD lN s ≤ ∑ i ∈ I, gated
    (0 < v s i) (v s i) - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lD lN s < ∑ i
    ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (allow s i ∧ 0 < v s i) (v s i)) : ¬C.Justified lD :=
  rejected_cover hP hout hD hcov hgt

theorem Securities.eor_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lE lX : C.Law} {deal : C.State
    → ι → Securities.Deal} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI
    (deal s i).vB (deal s i).bB) ((deal s i).gain) - ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s
    i).bI (deal s i).vB (deal s i).bB) ((deal s i).gain) ≤ C.total G lX s - C.total G lE s) (hout : ∀ (s : C.State), ∀ b ∉
    G, C.welfare lE s b ≤ C.welfare lX s b) (hP : Repaid C G lam lE lX) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lE
    lX s ≤ ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s
    i).gain - ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal
    s i).gain) (hgt : ∃ s, (lam - 1) * C.lossOf G lE lX s < ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI
    (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain - ∑ i ∈ I, gated (Securities.EORGo (deal s i).α (deal s
    i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain) : ¬C.Justified lE :=
  rejected_cover hP hout hD hcov hgt

theorem Securities.freeRider_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lF lR : C.Law} {v : C.State →
    ι → ℝ} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (False) (v s i) ≤ C.total G lR s -
    C.total G lF s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lF s b ≤ C.welfare lR s b) (hP : Repaid C G lam lF lR)
    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lF lR s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v
    s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lF lR s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    : ¬C.Justified lF :=
  rejected_cover hP hout hD hcov hgt

theorem Securities.merit_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lM lD : C.Law} {v : C.State →
    ι → ℝ} {A : Finset ι} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i)
    (v s i) ≤ C.total G lD s - C.total G lM s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lD s b) (hP
    : Repaid C G lam lM lD) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lM lD s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i) -
    ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lM lD s < ∑ i ∈ I, gated (0 < v s i) (v
    s i) - ∑ i ∈ I, gated (i ∈ A ∧ 0 < v s i) (v s i)) : ¬C.Justified lM :=
  rejected_cover hP hout hD hcov hgt

theorem Securities.mr_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lM lX : C.Law} {deal : C.State
    → ι → Securities.Deal} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI
    (deal s i).vB (deal s i).bB) ((deal s i).gain) - ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s
    i).bI (deal s i).vB (deal s i).bB) ((deal s i).gain) ≤ C.total G lX s - C.total G lM s) (hout : ∀ (s : C.State), ∀ b ∉
    G, C.welfare lM s b ≤ C.welfare lX s b) (hP : Repaid C G lam lM lX) (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lM
    lX s ≤ ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s
    i).gain - ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal
    s i).gain) (hgt : ∃ s, (lam - 1) * C.lossOf G lM lX s < ∑ i ∈ I, gated (Securities.FXGo (deal s i).α (deal s i).vI
    (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain - ∑ i ∈ I, gated (Securities.MRGo (deal s i).α (deal s
    i).vI (deal s i).bI (deal s i).vB (deal s i).bB) (deal s i).gain) : ¬C.Justified lM :=
  rejected_cover hP hout hD hcov hgt

theorem Securities.single_procedure_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lT lS : C.Law} {v : C.State →
    ι → ℝ} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (False) (v s i) ≤ C.total G lS s -
    C.total G lT s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lS s b) (hP : Repaid C G lam lT lS)
    (hcov : ∀ (s : C.State), (lam - 1) * C.lossOf G lT lS s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v
    s i)) (hgt : ∃ s, (lam - 1) * C.lossOf G lT lS s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    : ¬C.Justified lT :=
  rejected_cover hP hout hD hcov hgt

theorem SecuritiesII.blanket_mandate_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lB lM : C.Law} {v : C.State →
    ι → ℝ} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (True) (v s i) ≤ C.total G lM s -
    C.total G lB s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lM s b) (hP : Repaid C G lam lB lM) (hc
    : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lB lM s ≤ ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated True (v
    s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lB lM s < ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated True (v s
    i)) : ¬C.Justified lB :=
  rejected hP hout hD hc hgt

theorem SecuritiesII.captured_audit_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lK lI : C.Law} {v : C.State →
    ι → ℝ} {Made Missed : C.State → ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i) - ∑ i
    ∈ I, gated (Made s i) (v s i) ≤ C.total G lI s - C.total G lK s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lK s b ≤
    C.welfare lI s b) (hP : Repaid C G lam lK lI) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lK lI s ≤ ∑ i ∈ I,
    gated (Made s i ∧ Missed s i) (v s i) - ∑ i ∈ I, gated (Made s i) (v s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lK
    lI s < ∑ i ∈ I, gated (Made s i ∧ Missed s i) (v s i) - ∑ i ∈ I, gated (Made s i) (v s i)) : ¬C.Justified lK :=
  rejected hP hout hD hc hgt

theorem SecuritiesII.circular_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lX lE : C.Law} {L : C.State → ℝ} (hout : ∀ (s : C.State),
    ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hD : ∀ (s : C.State), L s ≤ C.total G lE s - C.total G lX s) (hP :
    Repaid C G lam lX lE) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ L s) (hgt : ∃ s, max (lam - 1) 0 *
    C.lossOf G lX lE s < L s) : ¬C.Justified lX :=
  rejected hP hout hD hc hgt

theorem SecuritiesII.proxy_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lP lT : C.Law} {v : C.State →
    ι → ℝ} {Rich Able : ι → Prop} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (Able i) (v s i) - ∑ i ∈ I, gated (Rich i) (v s i)
    ≤ C.total G lT s - C.total G lP s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lT s b) (hP1 :
    Repaid C G lam lP lT) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lP lT s ≤ ∑ i ∈ I, gated (Able i) (v s i) -
    ∑ i ∈ I, gated (Rich i) (v s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lP lT s < ∑ i ∈ I, gated (Able i) (v s i) -
    ∑ i ∈ I, gated (Rich i) (v s i)) : ¬C.Justified lP :=
  rejected hP1 hout hD hc hgt

theorem SecuritiesII.race_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {lC lB : C.Law} {L : C.State → ℝ} (hout : ∀ (s : C.State),
    ∀ b ∉ G, C.welfare lC s b ≤ C.welfare lB s b) (hD : ∀ (s : C.State), L s ≤ C.total G lB s - C.total G lC s) (hP :
    Repaid C G lam lC lB) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lC lB s ≤ L s) (hgt : ∃ s, max (lam - 1) 0 *
    C.lossOf G lC lB s < L s) : ¬C.Justified lC :=
  rejected hP hout hD hc hgt

theorem SecuritiesII.voluntary_clearing_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {lam : ℝ} {lV lM : C.Law} {priv ext cost
    : C.State → ι → ℝ} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (0 < priv s i + ext s i - cost s i) (priv s i + ext s i -
    cost s i) - ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i - cost s i) ≤ C.total G lM s - C.total G lV s)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lV s b ≤ C.welfare lM s b) (hP : Repaid C G lam lV lM) (hc : ∀ (s :
    C.State), max (lam - 1) 0 * C.lossOf G lV lM s ≤ ∑ i ∈ I, gated (0 < priv s i + ext s i - cost s i) (priv s i + ext s
    i - cost s i) - ∑ i ∈ I, gated (cost s i < priv s i) (priv s i + ext s i - cost s i)) (hgt : ∃ s, max (lam - 1) 0 *
    C.lossOf G lV lM s < ∑ i ∈ I, gated (0 < priv s i + ext s i - cost s i) (priv s i + ext s i - cost s i) - ∑ i ∈ I,
    gated (cost s i < priv s i) (priv s i + ext s i - cost s i)) : ¬C.Justified lV :=
  rejected hP hout hD hc hgt

theorem Selects.not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ} {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {d
    : ι → Bool} (hD : ∀ (s : C.State), Selection.gain I w v (Selection.best v) - Selection.gain I w v d ≤ C.total G l' s -
    C.total G l s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hP : Repaid C G lam l l') (hc :
    ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ Selection.gain I w v (Selection.best v) - Selection.gain I w v
    d) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < Selection.gain I w v (Selection.best v) - Selection.gain I w v d)
    : ¬C.Justified l :=
  rejected hP hout hD hc hgt

theorem SocialInsurance.tort_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {X : Type*} {G : Finset W.Being} {lT lN : C.Law} {x0 : ℝ} {c π : X →
    ℝ} {H AN AT lam M : ℝ} {xN xT : X} (hP : Repaid C G lam lT lN) (hD : ∀ (s : C.State), (x0 - SocialInsurance.adminCost
    c π H AN xN) - (x0 - SocialInsurance.adminCost c π H AT xT) ≤ C.total G lN s - C.total G lT s) (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lN s b) (hM : ∀ (s : C.State), C.lossOf G lT lN s ≤ M) (hcov : max
    (lam - 1) 0 * M < SocialInsurance.adminCost c π H AT xT - SocialInsurance.adminCost c π H AN xN) : ¬C.Justified lT :=
  rejected_const hP hout hD hM (by cover)

theorem SocialInsurance.unlinked_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lX lC : C.Law} {x0 w τ v lam M : ℝ} (hP : Repaid
    C G lam lX lC) (hD : ∀ (s : C.State), (x0 + SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w)) - (x0 +
    SocialInsurance.laborSurplus w ((1 - τ) * w)) ≤ C.total G lC s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare lX s b ≤ C.welfare lC s b) (hM : ∀ (s : C.State), C.lossOf G lX lC s ≤ M) (hcov : max (lam - 1) 0 * M <
    SocialInsurance.laborSurplus w ((1 - τ * (1 - v)) * w) - SocialInsurance.laborSurplus w ((1 - τ) * w)) : ¬C.Justified
    lX :=
  rejected_const hP hout hD hM (by cover)

theorem SocialInsurance.useTax_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lX lG : C.Law} {x0 a t lam M : ℝ} (hP : Repaid C
    G lam lX lG) (hD : ∀ (s : C.State), (x0 + SocialInsurance.techSurplus a a) - (x0 + SocialInsurance.techSurplus a (a -
    t)) ≤ C.total G lG s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lG s b) (hM : ∀
    (s : C.State), C.lossOf G lX lG s ≤ M) (hcov : max (lam - 1) 0 * M < SocialInsurance.techSurplus a a -
    SocialInsurance.techSurplus a (a - t)) : ¬C.Justified lX :=
  rejected_const hP hout hD hM (by cover)

theorem Sorting.all_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {ok :
    C.State → ι → Prop} {lX lE : C.Law} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (True) (v
    s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP :
    Repaid C G lam lX lE) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i) -
    ∑ i ∈ I, gated True (v s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i
    ∈ I, gated True (v s i)) : ¬C.Justified lX :=
  rejected hP hout hD hc hgt

theorem Sorting.none_not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {ok :
    C.State → ι → Prop} {lX lE : C.Law} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (False) (v
    s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP :
    Repaid C G lam lX lE) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i) -
    ∑ i ∈ I, gated False (v s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i
    ∈ I, gated False (v s i)) : ¬C.Justified lX :=
  rejected hP hout hD hc hgt

theorem Sorting.not_justified
    {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ} {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {goX ok :
    C.State → ι → Prop} {lX lE : C.Law} (hD : ∀ (s : C.State), ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (goX s i)
    (v s i) ≤ C.total G lE s - C.total G lX s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) (hP
    : Repaid C G lam lX lE) (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G lX lE s ≤ ∑ i ∈ I, gated (ok s i) (v s i)
    - ∑ i ∈ I, gated (goX s i) (v s i)) (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G lX lE s < ∑ i ∈ I, gated (ok s i) (v s i)
    - ∑ i ∈ I, gated (goX s i) (v s i)) : ¬C.Justified lX :=
  rejected hP hout hD hc hgt

theorem StatusLifts.no_liability_rejected
    {W : World} {C : Contract W} {X : Type*} [Nonempty C.State] [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} {x xs :
    X} (hc : StrictMono c) (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥) (hx : Minimizes c x) (hs :
    Torts.EfficientCare c π H xs) {G : Finset W.Being} {lN lL : C.Law} (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b
    ≤ C.welfare lL s b) (hD : ∀ (s : C.State), (Torts.socialCost c π H x) - (Torts.socialCost c π H xs) ≤ C.total G lL s -
    C.total G lN s) (hP : Repaid C G 1 lN lL) : ¬C.Justified lN :=
  rejected_one hP hout hD <| by
    obtain ⟨y, hy⟩ := not_forall.1 (Torts.none_inefficient hc hpays hx)
    exact sub_pos.2 (lt_of_le_of_lt (hs y) (not_le.1 hy))

theorem Transport.nauticalFault_not_justified
    {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law} {c c' L : C.State → ℝ}
    (hout : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare lE s b ≤ C.welfare lL s b) (hD : ∀ (s : C.State),
    c s - c' s ≤ C.total {x, y} lL s - C.total {x, y} lE s) (hP : Repaid C {x, y} lam lE lL) (hlam : 1 ≤ lam) (hL : ∀ (s :
    C.State), C.lossOf {x, y} lE lL s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ c s - c' s) (hstr : ∃ s, (lam - 1)
    * L s < c s - c' s) : ¬C.Justified lE :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem Transport.unlimitedCargo_not_justified
    {W : World} {C : Contract W} {lam : ℝ} [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law} {c c' L : C.State → ℝ}
    (hout : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare lU s b ≤ C.welfare lD s b) (hD : ∀ (s : C.State),
    c s - c' s ≤ C.total {x, y} lD s - C.total {x, y} lU s) (hP : Repaid C {x, y} lam lU lD) (hlam : 1 ≤ lam) (hL : ∀ (s :
    C.State), C.lossOf {x, y} lU lD s ≤ L s) (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ c s - c' s) (hstr : ∃ s, (lam - 1)
    * L s < c s - c' s) : ¬C.Justified lU :=
  rejected_bound hP (by linarith) hout hD hL (fun s => hcov s) (hstr.imp fun _ h => h)

theorem Utilities.costAccess_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lCost lEcpr : C.Law} {x cE cI qE e lam L : ℝ}
    (hP : Repaid C G lam lCost lEcpr) (hD : ∀ (s : C.State), (x - e) - (x - (cE - cI) * qE) ≤ C.total G lEcpr s - C.total
    G lCost s) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lCost s b ≤ C.welfare lEcpr s b) (hL : ∀ (s : C.State),
    C.lossOf G lCost lEcpr s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L ((cE - cI) * qE - e)) : ¬C.Justified lCost :=
  rejected_const hP hout hD hL (by cover)

theorem Utilities.crossSubsidy_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lX lD : C.Law} {x Dx k S e lam L : ℝ} (hP :
    Repaid C G lam lX lD) (hD : ∀ (s : C.State), (x - (k * S + e)) - (x - Dx) ≤ C.total G lD s - C.total G lX s) (hout : ∀
    (s : C.State), ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lD s b) (hL : ∀ (s : C.State), C.lossOf G lX lD s ≤ L) (hc :
    Migrate.AxiomsW.CoverW lam L (Dx - (k * S + e))) : ¬C.Justified lX :=
  rejected_const hP hout hD hL (by cover)

theorem Utilities.ror_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lRor lCap : C.Law} {x Wst e lam L : ℝ} (hP :
    Repaid C G lam lRor lCap) (hD : ∀ (s : C.State), (x - e) - (x - Wst) ≤ C.total G lCap s - C.total G lRor s) (hout : ∀
    (s : C.State), ∀ b ∉ G, C.welfare lRor s b ≤ C.welfare lCap s b) (hL : ∀ (s : C.State), C.lossOf G lRor lCap s ≤ L)
    (hc : Migrate.AxiomsW.CoverW lam L (Wst - e)) : ¬C.Justified lRor :=
  rejected_const hP hout hD hL (by cover)

theorem Utilities.uniform_markup_not_justified
    {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being} {lU lR : C.Law} {x Du Dr e lam L : ℝ} (hP :
    Repaid C G lam lU lR) (hD : ∀ (s : C.State), (x - Dr - e) - (x - Du) ≤ C.total G lR s - C.total G lU s) (hout : ∀ (s :
    C.State), ∀ b ∉ G, C.welfare lU s b ≤ C.welfare lR s b) (hL : ∀ (s : C.State), C.lossOf G lU lR s ≤ L) (hc :
    Migrate.AxiomsW.CoverW lam L (Du - Dr - e)) : ¬C.Justified lU :=
  rejected_const hP hout hD hL (by cover)

theorem not_justified_of_per_item
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ} [Nonempty C.State] {x n w w' L : ℝ} (hP :
    Repaid C G lam l l') (hD : ∀ (s : C.State), (x + n * w') - (x + n * w) ≤ C.total G l' s - C.total G l s) (hout : ∀ (s
    : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc :
    Migrate.AxiomsW.CoverW lam L (n * (w' - w))) : ¬C.Justified l :=
  rejected_const hP hout hD hL (by cover)

theorem not_justified_of_surplus
    {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ} [Nonempty C.State] {x y L : ℝ} (hP : Repaid
    C G lam l l') (hD : ∀ (s : C.State), y - x ≤ C.total G l' s - C.total G l s) (hout : ∀ (s : C.State), ∀ b ∉ G,
    C.welfare l s b ≤ C.welfare l' s b) (hL : ∀ (s : C.State), C.lossOf G l l' s ≤ L) (hc : Migrate.AxiomsW.CoverW lam L
    (y - x)) : ¬C.Justified l :=
  rejected_const hP hout hD hL (by cover)

theorem JointCost.not_justified_of_mean [DecidableEq W.Being] {x y : W.Being} {p : W.Being → ℝ}
    (hout : ∀ (s : C.State), ∀ b ∉ ({x, y} : Finset W.Being), C.welfare l s b ≤ C.welfare l' s b)
    (hP : PaidSure C {x, y} l' p)
    (hmean : ∀ b ∈ ({x, y} : Finset W.Being), ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ C.mass * p b)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ x ≠ C.welfare l s₂ x) : ¬C.Justified l :=
  not_justified_of_risk hout hP hmean (by simp) hrisk

theorem waste_of_gain [Nonempty C.State] {d : ℝ} (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, d ≤ total C G l' s - total C G l s) (hd : 0 < d) : Waste C G l l' :=
  ⟨hout, fun s => by linarith [hD s], Classical.arbitrary _, by linarith [hD (Classical.arbitrary _)]⟩

theorem alloc_waste {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {goX goE : C.State → ι → Prop}
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i) ≤ total C G l' s - total C G l s)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0) (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i)) : Waste C G l l' := by
  refine ⟨hout, fun s => ?_, ?_⟩
  · have := Finset.sum_le_sum fun i hi => gated_le (x := v s i) (hXE s i hi) (hEX s i hi)
    linarith [hD s]
  · obtain ⟨s, i₀, hi₀, h⟩ := herr
    have := Finset.sum_lt_sum (fun i hi => gated_le (x := v s i) (hXE s i hi) (hEX s i hi)) ⟨i₀, hi₀, gated_lt h⟩
    exact ⟨s, by linarith [hD s]⟩

theorem outcomeLiability_stands {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}
    (hG : BareTwoSides.EqualStanding C G) (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i) ≤ total C G l' s - total C G l s)
    (hgo : ∀ s, ∀ i ∈ I, go s i → 0 < v s i) (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) :
    ¬ C.Superior l l' ∧ ∀ cap, ¬ C.SuperiorAPG cap l l' :=
  BareAccounts.waste_stands hG (alloc_waste hout hD (fun s i hi h h' => absurd (hgo s i hi h) h')
    (fun _ _ _ h _ => h.le) (herr.imp fun _ ⟨i, hi, h1, h2⟩ => ⟨i, hi, Or.inr ⟨h2, h1, h2⟩⟩))

theorem pool_superior {v : ℝ} (hsure : ∀ s, ∀ b ∈ G, v ≤ C.welfare l' s b)
    (hmean : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare l s b - v) ≤ 0)
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare l s₀ b₀ < v) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have hs : C.Superior l' l := by
    refine ⟨BareAccounts.prefers_of_gsum_le hout fun φ hφ => ?_, ?_⟩
    · obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ v
      rw [gsum_eq, gsum_eq, ← sub_nonpos, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.sum_le_sum (g := fun b => ∑ s ∈ C.states, k * (C.chance b * C.prob s * (C.welfare l s b - v)))
        fun b hb => ?_) ?_
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun s _ => ?_
        have hw : 0 ≤ C.chance b * C.prob s := (mul_pos (C.chance_pos b) (C.prob_pos s)).le
        have h1 := mul_le_mul_of_nonneg_left (hk (C.welfare l s b)) hw
        have h2 := mul_le_mul_of_nonneg_left (hφ.1 (hsure s b hb)) hw
        nlinarith
      · simp only [← Finset.mul_sum]
        exact mul_nonpos_of_nonneg_of_nonpos hk0 hmean
    · refine ⟨fun x => min x v, chooser_min v, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (W.gen b₀)] with T hT
      have hle : ∀ s b, min (C.welfare l s b) v ≤ min (C.welfare l' s b) v := fun s b => by
        by_cases hb : b ∈ G
        · rw [min_eq_right (hsure s b hb)]; exact min_le_right _ _
        · exact min_le_min_right _ (hout s b hb)
      unfold Contract.value
      refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hle s b) (C.weight_pos s b).le) ⟨s₀, C.mem_states s₀, ?_⟩
      refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s₀ b) (C.weight_pos s₀ b).le)
        ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.weight_pos s₀ b₀)⟩
      show min (C.welfare l s₀ b₀) v < min (C.welfare l' s₀ b₀) v
      rw [min_eq_right (hsure s₀ b₀ hb₀), min_eq_left hlow.le]; exact hlow
  exact ⟨hs, fun hf => not_justified_of_superior hf hs⟩

theorem lossy_rejected {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hlow : ∀ s, C.welfare l s y ≤ C.welfare l' s x ∧ C.welfare l s y ≤ C.welfare l' s y)
    (hsum : ∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  have hs := superior_of_pair hxy hch (fun s => Or.inr ⟨Or.inl (hlow s), hsum s⟩) hrest hlt
  ⟨hs, fun hf => not_justified_of_superior hf hs⟩

theorem not_prefers_of_low_loser {s : C.State} {j : W.Being} (hj : C.welfare l' s j < C.welfare l s j)
    (hlow : ∀ s' b, C.welfare l s' b < C.welfare l' s' b → C.welfare l s j ≤ C.welfare l s' b) : ¬ C.Prefers l' l := by
  intro hp
  have hle : ∀ s' b, min (C.welfare l' s' b) (C.welfare l s j) ≤ min (C.welfare l s' b) (C.welfare l s j) := fun s' b => by
    rcases le_or_gt (C.welfare l' s' b) (C.welfare l s' b) with h | h
    · exact min_le_min_right _ h
    · rw [min_eq_right (hlow s' b h)]; exact min_le_right _ _
  obtain ⟨T, hT, hg⟩ := (hp.and (Filter.eventually_ge_atTop (W.gen j))).exists
  refine absurd (hT (fun x => min x (C.welfare l s j)) (chooser_min _)) (not_le.2 ?_)
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hle s' b) (C.weight_pos s' b).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle s b) (C.weight_pos s b).le)
    ⟨j, W.mem_upto.2 hg, mul_lt_mul_of_pos_left ?_ (C.weight_pos s j)⟩
  show min (C.welfare l' s j) (C.welfare l s j) < min (C.welfare l s j) (C.welfare l s j)
  rw [min_self, min_eq_left hj.le]; exact hj

theorem not_weighedFreedomStrict_of_total {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (h : ∃ᶠ T in Filter.atTop, C.value T id l ≤ C.value T id (lift l b x)) : ¬ WeighedFreedomStrict C compt lift l := by
  intro hw
  obtain ⟨T, h1, h2⟩ := (h.and_eventually (hw b x hx hf)).exists
  have hle : C.value T id (lift l b x) ≤ valueP C T id (judged C compt l (lift l b x) b) := by
    unfold Contract.value Contract.valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (weight_pos s c).le
    dsimp only [id]
    unfold Contract.judged
    split_ifs
    exacts [le_max_left _ _, le_rfl]
  linarith

theorem minimumWage_meets_rule [Nonempty C.State] (L : Liberties C) {lW lM : C.Law} {d χ : ℝ}
    (hlift : ∀ b x, ¬ C.free lW b x → L.lift lW b x = lM)
    (hg : ∀ b x, ¬ C.free lW b x → ∀ s, C.welfare lW s b ≤ C.welfare lM s b)
    (hχ0 : 0 < χ) (hχ : ∀ b ∈ G, C.chance b = χ) (hout : ∀ s, ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lW s b)
    (hD : ∀ s, d ≤ total C G lW s - total C G lM s) (hd : 0 < d) :
    WeighedFreedomStrict C L.competent L.lift lW ∧
      lW ∈ PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) := by
  have hv := BareTwoSides.value_id_lt hχ hχ0 hout (BareTwoSides.mean_total_lt (C := C) (G := G) (l := lM) (l' := lW)
    (fun s => by linarith [hD s]) ⟨Classical.arbitrary _, by linarith [hD (Classical.arbitrary _)]⟩)
  have hw : WeighedFreedomStrict C L.competent L.lift lW := by
    rw [MarketGaps.weighedFreedomStrict_iff_of_holder_gains fun b x hx _ => by rw [hlift b x hx]; exact hg b x hx]
    intro b x hx _
    rw [hlift b x hx]
    exact hv
  exact ⟨hw, exAnteFreedomStrict_of_weighed hw, noSurrenderEnforced_of_none fun _ _ _ h => h⟩

theorem minimumWage_band_meets_rule [Nonempty C.State] (L : Liberties C) {lW lM : C.Law} {a b p m Lm LM χ : ℝ}
    (hlift : ∀ c x, ¬ C.free lW c x → L.lift lW c x = lM)
    (hg : ∀ c x, ¬ C.free lW c x → ∀ s, C.welfare lW s c ≤ C.welfare lM s c)
    (hχ0 : 0 < χ) (hχ : ∀ c ∈ G, C.chance c = χ) (hout : ∀ s, ∀ c ∉ G, C.welfare lM s c ≤ C.welfare lW s c)
    (hD : ∀ s, ((p - a) * Lm - b * Lm ^ 2 / 2) - ((p - a) * LM - b * LM ^ 2 / 2) ≤ total C G lW s - total C G lM s)
    (hb : 0 < b) (hmp : m ≤ p) (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) :
    lW ∈ PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) :=
  (minimumWage_meets_rule L hlift hg hχ0 hχ hout hD
    (sub_pos.2 ((Employment.minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM))).2

theorem minimumWage_meets_rule_exact [Nonempty C.State] (L : Liberties C) {lW : C.Law} {d : C.Law → ℝ} {χ : ℝ}
    (hg : GroupLift.EachLift C lW fun b _ l' => ∀ s, C.welfare lW s b ≤ C.welfare l' s b) (hχ0 : 0 < χ) (hχ : ∀ b ∈ G, C.chance b = χ)
    (hout : GroupLift.EachLift C lW fun _ _ l' => ∀ s, ∀ b ∉ G, C.welfare l' s b ≤ C.welfare lW s b)
    (hD : GroupLift.EachLift C lW fun _ _ l' => ∀ s, d l' ≤ total C G lW s - total C G l' s) (hd : GroupLift.EachLift C lW fun _ _ l' => 0 < d l') :
    FreedomTest C L.competent lW ∧ lW ∈ PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) := by
  have hF : FreedomTest C L.competent lW := by
    intro b x hx l' hf hl
    have h1 := hD b x hx l' hf hl
    have h2 := hd b x hx l' hf hl
    have hv := BareTwoSides.value_id_lt hχ hχ0 (hout b x hx l' hf hl) (BareTwoSides.mean_total_lt (C := C) (G := G) (l := l')
      (l' := lW) (fun s => by linarith [h1 s]) ⟨Classical.arbitrary _, by linarith [h1 (Classical.arbitrary _)]⟩)
    rw [MarketGaps.judged_eq_of_holder_gains (hg b x hx l' hf hl)]
    exact hv
  have hw : WeighedFreedomStrict C L.competent L.lift lW := fun b x hx hf => hF b x hx _ hf (L.exact lW b x hx hf)
  exact ⟨hF, exAnteFreedomStrict_of_weighed hw, noSurrenderEnforced_of_none fun _ _ _ h => h⟩

theorem justified_sorts {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}
    (hP : Repaid C G 1 l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, ∑ i ∈ I, max (v s i) 0 - ∑ i ∈ I, gated (go s i) (v s i) ≤ total C G l' s - total C G l s)
    (hj : C.Justified l) (s : C.State) (i : ι) (hi : i ∈ I) : (0 < v s i → go s i) ∧ (v s i < 0 → ¬ go s i) := by
  have hle : ∀ s i, gated (go s i) (v s i) ≤ max (v s i) 0 := fun s i => by
    unfold gated; split_ifs
    exacts [le_max_left _ _, le_max_right _ _]
  by_contra hne
  have hlt : gated (go s i) (v s i) < max (v s i) 0 := by
    unfold gated
    by_cases hg : go s i
    · have hv : v s i < 0 := by
        by_contra hv
        exact hne ⟨fun _ => hg, fun h => absurd h hv⟩
      rw [ite_eq_left hg]; exact hv.trans_le (le_max_right _ _)
    · have hv : 0 < v s i := by
        by_contra hv
        exact hne ⟨fun h => absurd h hv, fun _ => hg⟩
      rw [ite_eq_right hg]; exact hv.trans_le (le_max_left _ _)
  refine rejected_cover hP hout hD (fun s => ?_) ⟨s, ?_⟩ hj
  · have := Finset.sum_le_sum fun i (_ : i ∈ I) => hle s i
    linarith
  · have := Finset.sum_lt_sum (fun i (_ : i ∈ I) => hle s i) ⟨i, hi, hlt⟩
    linarith

theorem justified_total_eq (hP : Repaid C G 1 l l') (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hj : C.Justified l) (s : C.State) : total C G l s = total C G l' s := by
  by_contra hne
  refine rejected_cover hP hout (fun _ => le_rfl) (fun s => ?_) ⟨s, ?_⟩ hj
  · linarith [hge s]
  · linarith [lt_of_le_of_ne (hge s) hne]

theorem apgProfile_mono {u w : C.State → W.Being → ℝ} (cap : W.Being → Prop) {b : W.Being} (h : ∀ s, w s b ≤ u s b) (s : C.State) :
    C.apgProfile cap w s b ≤ C.apgProfile cap u s b := by
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, conductPart_eq]
    refine div_le_div_of_nonneg_right ?_ (C.classWeight_pos s).le
    unfold classSum
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le
  · exact h s

theorem le_apgProfile {u : C.State → W.Being → ℝ} (cap : W.Being → Prop) {b : W.Being} {c : ℝ} (h : ∀ s, c ≤ u s b) (s : C.State) :
    c ≤ C.apgProfile cap u s b := by
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, le_div_iff₀ (C.classWeight_pos s)]
    unfold classSum classWeight
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le
  · exact h s

theorem not_justified_of_repaid_apg (cap : W.Being → Prop) (h : Repaid C G lam l l')
    (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s) < ∑ s ∈ C.states, C.prob s * gainOf C G l l' s) :
    ¬ C.JustifiedAPG cap l := by
  classical
  obtain ⟨l'', hl'', hall, b₀, hb₀⟩ : ∃ l'' ∈ C.feasible, (∀ b, (∀ s, C.welfare l s b ≤ C.welfare l'' s b) ∨
      ∃ c, (∀ s, c ≤ C.welfare l'' s b) ∧ ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c) ∧
      ∃ b, C.expWelfare l b < C.expWelfare l'' b := by
    obtain ⟨l'', hl'', ho, hin, hsum⟩ := h
    refine ⟨l'', hl'', fun b => ?_, ?_⟩
    · by_cases hb : b ∈ G
      · exact hin b hb
      · exact Or.inl fun s => (hout s b hb).trans (ho s b hb)
    · have h1 : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l'' s := by
        refine lt_of_lt_of_le ?_ hsum
        have h2 : ∑ s ∈ C.states, C.prob s * (total C G l' s - (lam - 1) * lossOf C G l l' s) =
            ∑ s ∈ C.states, C.prob s * total C G l s + (∑ s ∈ C.states, C.prob s * gainOf C G l l' s -
              ∑ s ∈ C.states, C.prob s * (lam * lossOf C G l l' s)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
          have e : total C G l' s = total C G l s + (gainOf C G l l' s - lossOf C G l l' s) := by linarith
          rw [e]; ring
        rw [h2]; linarith
      rw [sum_prob_total, sum_prob_total] at h1
      obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt h1
      exact ⟨b, hb⟩
  have e : ∀ (φ : ℝ → ℝ) (m : C.Law) (T : ℕ), C.valueAPG cap T φ m =
      ∑ b ∈ W.upto T, C.chance b * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare m) s b) := fun φ m T => by
    unfold valueAPG valueP
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have key : ∀ φ, Chooser φ → ∀ b, ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s b) ≤
      ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l'') s b) := fun φ hφ b => by
    rcases hall b with h | ⟨c, h1, h2⟩
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (apgProfile_mono cap h s)) (C.prob_pos s).le
    · obtain ⟨m, hm0, hm⟩ := chooser_supergradient hφ c
      have h3 : ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s b) ≤
          ∑ s ∈ C.states, C.prob s * (φ c + m * (C.apgProfile cap (C.welfare l) s b - c)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hm _) (C.prob_pos s).le
      have h4 : ∑ s ∈ C.states, C.prob s * (φ c + m * (C.apgProfile cap (C.welfare l) s b - c)) =
          mass C * φ c + m * (∑ s ∈ C.states, C.prob s * C.welfare l s b - mass C * c) := by
        rw [← sum_prob_apgProfile cap (C.welfare l) b, mass, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      have h5 : mass C * φ c ≤ ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l'') s b) := by
        rw [mass, Finset.sum_mul]
        exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (le_apgProfile cap h1 s)) (C.prob_pos s).le
      have h6 := mul_nonpos_of_nonneg_of_nonpos hm0 (sub_nonpos.2 h2)
      linarith
  refine fun hj => hj.2 l'' hl'' ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [e, e]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (key φ hφ b) (C.chance_pos b).le
  · filter_upwards [Filter.eventually_ge_atTop (W.gen b₀)] with T hT
    rw [e, e]
    refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (key id chooser_id b) (C.chance_pos b).le)
      ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)⟩
    simp only [id]
    rw [sum_prob_apgProfile, sum_prob_apgProfile]
    exact hb₀

end Lex.BareGain
