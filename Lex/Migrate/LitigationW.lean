import Lex.Litigation
import Lex.Migrate.CommonB

namespace Lex.Migrate.LitigationW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

open Lex.Selection

theorem ban_not_justified_W {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lB lC : C.Law} {lam M : ℝ} [Nonempty C.State] (hB : Selects C G I w v κ lB fun _ => false)
    (hC : Selects C G I w v κ lC (best v)) (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lC ∈ C.feasible) (hM : ∀ s, lossOf C G lB lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < gain I w v (best v) - gain I w v fun _ => false) : ¬ C.Justified lB :=
  not_justified_of_gap hT hlam hf hout (fun s => by rw [hC.total_eq s, hB.total_eq s]; ring) hM hcov

theorem collective_required_W {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {lI lA : C.Law} {lam M : ℝ} [Nonempty C.State] (hI : Selects C G I w v κ lI fun _ => false)
    (hA : Selects C G I w v κ lA (best v)) (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lA ∈ C.feasible) (hM : ∀ s, lossOf C G lI lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < gain I w v (best v) - gain I w v fun _ => false) : ¬ C.Justified lI :=
  ban_not_justified_W hI hA hout hT hlam hf hM hcov

theorem limitation_not_justified_W {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {κ : C.State → ℝ} {lX lP : C.Law}
    {d : ℕ → Bool} {lam M : ℝ} [Nonempty C.State] (hX : Selects C G (Finset.range N) w D κ lX d)
    (hP : Selects C G (Finset.range N) w D κ lP (best D))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lP s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lP ∈ C.feasible) (hM : ∀ s, lossOf C G lX lP s ≤ M)
    (hcov : max (lam - 1) 0 * M < gain (Finset.range N) w D (best D) - gain (Finset.range N) w D d) :
    ¬ C.Justified lX :=
  not_justified_of_gap hT hlam hf hout (fun s => by rw [hP.total_eq s, hX.total_eq s]; ring) hM hcov

theorem suit_fee_not_justified_W {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ} {κ : C.State → ℝ}
    {J Δ cp cd cs : ι → ℝ} {τ lam M : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Selects C G I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l
      (Litigation.suesWith J cp τ))
    (h' : Selects C G I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (best fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : l' ∈ C.feasible) (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      gain I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i))
          (best fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) -
        gain I w (fun i => Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ)) :
    ¬ C.Justified l :=
  not_justified_of_gap hT hlam hf hout (fun s => by rw [h'.total_eq s, h.total_eq s]; ring) hM hcov

end Lex.Migrate.LitigationW
