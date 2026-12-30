import Mathlib

namespace Lex
namespace Division

variable {ι α κ κ' : Type*}

def OnBlock (P : Set (ι → α)) (blk : ι → κ) (k : κ) (x : ι → α) : Prop :=
  ∃ y ∈ P, ∀ i, blk i = k → y i = x i

def Valid (P : Set (ι → α)) (blk : ι → κ) : Prop :=
  ∀ x, (∀ k, OnBlock P blk k x) → x ∈ P

theorem mem_iff_of_valid {P : Set (ι → α)} {blk : ι → κ} (h : Valid P blk) (x : ι → α) :
    x ∈ P ↔ ∀ k, OnBlock P blk k x :=
  ⟨fun hx _ => ⟨x, hx, fun _ _ => rfl⟩, h x⟩

theorem valid_single (P : Set (ι → α)) : Valid P (fun _ : ι => ()) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hx ()
  have : y = x := funext fun i => hxy i rfl
  exact this ▸ hy

theorem valid_of_coarser {P : Set (ι → α)} {blk : ι → κ} (h : Valid P blk) (g : κ → κ') :
    Valid P (fun i => g (blk i)) := by
  intro x hx
  refine h x fun k => ?_
  obtain ⟨y, hy, hxy⟩ := hx (g k)
  exact ⟨y, hy, fun i hi => hxy i (show g (blk i) = g k by rw [hi])⟩

theorem valid_meet {P : Set (ι → α)} {bA : ι → κ} {bB : ι → κ'} (hA : Valid P bA) (hB : Valid P bB) :
    Valid P (fun i => (bA i, bB i)) := by
  intro x hx
  refine hA x fun a => ?_
  choose y hyP hyx using fun b => hx (a, b)
  refine ⟨fun i => y (bB i) i, hB _ fun b => ⟨y b, hyP b, fun i hi => by simp only [hi]⟩, fun i hi => ?_⟩
  exact hyx (bB i) i (by simp [hi])

theorem finest_unique {P : Set (ι → α)} {bA : ι → κ} {bB : ι → κ'} (hA : Valid P bA) (hB : Valid P bB)
    (hAmin : ∀ c : ι → κ', Valid P c → ∀ i j, bA i = bA j → c i = c j)
    (hBmin : ∀ c : ι → κ, Valid P c → ∀ i j, bB i = bB j → c i = c j) : ∀ i j, bA i = bA j ↔ bB i = bB j :=
  fun i j => ⟨hAmin bB hB i j, hBmin bA hA i j⟩

example : ∀ i j : Fin 2, (i = j ↔ i.val = j.val) :=
  finest_unique (P := (Set.univ : Set (Fin 2 → Bool))) (bA := fun i => i) (bB := fun i => i.val)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) (fun c _ _ _ h => congrArg c h)
    (fun c _ _ _ h => congrArg c (Fin.ext h))

def Par : Set (Fin 3 → Bool) := {x | xor (x 0) (xor (x 1) (x 2)) = false}

theorem parity_pairs_free : ∀ i j : Fin 3, i ≠ j → ∀ a b : Bool, ∃ x ∈ Par, x i = a ∧ x j = b := by
  simp only [Par, Set.mem_ofPred_eq]
  decide

theorem parity_two_blocks (d : Fin 3 → Bool) (hd : ∃ i j, d i ≠ d j) : ¬ Valid Par d := by
  intro h
  have hx : (![true, false, false] : Fin 3 → Bool) ∉ Par := by simp only [Par, Set.mem_ofPred_eq]; decide
  apply hx
  refine h _ fun k => ?_

  obtain ⟨i, j, hij⟩ := hd
  have : ∃ m, d m ≠ k := by
    by_cases hi : d i = k
    · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨m, hm⟩ := this
  refine ⟨fun n => if n = m then !(![true, false, false] n) else ![true, false, false] n, ?_, fun n hn => ?_⟩
  · simp only [Par, Set.mem_ofPred_eq]
    fin_cases m <;> decide
  · have : n ≠ m := fun e => hm (e ▸ hn)
    simp [this]

theorem parity_no_division (blk : Fin 3 → κ) (h : ∃ i j, blk i ≠ blk j) : ¬ Valid Par blk := by
  classical
  intro hv
  obtain ⟨i, j, hij⟩ := h
  have hc := valid_of_coarser hv (fun k => decide (k = blk i))
  refine parity_two_blocks (fun n => decide (blk n = blk i)) ⟨i, j, ?_⟩ hc
  simp [Ne.symm hij]

end Division
end Lex
