import Lex.Reversals

namespace Lex.Reversals

open Set DrawRanges

def permAbuse : List (Fin 4 → ℝ) := [![0, -3, -4, 0]]
def banAbuse : List (Fin 4 → ℝ) := [![-3, 0, 0, 0]]

theorem abuse_floor_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : MeetsFloor permAbuse banAbuse (-3) t ↔ t = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have := h ![0, -3, -4, 0] (Or.inl ⟨hpos, by simp [permAbuse]⟩) 2
    norm_num at this
  · rintro rfl v hv i
    rcases hv with ⟨h, -⟩ | ⟨-, hv⟩
    · exact absurd h (lt_irrefl 0)
    · simp only [banAbuse, List.mem_singleton] at hv
      subst hv
      fin_cases i <;> norm_num

theorem jAbuse : {t | Permitted AbolitionAbuse.V t} = Icc 0 (1 / 2) := by
  ext t
  constructor
  · intro h
    exact ⟨h.1.1, (AbolitionAbuse.permitted_iff h.1).1 h⟩
  · intro h
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h.1, by linarith [h.2]⟩
    exact (AbolitionAbuse.permitted_iff ht).2 h.2

theorem abuse_ban_permitted {Ps : List (ℝ → Prop)} (hF : MeetsFloor permAbuse banAbuse (-3) ∈ Ps) :
    (0 : ℝ) ∈ undom Ps (Icc 0 (1 / 2)) := by
  refine mem_undom_of_sole_pass hF ⟨le_rfl, by norm_num⟩ ((abuse_floor_iff ⟨le_rfl, by norm_num⟩).2 rfl) ?_
  intro x hx hPx
  exact (abuse_floor_iff ⟨hx.1, by linarith [hx.2]⟩).1 hPx

theorem abuse_ban_alone_iff {Ps : List (ℝ → Prop)} (hF : MeetsFloor permAbuse banAbuse (-3) ∈ Ps) :
    undom Ps (Icc 0 (1 / 2)) = {0} ↔ ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ Q ∈ Ps, Q t → Q 0 :=
  undom_eq_singleton_iff hF ⟨le_rfl, by norm_num⟩ ((abuse_floor_iff ⟨le_rfl, by norm_num⟩).2 rfl)
    (fun x hx hPx => (abuse_floor_iff ⟨hx.1, by linarith [hx.2]⟩).1 hPx)

end Lex.Reversals
