import Lex.DrawRanges

namespace Lex.DrawRanges

theorem AbolitionR.V_id (t : ℝ) : AbolitionR.V id t = -2 - 2 * t := by
  rw [AbolitionR.V_eq]; simp only [twoVal, id]; ring

theorem AbolitionR.draw_not_beats_ban {t : ℝ} (ht : 0 < t) : ¬ Beats AbolitionR.V t 0 := by
  rintro ⟨h, -⟩
  have := h id chooser_id
  rw [AbolitionR.V_id, AbolitionR.V_id] at this
  linarith

theorem AbolitionNV.V3_id (t : ℝ) : AbolitionNV.V 3 id t = -2 - t := by
  rw [AbolitionNV.V_eq]; simp only [twoVal, id]; ring

theorem AbolitionNV.draw_not_beats_ban {t : ℝ} (ht : 0 < t) : ¬ Beats (AbolitionNV.V 3) t 0 := by
  rintro ⟨h, -⟩
  have := h id chooser_id
  rw [AbolitionNV.V3_id, AbolitionNV.V3_id] at this
  linarith

theorem AbolitionAbuse.V_id (t : ℝ) : AbolitionAbuse.V id t = -6 - t := by
  rw [AbolitionAbuse.V_eq]; simp only [id]; ring

theorem AbolitionAbuse.draw_not_beats_ban {t : ℝ} (ht : 0 < t) : ¬ Beats AbolitionAbuse.V t 0 := by
  rintro ⟨h, -⟩
  have := h id chooser_id
  rw [AbolitionAbuse.V_id, AbolitionAbuse.V_id] at this
  linarith

end Lex.DrawRanges
