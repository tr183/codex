import Lex.Mergers
import Lex.CivilGapsII
import Lex.LineageCharter

namespace Lex.CopiesAndStates

open Finset Contract

variable {W W' : World} {C : Contract W} {C' : Contract W'}

theorem last_copy_iff [DecidableEq W.Lineage] [DecidableEq W'.Lineage] (E : LifeEvent C C') {V : Finset W.Being} (hV : ∀ b ∈ V, W.kind b ≠ .animal)
    (hcl : ∀ b ∈ V, ∀ b', W.lineage b' = W.lineage b → b' ∈ V) {A B : W.Lineage} (hAB : A ≠ B) (himg : V.image W.lineage = {A, B})
    {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal) (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V')
    {B' : W'.Lineage} {m : W'.Being} (himg' : V'.image W'.lineage = insert (W'.lineage m) {B'}) :
    ∑ b ∈ V', C'.chance b = ∑ b ∈ V, C.chance b ↔ W'.lineage m ≠ B' := by
  have hh := C.chance_pos E.h
  rw [Mergers.total_after E hV' hcl', Mergers.total_before E hV hcl hAB himg, himg']
  by_cases h : W'.lineage m = B'
  · rw [h, insert_eq_of_mem (mem_singleton_self _), card_singleton]
    push_cast
    exact iff_of_false (fun e => by linarith) (not_not.2 rfl)
  · rw [card_insert_of_notMem (by simpa using h), card_singleton]
    push_cast
    exact iff_of_true (by ring) h

theorem last_copy_one [DecidableEq W'.Lineage] (E : LifeEvent C C') {V' : Finset W'.Being} (hV' : ∀ b ∈ V', W'.kind b ≠ .animal)
    (hcl' : ∀ b ∈ V', ∀ b', W'.lineage b' = W'.lineage b → b' ∈ V') {B' : W'.Lineage} {m : W'.Being} (himg' : V'.image W'.lineage = insert (W'.lineage m) {B'})
    (h : W'.lineage m = B') : ∑ b ∈ V', C'.chance b = C.chance E.h := by
  rw [Mergers.total_after E hV' hcl', himg', h, insert_eq_of_mem (mem_singleton_self _), card_singleton]
  push_cast; ring

structure Saved (W : World) where
  parent : W.Being → Option W.Being
  saved : W.Being → ℕ
  start : W.Being → ℕ
  saved_le : ∀ c, saved c ≤ start c
  lineage_parent : ∀ c p, parent c = some p → W.lineage c = W.lineage p

structure Act (W : World) where
  doer : W.Being
  decided : ℕ
  done : ℕ
  decided_le : decided ≤ done

namespace Saved

variable (S : Saved W) (a : Act W)

def history : CivilGapsII.Timeline W where
  parent := S.parent
  forkTime := S.saved
  lineage_parent := S.lineage_parent

def Answers (c : W.Being) : Prop := S.history.identity.shares (⟨a.doer, a.decided⟩ : CivilGapsII.Timeline.Deed W) c

variable {S a}

theorem answers_iff {c : W.Being} : S.Answers a c ↔ c = a.doer ∨ ∃ p, S.parent c = some p ∧ S.Answers a p ∧ a.decided < S.saved c := by
  constructor
  · intro h
    change S.history.After a.decided a.doer c at h
    cases h with
    | refl => exact Or.inl rfl
    | step h1 h2 h3 => exact Or.inr ⟨_, h2, h1, h3⟩
  · rintro (rfl | ⟨p, h1, h2, h3⟩)
    · exact CivilGapsII.Timeline.After.refl _
    · exact CivilGapsII.Timeline.After.step h2 h1 h3

theorem older_state {c : W.Being} (hc : c ≠ a.doer) (h : S.saved c ≤ a.decided) : ¬ S.Answers a c := fun hs => by
  rcases answers_iff.1 hs with h1 | ⟨_, _, _, h2⟩
  · exact hc h1
  · exact absurd h (not_le.2 h2)

theorem state_with_decision {c p : W.Being} (hp : S.parent c = some p) (h : S.Answers a p) (hd : a.decided < S.saved c) : S.Answers a c :=
  answers_iff.2 (Or.inr ⟨p, hp, h, hd⟩)

theorem started_after {c : W.Being} (hc : c ≠ a.doer) (h : S.Answers a c) : a.decided < S.start c ∧ W.lineage c = W.lineage a.doer := by
  refine ⟨?_, S.history.identity.shares_lineage _ _ h⟩
  rcases answers_iff.1 h with h1 | ⟨_, _, _, h2⟩
  · exact absurd h1 hc
  · exact h2.trans_le (S.saved_le c)

end Saved

theorem Example.dates {p c d : W.Being} (hcp : c ≠ p) (hdp : d ≠ p) (hcd : c ≠ d) (hc : W.lineage c = W.lineage p) (hd : W.lineage d = W.lineage p) :
    ∃ (S : Saved W) (a : Act W), a.doer = p ∧ ¬ S.Answers a c ∧ S.Answers a d ∧
      (∃ T : CivilGapsII.Timeline W, T.forkTime = S.start ∧ T.parent = S.parent ∧ T.identity.shares (⟨p, a.done⟩ : CivilGapsII.Timeline.Deed W) c) ∧
      ¬ S.history.identity.shares (⟨p, a.done⟩ : CivilGapsII.Timeline.Deed W) d := by
  classical
  let S : Saved W :=
    { parent := fun x => if x = c ∨ x = d then some p else none
      saved := fun x => if x = c then 3 else if x = d then 7 else 0
      start := fun _ => 12
      saved_le := fun x => by split_ifs <;> norm_num
      lineage_parent := fun x q h => by
        split_ifs at h with h1
        obtain rfl := Option.some.inj h
        rcases h1 with rfl | rfl
        · exact hc
        · exact hd }
  let a : Act W := ⟨p, 5, 9, by norm_num⟩
  have pc : S.parent c = some p := by simp [S]
  have pd : S.parent d = some p := by simp [S]
  refine ⟨S, a, rfl, Saved.older_state hcp (by simp [S, a]), Saved.state_with_decision pd (Saved.answers_iff.2 (Or.inl rfl)) (by simp [S, a, hcd.symm]), ?_, ?_⟩
  · exact ⟨⟨S.parent, S.start, S.lineage_parent⟩, rfl, rfl, CivilGapsII.Timeline.forked_after_shares (a := ⟨p, 9⟩) pc (by norm_num [S])⟩
  · exact CivilGapsII.Timeline.forked_before_not_shares (a := ⟨p, 9⟩) hdp (by simp [S, Saved.history, hcd.symm])

theorem whole_weight {a n m : ℝ} (h : 0 < n + m) : a / (n + m) + (n + m - a) / (n + m) = 1 := by
  rw [← add_div]; field_simp; ring

theorem turned_iff {a n m z : ℝ} (hn : 0 < n) (hm : 0 ≤ m) : ((n - a) / n < a / n + z ∧ a / (n + m) + z < (n + m - a) / (n + m)) ↔ 1 - 2 * (a / n) < z ∧ z < 1 - 2 * (a / (n + m)) := by
  have h1 : (n - a) / n = 1 - a / n := by field_simp
  have h2 : (n + m - a) / (n + m) = 1 - a / (n + m) := by field_simp
  rw [h1, h2]
  constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

theorem some_ballot_turned {a n m : ℝ} (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) : ∃ z, (n - a) / n < a / n + z ∧ a / (n + m) + z < (n + m - a) / (n + m) := by
  have h : a / (n + m) < a / n := div_lt_div_of_pos_left ha hn (by linarith)
  exact ⟨1 - a / n - a / (n + m), (turned_iff hn hm.le).2 ⟨by linarith, by linarith⟩⟩

theorem ballot : ((1 : ℝ) / 2 + 1 / 4 = 3 / 4 ∧ (2 - 1 : ℝ) / 2 = 1 / 2 ∧ (1 : ℝ) / 3 + 1 / 4 = 7 / 12 ∧ (2 + 1 - 1 : ℝ) / 3 = 2 / 3) ∧
    ((2 - 1 : ℝ) / 2 < 1 / 2 + 1 / 4 ∧ (1 : ℝ) / (2 + 1) + 1 / 4 < (2 + 1 - 1) / (2 + 1)) := by norm_num

end Lex.CopiesAndStates
