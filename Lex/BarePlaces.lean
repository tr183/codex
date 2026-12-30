import Lex.BareRemedy
import Lex.IntlGaps
import Lex.Polities

namespace Lex.BarePlaces

open Finset Contract

variable {W : World} {C : Contract W} {j : C.Level}

theorem reach_by_place_iff : (∃ T : Set Place, ∀ b, b ∈ C.scope j ↔ W.place b ∈ T) ↔
    ∀ b b', W.place b = W.place b' → (b ∈ C.scope j ↔ b' ∈ C.scope j) := by
  constructor
  · rintro ⟨T, h⟩ b b' hp
    rw [h b, h b', hp]
  · intro h
    refine ⟨{p | ∃ b ∈ C.scope j, W.place b = p}, fun b => ⟨fun hb => ⟨b, hb, rfl⟩, ?_⟩⟩
    rintro ⟨b', hb', hp⟩
    exact (h b' b hp).1 hb'

theorem territorial_iff : (∃ terr, International.Territorial C terr) ↔
    ∀ (k : C.Level) b b', W.place b = W.place b' → (b ∈ C.scope k ↔ b' ∈ C.scope k) := by
  constructor
  · rintro ⟨terr, h⟩ k
    exact reach_by_place_iff.1 ⟨terr k, h.scope_eq k⟩
  · intro h
    choose terr hterr using fun k => reach_by_place_iff.2 (h k)
    exact ⟨terr, ⟨hterr⟩⟩

theorem electorate_iff {t : C.Task} {E : Finset W.Being} {b : W.Being} :
    b ∈ Contract.electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ b ∈ C.scope j ∧ W.party b := by
  classical
  unfold Contract.electorate
  exact Finset.mem_filter

theorem electorate_in_territory {T : Set Place} (h : ∀ b, b ∈ C.scope j ↔ W.place b ∈ T) {t : C.Task} {E : Finset W.Being} {b : W.Being} :
    b ∈ Contract.electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ T ∧ W.party b := by
  rw [electorate_iff, h b]

theorem same_place_same_electorate (h : ∀ b b', W.place b = W.place b' → (b ∈ C.scope j ↔ b' ∈ C.scope j)) {t : C.Task}
    {E : Finset W.Being} {b b' : W.Being} (hp : W.place b = W.place b') (hE : b ∈ E) (hE' : b' ∈ E) (ha : b ∈ C.affected t)
    (ha' : b' ∈ C.affected t) (hb : W.party b) (hb' : W.party b') :
    b ∈ Contract.electorate C t j E ↔ b' ∈ Contract.electorate C t j E := by
  rw [electorate_iff, electorate_iff, h b b' hp]
  tauto

theorem colony_task_reached {t : C.Task} {p : Place} (only : ∀ b ∈ C.affected t, W.place b = p)
    (reach : ∀ b, W.place b = p → b ∈ C.scope j) : C.affected t ⊆ C.scope j := fun b hb => reach b (only b hb)

theorem seat_of_in_time {delay : Place → Place → ℝ} {seat site : Place} {resp : ℝ} (inTime : delay seat site ≤ resp)
    (fast : ∀ p, p ≠ site → resp < delay p site) : seat = site := by
  by_contra hne
  exact absurd inTime (not_le.2 (fast _ hne))

theorem colony_decides (V : Levels C) {delay : Place → Place → ℝ} {site : Place} {resp : ℝ} {l : C.Law}
    (hP4 : C.SubsidiaryCapable V.move V.can l) {t : C.Task}
    (inTime : V.can (C.assigned l t) t → delay (V.seat (C.assigned l t)) site ≤ resp) (fast : ∀ p, p ≠ site → resp < delay p site) :
    V.seat (C.assigned l t) = site :=
  seat_of_in_time (inTime (hP4 t).1.2.1) fast

theorem lightDelay_case (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (h : International.LightDelay C V delay site response) {l : C.Law} {t : C.Task} :
    V.can (C.assigned l t) t → delay (V.seat (C.assigned l t)) (site t) ≤ response t := h.can_delay _ t

theorem reversible_meets_rule {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : ∀ b x, bySurrender l b x → ¬ irreversible l b x) : NoSurrenderEnforced C bySurrender irreversible l := fun b x _ => h b x

example {delay : Place → Place → ℝ} {seat mars : Place} (h : delay seat mars ≤ 180) (far : ∀ p, p ≠ mars → 182 ≤ delay p mars) : seat = mars :=
  seat_of_in_time h fun p hp => by linarith [far p hp]

end Lex.BarePlaces
