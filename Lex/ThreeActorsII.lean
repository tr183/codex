import Lex.Contracts
import Lex.Torts
import Lex.IP
import Lex.Corporations
import Lex.Speech
import Lex.International
import Lex.LongRun
import Lex.Bottlenecks
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.ThreeActorsII

structure Lift {W W' : World} (C : Contract W) (C' : Contract W') where
  e : C.Law → C'.Law
  surj : Function.Surjective e
  feasible : ∀ l, e l ∈ C'.feasible ↔ l ∈ C.feasible
  k : ℝ
  k_pos : 0 < k
  c : ℕ → (ℝ → ℝ) → ℝ
  value : ∀ T φ l, C'.value T φ (e l) = k * C.value T φ l + c T φ

namespace Lift

variable {W W' : World} {C : Contract W} {C' : Contract W'} (h : Lift C C')

def toGeneral : General.Lift C C' := General.Lift.ofAffine h.e h.surj h.feasible h.k h.k_pos h.c h.value

theorem le_iff (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    C'.value T φ (h.e l) ≤ C'.value T φ (h.e l') ↔ C.value T φ l ≤ C.value T φ l' :=
  h.toGeneral.le_iff T φ l l'

theorem lt_iff (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    C'.value T φ (h.e l) < C'.value T φ (h.e l') ↔ C.value T φ l < C.value T φ l' :=
  h.toGeneral.lt_iff T φ l l'

theorem prefers_iff (l l' : C.Law) : C'.Prefers (h.e l) (h.e l') ↔ C.Prefers l l' :=
  h.toGeneral.prefers_iff l l'

theorem superior_iff (l l' : C.Law) : C'.Superior (h.e l) (h.e l') ↔ C.Superior l l' :=
  h.toGeneral.superior_iff l l'

theorem justified_iff (l : C.Law) : C'.Justified (h.e l) ↔ C.Justified l :=
  h.toGeneral.justified_iff l

theorem justifiedWithin_iff (S : Set C.Law) (S' : Set C'.Law) (hS : ∀ l, h.e l ∈ S' ↔ l ∈ S) (l : C.Law) :
    C'.JustifiedWithin S' (h.e l) ↔ C.JustifiedWithin S l :=
  h.toGeneral.justifiedWithin_iff S S' hS l

end Lift

abbrev ext (W : World) : World where
  Being := W.Being ⊕ ℕ
  Entity := W.Entity
  kind := Sum.elim W.kind fun _ => .human
  substrate := Sum.elim W.substrate fun _ => .body
  place := Sum.elim W.place fun _ => .earth
  gen := Sum.elim W.gen id
  sentient := Sum.elim W.sentient fun _ => True
  party := Sum.elim W.party fun _ => True
  actor := Sum.elim W.actor fun _ => True
  members e := Sum.inl '' W.members e
  Right := W.Right
  capable := Sum.elim W.capable fun _ _ => False
  Liberty := W.Liberty
  Lineage := W.Lineage ⊕ ℕ
  lineage := Sum.map W.lineage id
  lives := by
    rintro (b | n)
    · exact W.lives b
    · trivial
  entity_backed e := (W.entity_backed e).image _
  animal_sentient := by
    rintro (b | n) h
    · exact W.animal_sentient b h
    · exact trivial
  animal_not_party := by
    rintro (b | n) h
    · exact W.animal_not_party b h
    · simp at h
  earth_now := by
    rintro (b | n) h
    · exact W.earth_now b h
    · rfl
  finite_upto T := by
    refine (((W.finite_upto T).image Sum.inl).union ((Set.finite_Iic T).image Sum.inr)).subset ?_
    rintro (b | n) hb
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ⟨n, hb, rfl⟩
  lineage_kind := by
    rintro (b | n) (b' | n') h
    · exact W.lineage_kind b b' (Sum.inl.inj h)
    · cases h
    · cases h
    · rfl
  finite_lineage := by
    rintro (L | m)
    · refine ((W.finite_lineage L).image Sum.inl).subset ?_
      rintro (b | n) hb
      · exact ⟨b, Sum.inl.inj hb, rfl⟩
      · cases hb
    · refine (Set.finite_singleton (Sum.inr m : W.Being ⊕ ℕ)).subset ?_
      rintro (b | n) hb
      · cases hb
      · rw [Set.mem_singleton_iff, show n = m from Sum.inr.inj hb]
  lineage_single := by
    rintro (b | n) (b' | n') h hk
    · exact congrArg Sum.inl (W.lineage_single b b' (Sum.inl.inj h) hk)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)

theorem upto_ext (W : World) (T : ℕ) : (ext W).upto T = (W.upto T).disjSum (range (T + 1)) := by
  ext b
  rcases b with b | n
  · rw [World.mem_upto, Finset.inl_mem_disjSum, World.mem_upto]
    rfl
  · rw [World.mem_upto, Finset.inr_mem_disjSum, Finset.mem_range, Nat.lt_succ_iff]
    rfl

variable {W : World}

theorem standing_pos (C : Contract W) (p : W.Being) : 0 < C.standing (W.lineage p) := by
  rw [← C.standing_split]
  exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨p, by simp⟩

open Classical in

noncomputable abbrev g3 (C : Contract W)
    (hhalf : ∀ b, W.actor b → 2 * C.pBad b = ∑ s ∈ C.states, C.prob s)
    (p₀ : W.Being) (hp₀ : W.kind p₀ = .human) (s₀ : C.State) : Contract (ext W) where
  Law := C.Law
  feasible := C.feasible
  State := C.State × Fin 3
  states := C.states ×ˢ univ
  mem_states s := mem_product.2 ⟨C.mem_states _, mem_univ _⟩
  prob s := C.prob s.1
  prob_pos s := C.prob_pos s.1
  bad s := Sum.elim (fun b => s.2 ≠ 2 ∧ C.bad s.1 b) fun _ => s.2 = 2
  bad_actor := by
    rintro s (b | n) h
    · exact C.bad_actor s.1 b h.2
    · exact trivial
  some_bad s := by
    by_cases hj : s.2 = 2
    · exact ⟨Sum.inr 0, hj⟩
    · obtain ⟨b, hb⟩ := C.some_bad s.1
      exact ⟨Sum.inl b, hj, hb⟩
  some_good s := by
    by_cases hj : s.2 = 2
    · obtain ⟨b, hb, -⟩ := C.some_good s.1
      exact ⟨Sum.inl b, hb, fun h => h.1 hj⟩
    · exact ⟨Sum.inr 0, trivial, hj⟩
  bad_possible := by
    rintro (b | n) hb
    · obtain ⟨⟨s, hs⟩, -⟩ := C.bad_possible b hb
      exact ⟨⟨(s, 0), show (0 : Fin 3) ≠ 2 from by decide, hs⟩, ⟨(s, 2), fun h => h.1 rfl⟩⟩
    · exact ⟨⟨(s₀, 2), rfl⟩, ⟨(s₀, 0), show ¬ ((0 : Fin 3) = 2) from by decide⟩⟩
  chance := Sum.elim C.chance fun _ => C.standing (W.lineage p₀)
  chance_pos := by
    rintro (b | n)
    · exact C.chance_pos b
    · exact standing_pos C p₀
  standing := Sum.elim C.standing fun _ => C.standing (W.lineage p₀)
  standing_split := by
    rintro (L | m)
    · have e : ((ext W).finite_lineage (Sum.inl L)).toFinset = (W.finite_lineage L).toFinset.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext b
        rcases b with b | n
        · simp
        · simp
      rw [e, Finset.sum_map]
      exact C.standing_split L
    · have e : ((ext W).finite_lineage (Sum.inr m)).toFinset = {Sum.inr m} := by
        ext b
        rcases b with b | n
        · simp
        · simp
      rw [e, Finset.sum_singleton]
      rfl
  copies_equal := by
    rintro (b | n) (b' | n') h
    · exact C.copies_equal b b' (Sum.inl.inj h)
    · cases h
    · cases h
    · rfl
  persons_equal := by
    have hp : W.kind p₀ ≠ .animal := by rw [hp₀]; decide
    rintro (b | n) (b' | n') hb hb'
    · exact C.persons_equal b b' hb hb'
    · exact C.persons_equal b p₀ hb hp
    · exact C.persons_equal p₀ b' hp hb'
    · rfl
  animal_lower := by
    rintro (b | n) (b' | n') hb hb'
    · exact C.animal_lower b b' hb hb'
    · exact C.animal_lower b p₀ hb hp₀
    · simp at hb
    · simp at hb
  welfare l s := Sum.elim (C.welfare l s.1) fun _ => 0
  suffering l s := Sum.elim (C.suffering l s.1) fun _ => 0
  share l s := Sum.elim (C.share l s.1) fun _ => 0
  good := Sum.elim C.good fun _ _ _ => 0
  env l s := C.env l s.1
  use l s := C.use l s.1
  regen := C.regen
  suffering_nonneg := by
    rintro l s (b | n)
    · exact C.suffering_nonneg l s.1 b
    · exact le_rfl
  suffering_sentient := by
    rintro l s (b | n) h
    · exact C.suffering_sentient l s.1 b h
    · rfl
  consents l s := Sum.elim (C.consents l s.1) fun _ => False
  consents_party := by
    rintro l s (b | n) h
    · exact C.consents_party l s.1 b h
    · exact h.elim
  welfare_eq := by
    rintro l s (b | n)
    · exact C.welfare_eq l s.1 b
    · simp
  good_mono_share := by
    rintro (b | n) e
    · exact C.good_mono_share b e
    · exact monotone_const
  good_mono_env := by
    rintro (b | n) x
    · exact C.good_mono_env b x
    · exact monotone_const
  use_nonneg l s := C.use_nonneg l s.1
  env_nonneg l s := C.env_nonneg l s.1
  env_step l s := C.env_step l s.1
  regen_mono := C.regen_mono
  share_nonneg := by
    rintro l s (b | n)
    · exact C.share_nonneg l s.1 b
    · exact le_rfl
  budget l s p n g hg := by
    rw [← Finset.sum_preimage Sum.inl g Sum.inl_injective.injOn _ (by
      rintro (b | m) _ hb
      · exact absurd ⟨b, rfl⟩ hb
      · rfl)]
    exact C.budget l s.1 p n _ fun b hb => hg (Sum.inl b) (Finset.mem_preimage.1 hb)
  Action := C.Action
  act l s := Sum.elim (C.act l s.1) fun _ => C.act l s.1 p₀
  payoffIf l s := Sum.elim (fun b a => C.payoffIf l s.1 b a - C.malice l s.1 b +
    if s.2 = 2 then 0 else C.malice l s.1 b) fun _ _ => 0
  malice l s := Sum.elim (fun b => if s.2 = 2 then 0 else C.malice l s.1 b) fun _ => 0
  malice_nonneg := by
    rintro l s (b | n)
    · show 0 ≤ (if s.2 = 2 then 0 else C.malice l s.1 b)
      split_ifs
      · exact le_rfl
      · exact C.malice_nonneg l s.1 b
    · exact le_rfl
  malice_good := by
    rintro l s (b | n) h
    · show (if s.2 = 2 then 0 else C.malice l s.1 b) = 0
      split_ifs with hj
      · rfl
      · exact C.malice_good l s.1 b fun hb => h ⟨hj, hb⟩
    · rfl
  payoff_act := by
    rintro l s (b | n)
    · show C.payoffIf l s.1 b (C.act l s.1 b) - C.malice l s.1 b + (if s.2 = 2 then 0 else C.malice l s.1 b) =
        C.welfare l s.1 b + (if s.2 = 2 then 0 else C.malice l s.1 b)
      rw [C.payoff_act]
      ring
    · show (0 : ℝ) = 0 + 0
      simp
  selfish s := Sum.elim (C.selfish s.1) fun _ => True
  self_interest := by
    rintro l s (b | n) hb hs a
    · show C.payoffIf l s.1 b a - C.malice l s.1 b + _ ≤ C.payoffIf l s.1 b (C.act l s.1 b) - C.malice l s.1 b + _
      linarith [C.self_interest l s.1 b hb hs a]
    · exact le_rfl
  mostly_selfish := by
    have hM : 0 < ∑ s ∈ C.states, C.prob s :=
      Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
    rintro (b | n) hb
    · have e : (C.states ×ˢ univ).filter
          (fun x : C.State × Fin 3 => Sum.elim (C.selfish x.1) (fun _ => True) (Sum.inl b : W.Being ⊕ ℕ)) =
          (C.states.filter fun s => C.selfish s b) ×ˢ (univ : Finset (Fin 3)) := by
        ext x
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter]
        simp
      rw [e, Finset.sum_product, Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have h := C.mostly_selfish b hb
      push_cast
      linarith
    · have e : (C.states ×ˢ univ).filter
          (fun x : C.State × Fin 3 => Sum.elim (C.selfish x.1) (fun _ => True) (Sum.inr n : W.Being ⊕ ℕ)) =
          C.states ×ˢ univ := by
        ext x
        rw [Finset.mem_filter]
        simp [C.mem_states]
      rw [e]
      have : 0 < ∑ x ∈ C.states ×ˢ (univ : Finset (Fin 3)), C.prob x.1 :=
        Finset.sum_pos (fun x _ => C.prob_pos x.1) ⟨(s₀, 0), by simp [C.mem_states]⟩
      linarith
  holds l := Sum.elim (C.holds l) fun _ _ => False
  free l := Sum.elim (C.free l) fun _ _ => True
  Measure := C.Measure
  inForce := C.inForce
  without := C.without
  without_feasible := C.without_feasible
  Office := C.Office
  Act := C.Act
  coercive := C.coercive
  checks := C.checks
  needs := C.needs
  power l s d := Sum.elim (Sum.elim (fun b => C.power l s.1 d (.inl b)) fun _ => 0) fun e => C.power l s.1 d (.inr e)
  power_nonneg := by
    rintro l s d ((b | n) | e)
    · exact C.power_nonneg l s.1 d _
    · exact le_rfl
    · exact C.power_nonneg l s.1 d _
  power_total l s d H := by
    have hinj : Function.Injective (Sum.map (Sum.inl : W.Being → W.Being ⊕ ℕ) (id : W.Entity → W.Entity)) :=
      Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
    rw [← Finset.sum_preimage _ H hinj.injOn _ (by
      rintro ((b | m) | e) _ hx
      · exact absurd ⟨Sum.inl b, rfl⟩ hx
      · rfl
      · exact absurd ⟨Sum.inr e, rfl⟩ hx)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (C.power_total l s.1 d (H.preimage _ hinj.injOn))
    rcases x with b | e <;> rfl
  Level := C.Level
  Task := C.Task
  smaller := C.smaller
  scope j := Sum.inl '' C.scope j
  affected t := Sum.inl '' C.affected t
  able := C.able
  assigned := C.assigned
  smaller_scope j k h := Set.image_mono (C.smaller_scope j k h)
  smaller_irrefl := C.smaller_irrefl
  able_scope j t h := Set.image_mono (C.able_scope j t h)

section G3

variable (C : Contract W) (hhalf : ∀ b, W.actor b → 2 * C.pBad b = ∑ s ∈ C.states, C.prob s)
  (p₀ : W.Being) (hp₀ : W.kind p₀ = .human) (s₀ : C.State)

theorem g3_welfare_inl (l : C.Law) (s : C.State × Fin 3) (b : W.Being) :
    (g3 C hhalf p₀ hp₀ s₀).welfare l s (Sum.inl b) = C.welfare l s.1 b := rfl

theorem g3_welfare_inr (l : C.Law) (s : C.State × Fin 3) (n : ℕ) :
    (g3 C hhalf p₀ hp₀ s₀).welfare l s (Sum.inr n) = 0 := rfl

theorem g3_bad_inl (s : C.State × Fin 3) (b : W.Being) :
    (g3 C hhalf p₀ hp₀ s₀).bad s (Sum.inl b) ↔ s.2 ≠ 2 ∧ C.bad s.1 b := Iff.rfl

theorem g3_bad_inr (s : C.State × Fin 3) (n : ℕ) : (g3 C hhalf p₀ hp₀ s₀).bad s (Sum.inr n) ↔ s.2 = 2 := Iff.rfl

open Classical in

theorem g3_equalBadChance : (g3 C hhalf p₀ hp₀ s₀).EqualBadChance := by
  have key : ∀ b, (ext W).actor b → ∑ x ∈ (C.states ×ˢ univ).filter
      (fun x : C.State × Fin 3 => Sum.elim (fun b => x.2 ≠ 2 ∧ C.bad x.1 b) (fun _ => x.2 = 2) b), C.prob x.1 =
      ∑ s ∈ C.states, C.prob s := by
    rintro (b | n) hb
    · rw [← hhalf b hb, Contract.pBad, Finset.sum_filter, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Sum.elim_inl, Fin.sum_univ_three]
      by_cases hs : C.bad s b <;> simp [hs]
      ring
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Fin.sum_univ_three]
  intro b b' hb hb'
  exact (key b hb).trans (key b' hb').symm

open Classical in

theorem g3_badMinority : BadMinority (g3 C hhalf p₀ hp₀ s₀) := by
  have hM : 0 < ∑ s ∈ C.states, C.prob s := Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  have htot : ∑ x ∈ (g3 C hhalf p₀ hp₀ s₀).states, (g3 C hhalf p₀ hp₀ s₀).prob x = 3 * ∑ s ∈ C.states, C.prob s := by
    show ∑ x ∈ C.states ×ˢ univ, C.prob x.1 = _
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    norm_num
  refine ⟨fun b hb => ?_⟩
  have hb' := g3_equalBadChance C hhalf p₀ hp₀ s₀ b (Sum.inr 0) hb trivial
  have hr : Contract.pBad (g3 C hhalf p₀ hp₀ s₀) (Sum.inr 0) = ∑ s ∈ C.states, C.prob s := by
    rw [Contract.pBad, Finset.sum_filter]
    show ∑ x ∈ C.states ×ˢ univ, (if Sum.elim (fun b => x.2 ≠ 2 ∧ C.bad x.1 b) (fun _ => x.2 = 2)
      (Sum.inr 0 : W.Being ⊕ ℕ) then C.prob x.1 else 0) = _
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Fin.sum_univ_three]
  have hp : Contract.pBad (g3 C hhalf p₀ hp₀ s₀) b = Contract.pBad (g3 C hhalf p₀ hp₀ s₀) (Sum.inr 0) := hb'
  rw [hp, hr, htot]
  linarith

theorem g3_value (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    (g3 C hhalf p₀ hp₀ s₀).value T φ l = 3 * C.value T φ l +
      3 * ∑ s ∈ C.states, ∑ _n ∈ range (T + 1), C.prob s * C.standing (W.lineage p₀) * φ 0 := by
  show ∑ x ∈ C.states ×ˢ univ, ∑ b ∈ (ext W).upto T, C.prob x.1 *
      Sum.elim C.chance (fun _ => C.standing (W.lineage p₀)) b *
      φ (Sum.elim (C.welfare l x.1) (fun _ => (0 : ℝ)) b) = _
  rw [upto_ext, Finset.sum_product]
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Contract.value, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  ring

noncomputable def g3Lift : Lift C (g3 C hhalf p₀ hp₀ s₀) where
  e l := l
  surj l := ⟨l, rfl⟩
  feasible _ := Iff.rfl
  k := 3
  k_pos := by norm_num
  c T φ := 3 * ∑ s ∈ C.states, ∑ _n ∈ range (T + 1), C.prob s * C.standing (W.lineage p₀) * φ 0
  value T φ l := g3_value C hhalf p₀ hp₀ s₀ T φ l

theorem g3_superior_iff (l l' : C.Law) : (g3 C hhalf p₀ hp₀ s₀).Superior l l' ↔ C.Superior l l' :=
  (g3Lift C hhalf p₀ hp₀ s₀).superior_iff l l'

theorem g3_justified_iff (l : C.Law) : (g3 C hhalf p₀ hp₀ s₀).Justified l ↔ C.Justified l :=
  (g3Lift C hhalf p₀ hp₀ s₀).justified_iff l

theorem g3_justifiedWithin_iff (S : Set C.Law) (l : C.Law) :
    (g3 C hhalf p₀ hp₀ s₀).JustifiedWithin S l ↔ C.JustifiedWithin S l :=
  (g3Lift C hhalf p₀ hp₀ s₀).justifiedWithin_iff S S (fun _ => Iff.rfl) l

theorem g3_paretoBetter_iff (l' l : C.Law) :
    (g3 C hhalf p₀ hp₀ s₀).ParetoBetter l' l ↔ C.ParetoBetter l' l := by
  constructor
  · rintro ⟨hle, s, b, hlt⟩
    refine ⟨fun s b => hle (s, 0) (Sum.inl b), ?_⟩
    rcases b with b | n
    · exact ⟨s.1, b, hlt⟩
    · exact absurd hlt (lt_irrefl _)
  · rintro ⟨hle, s, b, hlt⟩
    refine ⟨?_, (s, 0), Sum.inl b, hlt⟩
    rintro s (b | n)
    · exact hle s.1 b
    · exact le_rfl

theorem g3_freestJustified_iff (l : C.Law) :
    (g3 C hhalf p₀ hp₀ s₀).FreestJustified l ↔ C.FreestJustified l := by
  unfold Contract.FreestJustified
  simp only [g3_justified_iff]
  constructor
  · rintro ⟨hj, h⟩
    refine ⟨hj, fun l' hl' hsub c y hc => h l' hl' ?_ (Sum.inl c) y hc⟩
    rintro (c' | n) y' hy'
    · exact hsub c' y' hy'
    · trivial
  · rintro ⟨hj, h⟩
    refine ⟨hj, fun l' hl' hsub c y hc => ?_⟩
    rcases c with c | n
    · exact h l' hl' (fun c' y' hy' => hsub (Sum.inl c') y' hy') c y hc
    · trivial

def liftRel {L Y : Type} (R : L → W.Being → Y → Prop) : L → W.Being ⊕ ℕ → Y → Prop :=
  fun l => Sum.elim (R l) fun _ _ => False

theorem g3_noSurrender_iff (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) :
    Contract.NoSurrenderEnforced (g3 C hhalf p₀ hp₀ s₀) (liftRel bySurrender) (liftRel irreversible) l ↔
      Contract.NoSurrenderEnforced C bySurrender irreversible l := by
  unfold Contract.NoSurrenderEnforced
  constructor
  · intro h b x hf hb
    exact h (Sum.inl b) x hf hb
  · rintro h (b | n) x hf hb
    · exact h b x hf hb
    · exact hb.elim

theorem g3_justifiedWithin_noSurrender_iff (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (l : C.Law) :
    (g3 C hhalf p₀ hp₀ s₀).JustifiedWithin
        {l | Contract.NoSurrenderEnforced (g3 C hhalf p₀ hp₀ s₀) (liftRel bySurrender) (liftRel irreversible) l} l ↔
      C.JustifiedWithin {l | Contract.NoSurrenderEnforced C bySurrender irreversible l} l :=
  (g3Lift C hhalf p₀ hp₀ s₀).justifiedWithin_iff _ _
    (fun l => g3_noSurrender_iff C hhalf p₀ hp₀ s₀ bySurrender irreversible l) l

end G3

namespace Contracts

open Lex.Contracts.Small

theorem half_mk {L : Type} {feas : Set L} {w : L → S4 → B3 → ℝ} {fr : L → B3 → Unit → Prop} :
    ∀ b, world3.actor b → 2 * Contract.pBad (mk L feas w fr) b = ∑ s ∈ (mk L feas w fr).states, (mk L feas w fr).prob s := by
  intro b hb
  simp only [Contract.pBad, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases b
  · norm_num [bad3]
  · norm_num [bad3]
  · exact absurd rfl hb

noncomputable abbrev trustG := g3 trustM half_mk 0 (by decide) (0, 0)

noncomputable abbrev trustG' := g3 trustM' half_mk 0 (by decide) (0, 0)

noncomputable abbrev remG (F : Set RLaw) := g3 (remM F) half_mk 0 (by decide) (0, 0)

noncomputable abbrev fraudG := g3 fraudM half_mk 0 (by decide) (0, 0)

noncomputable abbrev termsG := g3 termsM half_mk 0 (by decide) (0, 0)

noncomputable abbrev termsG' := g3 termsM' half_mk 0 (by decide) (0, 0)

noncomputable abbrev surG (F : Set SLaw) := g3 (surM F) half_mk 0 (by decide) (0, 0)

theorem trust_world_G3 : BadMinority trustG ∧ ¬ trustG.Justified .none ∧
    trustG.ParetoBetter .expectation .restitution ∧ trustG.ParetoBetter .expectation .none ∧
    trustG.Justified .expectation := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_paretoBetter_iff]
  exact trust_world

theorem trust_world_malice_G3 : BadMinority trustG' ∧ ¬ trustG'.Justified .none ∧
    ¬ trustG'.Superior .expectation .none := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact trust_world_malice

theorem remedies_G3 : BadMinority (remG Set.univ) ∧
    (remG {.expectation, .restitution}).Justified .expectation ∧
    (remG {.expectation, .restitution}).Justified .restitution ∧
    ¬ (remG Set.univ).Justified .restitution ∧ ¬ (remG Set.univ).Justified .specific := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨remedies_without_compensation.1, remedies_without_compensation.2, remedies_with_compensation.1,
    remedies_with_compensation.2⟩

theorem fraud_world_G3 : BadMinority fraudG ∧ ¬ fraudG.Justified .enforce ∧ fraudG.Justified .voidable := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact fraud_world.2

theorem terms_world_G3 : BadMinority termsG ∧ Lex.Contracts.ExploitativeTerm termsG (Sum.inl 1) (Sum.inl 0) 1 2 .all .veil ∧
    ¬ termsG.Justified .all ∧ ¬ termsG.Justified .none ∧ termsG.Justified .veil := by
  obtain ⟨hT, h1, h2, h3⟩ := terms_world
  refine ⟨g3_badMinority _ _ _ _ _, ⟨fun s => hT.drafter s.1, fun s => hT.reader s.1, fun s => hT.weaker s.1, ?_⟩,
    ?_⟩
  · rintro s (b | n) hx hy
    · exact hT.rest s.1 b (fun h => hx (congrArg Sum.inl h)) fun h => hy (congrArg Sum.inl h)
    · exact le_rfl
  · simp only [g3_justified_iff]
    exact ⟨h1, h2, h3⟩

theorem terms_weaker_needed_G3 : BadMinority termsG' ∧ termsG'.Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  rw [g3_justified_iff]
  exact terms_weaker_needed.2.2.2

theorem surrender_world_G3 : BadMinority (surG Set.univ) ∧ ¬ (surG Set.univ).Justified .compel ∧
    (surG Set.univ).FreestJustified .exit ∧ (surG Set.univ).FreestJustified .void ∧
    (surG Set.univ).JustifiedWithin
      {l | Contract.NoSurrenderEnforced (surG Set.univ) (liftRel sBy) (liftRel sIrr) l} .exit ∧
    (surG Set.univ).JustifiedWithin
      {l | Contract.NoSurrenderEnforced (surG Set.univ) (liftRel sBy) (liftRel sIrr) l} .void ∧
    ¬ Contract.NoSurrenderEnforced (surG Set.univ) (liftRel sBy) (liftRel sIrr) .compel := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := surrender_world
  refine ⟨g3_badMinority _ _ _ _ _, (g3_justified_iff _ _ _ _ _ _).not.2 h1, (g3_freestJustified_iff _ _ _ _ _ _).2 h2,
    (g3_freestJustified_iff _ _ _ _ _ _).2 h3, (g3_justifiedWithin_noSurrender_iff _ _ _ _ _ _ _ _).2 h4,
    (g3_justifiedWithin_noSurrender_iff _ _ _ _ _ _ _ _).2 h5, (g3_noSurrender_iff _ _ _ _ _ _ _ _).not.2 h6⟩

theorem irreversible_world_G3 : BadMinority (surG {.compel, .void}) ∧
    (surG {.compel, .void}).Justified .compel ∧ (surG {.compel, .void}).Justified .void ∧
    (surG {.compel, .void}).FreestJustified .void ∧ ¬ (surG {.compel, .void}).FreestJustified .compel ∧
    (surG {.compel, .void}).JustifiedWithin
      {l | Contract.NoSurrenderEnforced (surG {.compel, .void}) (liftRel sBy) (liftRel sIrr) l} .void ∧
    ¬ Contract.NoSurrenderEnforced (surG {.compel, .void}) (liftRel sBy) (liftRel sIrr) .compel := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := irreversible_world
  refine ⟨g3_badMinority _ _ _ _ _, (g3_justified_iff _ _ _ _ _ _).2 h1, (g3_justified_iff _ _ _ _ _ _).2 h2,
    (g3_freestJustified_iff _ _ _ _ _ _).2 h3, (g3_freestJustified_iff _ _ _ _ _ _).not.2 h4,
    (g3_justifiedWithin_noSurrender_iff _ _ _ _ _ _ _ _).2 h5, (g3_noSurrender_iff _ _ _ _ _ _ _ _).not.2 h6⟩

end Contracts

namespace Torts

open Lex.Torts.Models

theorem half_econ {L : Type} {w : L → Fin 4 → B3 → ℝ} {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200}
    {pc : L → B3 → Fin 2 → ℝ} {care : L → B3 → Fin 2} {hbr : ∀ l b a, pc l b (care l b) ≤ pc l b a} :
    ∀ b, world.actor b → 2 * Contract.pBad (econ L w hw pc care hbr) b =
      ∑ s ∈ (econ L w hw pc care hbr).states, (econ L w hw pc care hbr).prob s := by
  intro b _
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_four]
  fin_cases b <;> norm_num [badM]

noncomputable abbrev modelAG := g3 modelA half_econ 0 (by decide) 0
noncomputable abbrev modelBG := g3 modelB half_econ 0 (by decide) 0
noncomputable abbrev modelCG := g3 modelC half_econ 0 (by decide) 0
noncomputable abbrev modelDG := g3 modelD half_econ 0 (by decide) 0

theorem modelA_G3 : BadMinority modelAG ∧ modelAG.Superior true false ∧ ¬ modelAG.Justified false ∧
    modelAG.Justified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact ⟨modelA_noLiability.1, modelA_noLiability.2, modelA_justified⟩

theorem modelB_G3 : BadMinority modelBG ∧ modelBG.Justified false ∧ modelBG.Justified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨modelB_none_justified, modelB_insured_justified⟩

theorem modelC_G3 : BadMinority modelCG ∧ modelCG.Superior true false ∧ ¬ modelCG.Justified false ∧
    modelCG.Justified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact ⟨modelC_controller.1, modelC_controller.2, modelC_justified⟩

theorem modelD_G3 : BadMinority modelDG ∧ modelDG.Superior true false ∧ ¬ modelDG.Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact modelD_uninsured

end Torts

namespace IP

open Lex.IP Lex.IP.Models

theorem half_polC {Θ : Type} {F : Set (Θ × Box)} {cr : B4} {ret : Θ → ℝ} {cost : ℝ} {fr : Θ → B4 → Prop} :
    ∀ b, world.actor b → 2 * Contract.pBad (polC Θ F cr ret cost fr) b =
      ∑ s ∈ (polC Θ F cr ret cost fr).states, (polC Θ F cr ret cost fr).prob s := by
  intro b _
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases b <;> norm_num [badM]

noncomputable abbrev C1G := g3 C1 half_polC 0 (by decide) 0
noncomputable abbrev CN1G := g3 CN1 half_polC 0 (by decide) 0
noncomputable abbrev CN2G := g3 CN2 half_polC 0 (by decide) 0
noncomputable abbrev C2G := g3 C2 half_polC 0 (by decide) 0
noncomputable abbrev C3G (wh wa : Work) := g3 (C3 wh wa) half_polC 0 (by decide) 0
noncomputable abbrev C4G (w : Work) (ex : ℝ) := g3 (C4 w ex) half_polC 0 (by decide) 0

theorem m1_G3 : BadMinority C1G ∧ C1G.Justified (eqL hg1 (1 / 2)) ∧
    (∀ l : C1G.Law, C1G.Justified l → l.1 = 1 / 2) ∧ ¬ C1G.Justified (ipL hg1 0) ∧ ¬ C1G.Justified (ipL hg1 1) := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨m1_exists, fun l h => m1_justified_term h, m1_zero_not_justified, m1_perpetual_not_justified⟩

theorem n1_G3 : BadMinority CN1G ∧ CN1G.Justified (ipL hgN1 1) ∧ CN1G.Justified (ipL hgN1 (1 / 2)) ∧
    ¬ CN1G.Justified (ipL hgN1 0) := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨n1_perpetual_justified, n1_least_justified, n1_zero_not_justified⟩

theorem n2_G3 : BadMinority CN2G ∧ CN2G.Justified (ipL hg2 0) := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  rw [g3_justified_iff]
  exact n2_zero_justified.2

theorem m2_G3 : BadMinority C2G ∧ C2G.Justified (eqL hg3 (1 / 4)) ∧
    ∀ l : C2G.Law, C2G.Justified l → l.1 = 1 / 4 := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨m2_exists, fun l h => m2_justified_term h⟩

theorem m3_G3 {wh wa : Work} (hh : Small wh) (ha : Small wa) (uh : wh.UniqueOpt) (ua : wa.UniqueOpt) :
    BadMinority (C3G wh wa) ∧ (C3G wh wa).Justified (eqL (g4_bounded hh ha) fun i => (wk2 wh wa i).least) ∧
    ∀ l : (C3G wh wa).Law, (C3G wh wa).Justified l → l.1 0 = wh.least ∧ l.1 1 = wa.least := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨m3_exists hh ha uh ua, fun l h => m3_terms hh ha uh ua h⟩

theorem m4_G3 : BadMinority (C4G wNeed 1) ∧ (∀ l : (C4G wNeed (1 / 4)).Law, (C4G wNeed (1 / 4)).Justified l → l.1 = false) ∧
    ∀ l : (C4G wNeed 1).Law, (C4G wNeed 1).Justified l → l.1 = true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨fun l h => m4_prize h, fun l h => m4_right h⟩

theorem models_G3 : BadMinority C1G ∧ C1G.Justified (eqL hg1 (1 / 2)) ∧ ¬ C1G.Justified (ipL hg1 0) ∧
    ¬ C1G.Justified (ipL hg1 1) ∧ CN1G.Justified (ipL hgN1 1) :=
  ⟨m1_G3.1, m1_G3.2.1, m1_G3.2.2.2.1, m1_G3.2.2.2.2, n1_G3.2.1⟩

end IP

namespace Corporations

open Lex.Corporations.Models

theorem half_mk {wf : Bool → Fin 2 → Fin 2 → ℝ} {h0 : ∀ l s b, 0 ≤ wf l s b} {h50 : ∀ l s b, wf l s b ≤ 50} :
    ∀ b, world2.actor b → 2 * Contract.pBad (mk wf h0 h50) b = ∑ s ∈ (mk wf h0 h50).states, (mk wf h0 h50).prob s := by
  intro b _
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases b <;> norm_num

noncomputable abbrev cVG := g3 cV half_mk 0 rfl 0
noncomputable abbrev cPG := g3 cP half_mk 0 rfl 0
noncomputable abbrev cPoolG := g3 cPool half_mk 0 rfl 0
noncomputable abbrev cAG := g3 cA half_mk 0 rfl 0
noncomputable abbrev cTG := g3 cT half_mk 0 rfl 0

theorem models_G3 : (BadMinority cVG ∧ cVG.Superior true false ∧ cVG.Justified true ∧ ¬ cVG.Justified false) ∧
    (BadMinority cPG ∧ cPG.Superior true false) ∧ (BadMinority cPoolG ∧ cPoolG.Superior true false) ∧
    (BadMinority cAG ∧ cAG.Superior true false) ∧ (BadMinority cTG ∧ ¬ cTG.Justified false) := by
  refine ⟨⟨g3_badMinority _ _ _ _ _, ?_⟩, ⟨g3_badMinority _ _ _ _ _, ?_⟩, ⟨g3_badMinority _ _ _ _ _, ?_⟩,
    ⟨g3_badMinority _ _ _ _ _, ?_⟩, ⟨g3_badMinority _ _ _ _ _, ?_⟩⟩ <;>
    simp only [g3_justified_iff, g3_superior_iff]
  · exact vehicle_consistent.2
  · exact priced_consistent.2
  · exact pool_consistent.2
  · exact agency_consistent.2
  · exact tort_consistent.2.2

end Corporations

namespace Freedom

open Lex.Freedom.Small

theorem half_mk {L : Type} {feas : Set L} {w : L → S4 → B3 → ℝ} {fr : L → B3 → Unit → Prop} :
    ∀ b, world3.actor b → 2 * Contract.pBad (mk L feas w fr) b = ∑ s ∈ (mk L feas w fr).states, (mk L feas w fr).prob s := by
  intro b hb
  simp only [Contract.pBad, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases b
  · norm_num [bad3]
  · norm_num [bad3]
  · exact absurd rfl hb

noncomputable abbrev misuseG (ε : ℝ) := g3 (misuseM ε) half_mk 0 (by decide) (0, 0)
noncomputable abbrev tieG := g3 tieM half_mk 0 (by decide) (0, 0)
noncomputable abbrev riskyG (who : B3) (gG gH cur : ℝ) := g3 (riskyM who gG gH cur) half_mk 0 (by decide) (0, 0)
noncomputable abbrev softG (g k h : ℝ) := g3 (softM g k h) half_mk 0 (by decide) (0, 0)
noncomputable abbrev servG := g3 servM half_mk 0 (by decide) (0, 0)
noncomputable abbrev manipG := g3 manipM half_mk 0 (by decide) (0, 0)
noncomputable abbrev bundG := g3 bundM half_mk 0 (by decide) (0, 0)

theorem misuse_G3 {ε : ℝ} (h1 : ε ≤ 1) : BadMinority (misuseG ε) ∧ (misuseG ε).Justified true ∧
    ¬ (misuseG ε).Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact misuse_justified h1

theorem tie_G3 : BadMinority tieG ∧ tieG.Justified false ∧ tieG.FreestJustified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_freestJustified_iff]
  exact ⟨tie_not_strict.1, tie_freest.1⟩

theorem risky_G3 (who : B3) : BadMinority (riskyG who 4 0 3) ∧ (riskyG who 4 0 3).Justified false ∧
    ¬ (riskyG who 4 0 3).Justified true ∧ (riskyG 0 4 1 2).Justified false ∧ (riskyG 0 4 1 2).Justified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨(risky_justified who).1, (risky_justified who).2, risk_rule.1, risk_rule.2.1⟩

theorem soft_G3 {g k h : ℝ} (hk0 : 0 ≤ k) (hk : k < g) (hkh : k ≤ h) (hh : 0 < h) :
    BadMinority (softG g k h) ∧ (softG g k h).Justified .soft ∧ ¬ (softG g k h).Justified .nothing ∧
      ¬ (softG g k h).Justified .ban := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  obtain ⟨h1, h2, h3, -⟩ := soft_only hk0 hk hkh hh fun _ _ => True
  exact ⟨h1, h2, h3⟩

theorem servitude_G3 : BadMinority servG ∧ servG.Justified true ∧ servG.Justified false ∧
    servG.FreestJustified true ∧
    servG.JustifiedWithin {l | Contract.NoSurrenderEnforced servG (liftRel servSurrender) (liftRel servIrreversible) l}
      true := by
  obtain ⟨h1, h2, -, -, h5, h6, -⟩ := servitude
  exact ⟨g3_badMinority _ _ _ _ _, (g3_justified_iff _ _ _ _ _ _).2 h1, (g3_justified_iff _ _ _ _ _ _).2 h2,
    (g3_freestJustified_iff _ _ _ _ _ _).2 h5, (g3_justifiedWithin_noSurrender_iff _ _ _ _ _ _ _ _).2 h6⟩

theorem manipulation_G3 : BadMinority manipG ∧ manipG.Justified .restrict ∧ ¬ manipG.Justified .allow ∧
    ¬ manipG.Justified .bar := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨manipulation.1, manipulation.2.1, manipulation.2.2.1⟩

theorem bundle_G3 : BadMinority bundG ∧ bundG.Justified .curb := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  rw [g3_justified_iff]
  exact bundle.1

theorem models_G3 : BadMinority (misuseG 1) ∧ (misuseG 1).Justified true ∧ ¬ (misuseG 1).Justified false ∧
    servG.FreestJustified true ∧ manipG.Justified .restrict :=
  ⟨(misuse_G3 le_rfl).1, (misuse_G3 le_rfl).2.1, (misuse_G3 le_rfl).2.2, servitude_G3.2.2.2.1, manipulation_G3.2.1⟩

end Freedom

namespace Speech

open Lex.Freedom.Small Lex.Speech.Models

noncomputable abbrev regimeG (feas : Set Regime) (g H : ℝ) := g3 (regimeM feas g H) Freedom.half_mk 0 (by decide) (0, 0)
noncomputable abbrev privG (H D : ℝ) := g3 (privM H D) Freedom.half_mk 0 (by decide) (0, 0)

theorem regime_G3 {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) : BadMinority (regimeG Set.univ g H) ∧
    (regimeG Set.univ g H).Superior .court .censor ∧ (regimeG Set.univ g H).Justified .free ∧
    (regimeG Set.univ g H).Justified .court ∧ ¬ (regimeG Set.univ g H).Justified .censor := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact ⟨court_superior_censor _ _ _, range_justified hH h⟩

theorem needed_G3 : BadMinority (regimeG {.free, .censor} 0 2) ∧ (regimeG {.free, .censor} 0 2).Justified .censor ∧
    (regimeG {.free, .court} 0 0).Justified .court := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨direct_harm_needed.1, interest_needed.1⟩

theorem privacy_G3 {H : ℝ} (hH : 0 < H) : BadMinority (privG H 0) ∧ (privG H 0).Justified true ∧
    ¬ (privG H 0).Justified false ∧ (privG 0 0).Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨(privacy_consistent hH).2.2.1, (privacy_consistent hH).2.2.2, exposure_needed.1⟩

theorem models_G3 : BadMinority (regimeG Set.univ 1 1) ∧ (regimeG Set.univ 1 1).Justified .free ∧
    (regimeG Set.univ 1 1).Justified .court ∧ ¬ (regimeG Set.univ 1 1).Justified .censor := by
  obtain ⟨h0, -, h1, h2, h3⟩ := regime_G3 (g := 1) (H := 1) (by norm_num) (by norm_num)
  exact ⟨h0, h1, h2, h3⟩

end Speech

namespace International

open Lex.International.Models

theorem half_mk {L : Type} {feas : Set L} {w : L → Fin 2 → B4 → ℝ} {fr : L → B4 → Unit → Prop}
    {asg : L → Fin 2 → Fin 3} :
    ∀ b, world4.actor b → 2 * Contract.pBad (mk L feas w fr asg) b =
      ∑ s ∈ (mk L feas w fr asg).states, (mk L feas w fr asg).prob s := by
  intro b _
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases b <;> norm_num [bad4]

noncomputable abbrev climG (feas : Set (Fin 3)) := g3 (climC feas) half_mk 0 (by decide) 0
noncomputable abbrev tradeG := g3 tradeC half_mk 0 (by decide) 0
noncomputable abbrev tradeUG := g3 tradeUC half_mk 0 (by decide) 0
noncomputable abbrev migG (w : Bool → Fin 2 → B4 → ℝ) := g3 (migC w) half_mk 0 (by decide) 0
noncomputable abbrev secG (cost : ℝ) := g3 (secC cost) half_mk 0 (by decide) 0
noncomputable abbrev warG := g3 warC half_mk 0 (by decide) 0
noncomputable abbrev colonyG (feas : Set (Fin 2 → Fin 3)) := g3 (colonyC feas) half_mk 0 (by decide) 0

theorem climate_G3 : BadMinority (climG Set.univ) ∧ (climG Set.univ).Justified 2 ∧ ¬ (climG Set.univ).Justified 0 ∧
    ¬ (climG Set.univ).Justified 1 ∧ (climG {0, 1}).Justified 0 ∧ (climG {0, 1}).Justified 1 := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨climate_consistent.2.2.1, climate_consistent.2.2.2.1, climate_consistent.2.2.2.2,
    climate_needs_enforcement.1, climate_needs_enforcement.2⟩

theorem trade_G3 : BadMinority tradeG ∧ tradeG.Justified true ∧ ¬ tradeG.Justified false ∧ tradeUG.Justified false ∧
    tradeUG.Justified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨trade_consistent.2.1, trade_consistent.2.2, trade_needs_compensation.1, trade_needs_compensation.2⟩

theorem migration_G3 : BadMinority (migG wFree) ∧ (migG wFree).Justified true ∧ ¬ (migG wFree).Justified false ∧
    (migG wCostly).Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨migration_consistent.2.1, migration_consistent.2.2, migration_needs_protection.1⟩

theorem security_war_G3 : BadMinority (secG 1) ∧ (secG 1).Justified true ∧ ¬ (secG 1).Justified false ∧
    BadMinority warG ∧ warG.Justified true ∧ ¬ warG.Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_, ?_, g3_badMinority _ _ _ _ _, ?_, ?_⟩ <;> simp only [g3_justified_iff]
  · exact security_consistent.2.1
  · exact security_consistent.2.2
  · exact war_consistent.2.1
  · exact war_consistent.2.2

theorem colony_G3 : BadMinority (colonyG Set.univ) ∧ (colonyG Set.univ).Justified ![0, 1] ∧
    (colonyG {![1, 1]}).Justified ![1, 1] := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff]
  exact ⟨colony_consistent.2.2.1, colony_needs_unable.1⟩

theorem models_G3 : BadMinority (climG Set.univ) ∧ (climG Set.univ).Justified 2 ∧ tradeG.Justified true ∧
    ¬ tradeG.Justified false ∧ warG.Justified true ∧ ¬ warG.Justified false :=
  ⟨climate_G3.1, climate_G3.2.1, trade_G3.2.1, trade_G3.2.2.1, security_war_G3.2.2.2.2.1,
    security_war_G3.2.2.2.2.2⟩

end International

namespace LongRun

open Lex.LongRun Lex.LongRun.Models

theorem half_contract {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {w0 : ℝ} {hw0 : w0 ≤ 1} {aft : Fin 2 × Fin 2 → ℕ → Bool} :
    ∀ b, (world ι g hfin).actor b → 2 * Contract.pBad (contract ι g hfin w0 hw0 aft) b =
      ∑ s ∈ (contract ι g hfin w0 hw0 aft).states, (contract ι g hfin w0 hw0 aft).prob s := by
  rintro ⟨i, k⟩ _
  simp only [Contract.pBad, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases k <;> norm_num

noncomputable abbrev CRG := g3 CR half_contract ((0 : ℕ), 0) rfl (0, 0)
noncomputable abbrev CDG := g3 CD half_contract ((0 : ℕ), 0) rfl (0, 0)
noncomputable abbrev CD'G := g3 CD' half_contract ((0 : ℕ), 0) rfl (0, 0)
noncomputable abbrev C1G := g3 C1 half_contract ((), 0) rfl (0, 0)

theorem models_G3 : (BadMinority CRG ∧ CRG.Superior false true ∧ CRG.Justified false ∧ ¬ CRG.Justified true) ∧
    (BadMinority CDG ∧ ¬ CDG.Superior false true ∧ ¬ CDG.Superior true false ∧ CDG.Justified false ∧
      CDG.Justified true) ∧
    (BadMinority CD'G ∧ CD'G.Superior false true ∧ ¬ CD'G.Justified true) ∧
    (BadMinority C1G ∧ C1G.Justified true ∧ C1G.Justified false) := by
  obtain ⟨-, -, -, -, -, r1, r2, r3, -⟩ := recurring_model 0
  obtain ⟨-, -, -, -, -, -, d1, d2, d3, d4, -⟩ := dying_model 0
  obtain ⟨-, -, t1, t2⟩ := dying_but_too_harmful
  obtain ⟨-, -, o1, o2⟩ := oneGen_model
  refine ⟨⟨g3_badMinority _ _ _ _ _, ?_⟩, ⟨g3_badMinority _ _ _ _ _, ?_⟩, ⟨g3_badMinority _ _ _ _ _, ?_⟩,
    ⟨g3_badMinority _ _ _ _ _, ?_⟩⟩ <;> simp only [g3_justified_iff, g3_superior_iff]
  · exact ⟨r1, r2, r3⟩
  · exact ⟨d1, d2, d3, d4⟩
  · exact ⟨t1, t2⟩
  · exact ⟨o1, o2⟩

end LongRun

namespace Bottlenecks

open Lex.Bottlenecks Lex.Bottlenecks.Models

theorem half_contract {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {L : Type} {p : ℝ} {hp : 0 < p ∧ p < 1} {w : L → Fin 2 × Fin 2 → ℕ → ℝ} {hw : ∀ l s n, w l s n ≤ 1} :
    ∀ b, (world ι g hfin).actor b → 2 * Contract.pBad (contract ι g hfin L p hp w hw) b =
      ∑ s ∈ (contract ι g hfin L p hp w hw).states, (contract ι g hfin L p hp w hw).prob s := by
  rintro ⟨i, k⟩ _
  simp only [Contract.pBad, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases k <;> norm_num [prob] <;> ring

noncomputable abbrev CAG (c : ℝ) (hc : 0 ≤ c) := g3 (CA c hc) half_contract ((), 0) (by decide) (0, 0)
noncomputable abbrev CLG (prog : Bool) := g3 (CL prog) half_contract ((), 0) (by decide) (0, 0)
noncomputable abbrev CVG := g3 CV half_contract ((), 0) (by decide) (0, 0)
noncomputable abbrev CDG := g3 CD half_contract ((), 0) (by decide) (0, 0)
noncomputable abbrev CEG := g3 CE half_contract ((0 : ℕ), 0) (by decide) (0, 0)
noncomputable abbrev CERG := g3 CER half_contract ((0 : ℕ), 0) (by decide) (0, 0)
noncomputable abbrev CE1G := g3 CE1 half_contract ((), 0) (by decide) (0, 0)

theorem modelA_G3 : BadMinority (CAG (1 / 4) (by norm_num)) ∧ (CAG (1 / 4) (by norm_num)).Superior false true ∧
    ¬ (CAG (1 / 4) (by norm_num)).Justified true ∧ (CAG (1 / 4) (by norm_num)).Justified false ∧
    (CAG (3 / 4) (by norm_num)).Justified true ∧ (CAG (3 / 4) (by norm_num)).Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact ⟨modelA_cheap.1, modelA_cheap.2.1, modelA_cheap.2.2, modelA_dear.1, modelA_dear.2⟩

theorem modelPRV_G3 : BadMinority (CLG true) ∧ (CLG true).Superior false true ∧ ¬ (CLG true).Justified true ∧
    (CLG true).Justified false ∧ (CLG false).Justified true ∧ (CLG false).Justified false ∧ CVG.Justified true ∧
    CVG.Justified false := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact ⟨modelP.1, modelP.2.1, modelP.2.2, modelR.2.1, modelR.2.2, modelV.1, modelV.2⟩

theorem modelD_G3 : BadMinority CDG ∧ CDG.Superior 2 0 ∧ CDG.Superior 2 1 ∧ ¬ CDG.Justified 0 ∧
    ¬ CDG.Justified 1 ∧ CDG.Justified 2 := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact modelD.2.2

theorem modelE_G3 : BadMinority CEG ∧ CEG.Superior false true ∧ ¬ CEG.Justified true ∧ CEG.Justified false ∧
    ¬ CERG.Superior false true ∧ CERG.Justified true ∧ ¬ CE1G.Superior false true ∧ CE1G.Justified true := by
  refine ⟨g3_badMinority _ _ _ _ _, ?_⟩
  simp only [g3_justified_iff, g3_superior_iff]
  exact ⟨modelE.2.2.1, modelE.2.2.2.1, modelE.2.2.2.2, modelER.2.2.1, modelER.2.2.2, modelE1.2.2.1, modelE1.2.2.2⟩

theorem models_G3 : BadMinority CEG ∧ CEG.Superior false true ∧ CEG.Justified false ∧ CDG.Justified 2 ∧
    ¬ CDG.Justified 0 :=
  ⟨modelE_G3.1, modelE_G3.2.1, modelE_G3.2.2.2.1, modelD_G3.2.2.2.2.2, modelD_G3.2.2.2.1⟩

end Bottlenecks

theorem Contracts.models_G3 : BadMinority Contracts.trustG ∧ Contracts.trustG.Justified .expectation ∧
    ¬ Contracts.trustG.Justified .none ∧ ¬ (Contracts.surG Set.univ).Justified .compel ∧
    (Contracts.surG Set.univ).FreestJustified .exit :=
  ⟨Contracts.trust_world_G3.1, Contracts.trust_world_G3.2.2.2.2, Contracts.trust_world_G3.2.1,
    Contracts.surrender_world_G3.2.1, Contracts.surrender_world_G3.2.2.1⟩

theorem Torts.models_G3 : BadMinority Torts.modelAG ∧ Torts.modelAG.Superior true false ∧
    ¬ Torts.modelAG.Justified false ∧ Torts.modelCG.Justified true :=
  ⟨Torts.modelA_G3.1, Torts.modelA_G3.2.1, Torts.modelA_G3.2.2.1, Torts.modelC_G3.2.2.2⟩

end Lex.ThreeActorsII
