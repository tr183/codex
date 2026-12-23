import Lex.Joint
import Lex.Assemble
import Lex.BoundedTransfers

open Finset

namespace Lex.BoundedTransfersModel

open Environment (animalWorld kindA chanceA)

structure LawB where
  ample : Bool
  y : Fin 3 → Set.Icc (-1 : ℝ) 1

noncomputable def shareB (l : LawB) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  if b = (0, false) then (if l.ample then 2 else 1 + (l.y s : ℝ))
  else if b = (0, true) then (if l.ample then 2 else 1 - (l.y s : ℝ)) else 2

theorem shareB_nonneg (l : LawB) (s : Fin 3) (b : ℕ × Bool) : 0 ≤ shareB l s b := by
  have h1 := (l.y s).2.1
  have h2 := (l.y s).2.2
  unfold shareB
  split_ifs <;> linarith

theorem shareB_le (l : LawB) (s : Fin 3) (b : ℕ × Bool) : shareB l s b ≤ 2 := by
  have h1 := (l.y s).2.1
  have h2 := (l.y s).2.2
  unfold shareB
  split_ifs <;> linarith

theorem sum_pair_shareB (l : LawB) (s : Fin 3) (n : ℕ) :
    shareB l s (n, false) + shareB l s (n, true) ≤ 4 := by
  have h1 := (l.y s).2.1
  have h2 := (l.y s).2.2
  rcases n with _ | n
  · unfold shareB; cases l.ample <;> simp <;> linarith
  · unfold shareB; simp; norm_num

noncomputable abbrev contractB : Contract animalWorld :=
  Assemble.assemble LawB Set.univ
    { State := Fin 3, states := Finset.univ, bad := fun s b => b.2 = false ∧ b.1 % 3 = s.val
      bad_actor := fun _ _ h => h.1, some_bad := fun s => ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
      some_good := fun s => ⟨(s.val + 1, false), rfl, fun h => by
        have h2 : (s.val + 1) % 3 = s.val := h.2
        have h3 := s.isLt
        omega⟩
      bad_possible := fun b hb => ⟨⟨⟨b.1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
        ⟨⟨(b.1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
          have h2 : b.1 % 3 = (b.1 + 1) % 3 := h.2
          omega⟩⟩
      chance := chanceA, chance_pos := fun b => by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
      standing := chanceA
      standing_split := fun L => by
        rw [show (animalWorld.finite_lineage L).toFinset = {L} by ext b; simp, Finset.sum_singleton]
      copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by
        rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
      animal_lower := fun b b' hb hb' => by
        apply le_of_lt
        rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
        norm_num [chanceA] }
    { welfare := fun l s b => 2 + min (shareB l s b) 2 - 0, suffering := fun _ _ _ => 0, share := shareB
      good := fun _ x e => e + min x 2, env := fun _ _ _ _ => 2, use := fun _ _ _ _ => 4, regen := fun _ _ => 6
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ e x x' h => by
        show e + min x 2 ≤ e + min x' 2
        linarith [min_le_min_right 2 h]
      good_mono_env := fun _ x e e' h => by
        show e + min x 2 ≤ e' + min x 2
        linarith
      env_step := fun _ _ _ _ => by norm_num, regen_mono := fun _ _ _ _ => le_rfl, share_nonneg := shareB_nonneg
      budget := fun l s p n g hg => by
        have hsub : g ⊆ {(n, false), (n, true)} := by
          intro b hb
          obtain ⟨-, hn⟩ := hg b hb
          rcases b with ⟨m, _ | _⟩ <;> simp_all
        calc ∑ b ∈ g, shareB l s b ≤ ∑ b ∈ ({(n, false), (n, true)} : Finset (ℕ × Bool)), shareB l s b :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => shareB_nonneg l s b
          _ = shareB l s (n, false) + shareB l s (n, true) := Finset.sum_pair (by simp)
          _ ≤ 4 := sum_pair_shareB l s n }
    (N := { Measure := Empty, Office := Fin 2, coercive := fun _ => True, checks := fun _ o' o => o' ≠ o })

noncomputable def instB : Institutions contractB where
  lift l _ _ := l
  isLift := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  exact _ _ _ hx := absurd trivial hx
  feasible_of_exact _ _ _ _ hx := absurd trivial hx
  competent _ _ := True
  holder o := (o.val, false)
  holder_actor _ := rfl
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner h := Sum.elim id (fun _ => (0, false)) h
  owner_member _ := Set.mem_singleton _

def lAmple : LawB := ⟨true, fun _ => ⟨0, by norm_num, by norm_num⟩⟩

def lean (y : Fin 3 → Set.Icc (-1 : ℝ) 1) : LawB := ⟨false, y⟩

def G0 : Finset (ℕ × Bool) := {(0, false), (0, true)}

@[simp] theorem welfare_def (l : LawB) (s : Fin 3) (b : ℕ × Bool) :
    contractB.welfare l s b = 2 + min (shareB l s b) 2 - 0 := rfl

theorem welfare_eq_share (l : LawB) (s : Fin 3) (b : ℕ × Bool) : contractB.welfare l s b = 2 + shareB l s b := by
  rw [welfare_def, min_eq_left (shareB_le l s b), sub_zero]

theorem welfare_le (l : LawB) (s : Fin 3) (b : ℕ × Bool) : contractB.welfare l s b ≤ 4 := by
  rw [welfare_eq_share]; linarith [shareB_le l s b]

theorem welfare_ge (l : LawB) (s : Fin 3) (b : ℕ × Bool) : 2 ≤ contractB.welfare l s b := by
  rw [welfare_eq_share]; linarith [shareB_nonneg l s b]

theorem welfare_out (l : LawB) (s : Fin 3) {b : ℕ × Bool} (hb : b ∉ G0) : contractB.welfare l s b = 4 := by
  have h1 : b ≠ (0, false) := fun h => hb (by simp [G0, h])
  have h2 : b ≠ (0, true) := fun h => hb (by simp [G0, h])
  rw [welfare_eq_share]; unfold shareB; rw [ite_eq_right h1, ite_eq_right h2]; norm_num

theorem welfare_ample' (y : Fin 3 → Set.Icc (-1 : ℝ) 1) (s : Fin 3) (b : ℕ × Bool) :
    contractB.welfare ⟨true, y⟩ s b = 4 := by
  rw [welfare_eq_share]; norm_num [shareB]

theorem welfare_ample (s : Fin 3) (b : ℕ × Bool) : contractB.welfare lAmple s b = 4 :=
  welfare_ample' _ s b

theorem welfare_lean_ind (y : Fin 3 → Set.Icc (-1 : ℝ) 1) (s : Fin 3) :
    contractB.welfare ⟨false, y⟩ s (0, false) = 3 + (y s : ℝ) := by
  rw [welfare_eq_share]; unfold shareB; simp; ring

theorem welfare_lean_dol (y : Fin 3 → Set.Icc (-1 : ℝ) 1) (s : Fin 3) :
    contractB.welfare ⟨false, y⟩ s (0, true) = 3 - (y s : ℝ) := by
  rw [welfare_eq_share]; unfold shareB; simp; ring

theorem same_iff {b b' : ℕ × Bool} : instB.toControl.Same b b' ↔ b = b' :=
  ⟨fun h => h.elim id id, fun h => Or.inl (congrArg _ h)⟩

theorem not_same_01 : ¬ instB.toControl.Same (instB.holder 0) (instB.holder 1) := fun h => by
  rw [same_iff] at h; simp [instB] at h

theorem not_same_10 : ¬ instB.toControl.Same (instB.holder 1) (instB.holder 0) := fun h => by
  rw [same_iff] at h; simp [instB] at h

theorem premiseAmong (alike : ℕ × Bool → ℕ × Bool → Prop) : EqualRights.PremiseAmong contractB alike :=
  ⟨fun _ => Or.inl ⟨fun _ _ _ _ hn => absurd trivial hn⟩⟩

theorem measuresMatter : Proportionality.MeasuresMatter contractB :=
  ⟨fun _ m => m.elim⟩

theorem checkPremiseC : Checks.CheckPremiseC contractB instB.holder instB.toControl where
  holder_actor _ := rfl
  office l _ o hn := by
    fin_cases o
    · exact absurd ⟨1, not_same_10, show (1 : Fin 2) ≠ 0 by decide⟩ hn
    · exact absurd ⟨0, not_same_01, show (0 : Fin 2) ≠ 1 by decide⟩ hn
  act l _ a _ hn := absurd ⟨0, 1, not_same_01, Set.mem_univ _, Set.mem_univ _⟩ hn

theorem reassign : Subsidiarity.Reassign contractB instB.move instB.can where
  feasible _ _ _ _ _ := Set.mem_univ _
  assigned _ _ _ := rfl
  self _ _ _ _ := rfl
  twice _ _ _ _ _ _ := rfl

theorem devolution : Subsidiarity.DevolutionC contractB instB.move instB.can :=
  ⟨fun _ _ _ _ _ hjk _ _ => hjk.elim⟩

theorem capable (j : Unit) (t : Unit) : Contract.Capable contractB instB.move instB.can j t :=
  ⟨fun _ _ => trivial, trivial, fun _ _ _ hjk _ => hjk.elim⟩

theorem unable : Subsidiarity.UnableC contractB instB.move instB.can :=
  ⟨fun _ _ t hn => absurd (capable _ t) hn⟩

theorem not_spares (l l' : LawB) : ¬ Suffering.Spares contractB l' l :=
  Joint.not_spares_of_no_suffering (C := contractB) (l := l) (fun _ _ => rfl) l'

theorem triageAt : Suffering.TriageAt contractB lAmple :=
  Joint.triageAt_of_no_suffering (C := contractB) fun _ _ => rfl

theorem sovereign : Freedom.Sovereign contractB instB.competent instB.lift :=
  ⟨fun _ _ _ _ _ hn _ _ => absurd trivial hn⟩

theorem oneEarthGen : Environment.OneEarthGen contractB :=
  Environment.oneEarthGen_of_chanceA contractB (fun _ => rfl) ⟨0⟩

theorem presentEnv : PresentEnv contractB 2 := ⟨fun _ _ => rfl⟩

theorem mattersEnough : Environment.MattersEnough contractB 2 4 0 1 0 :=
  Joint.mattersEnough_of_amenity (fun _ x e _ _ => show e + min x 2 ≤ 4 + (e - 2) by linarith [min_le_right x 2])
    (fun _ _ => le_rfl)

theorem floor_ample : contractB.Floor 4 lAmple := fun s b => (welfare_ample s b).ge

theorem justified_ample : contractB.Justified lAmple :=
  ⟨Set.mem_univ _, fun _ _ => Contract.not_superior_of_le fun s b => by
    rw [welfare_ample]; exact welfare_le _ s b⟩

theorem premisesV3 : Derived.PremisesV3 contractB instB lAmple where
  equal_rights := premiseAmong _
  measures_matter := measuresMatter
  checks := checkPremiseC
  reassign := reassign
  devolution := devolution
  unable := unable
  triage := triageAt
  sovereign := sovereign
  one_earth := oneEarthGen
  environment := ⟨2, 4, 0, 1, 0, presentEnv, mattersEnough, lAmple, Set.mem_univ _, floor_ample⟩

theorem boundedTransfers_G0 : Contract.BoundedTransfers contractB G0 := by
  intro l' _ τ hτ hreach
  have hsum : ∀ s, τ s (0, false) + τ s (0, true) = 0 := fun s => by
    have := hτ s; rwa [G0, Finset.sum_pair (by simp)] at this
  have hup : ∀ s b, b ∈ G0 → contractB.welfare l' s b + τ s b ≤ 4 := fun s b hb => by
    obtain ⟨l₂, -, h₂⟩ := (hreach s b hb).2; linarith [welfare_le l₂ s b]
  have hlo : ∀ s b, b ∈ G0 → 2 ≤ contractB.welfare l' s b + τ s b := fun s b hb => by
    obtain ⟨l₁, -, h₁⟩ := (hreach s b hb).1; linarith [welfare_ge l₁ s b]
  have hf : (0, false) ∈ G0 := by simp [G0]
  have ht : (0, true) ∈ G0 := by simp [G0]
  rcases l' with ⟨_ | _, y⟩
  ·
    have hI : ∀ s, (-1 : ℝ) ≤ (y s : ℝ) + τ s (0, false) ∧ (y s : ℝ) + τ s (0, false) ≤ 1 := fun s => by
      have h1 := hup s _ hf
      have h2 := hlo s _ hf
      rw [welfare_lean_ind] at h1 h2
      constructor <;> linarith
    refine ⟨lean fun s => ⟨(y s : ℝ) + τ s (0, false), hI s⟩, Set.mem_univ _, fun s b => ?_⟩
    by_cases hb : b ∈ G0
    · rw [ite_eq_left hb]
      have hb' : b = (0, false) ∨ b = (0, true) := by simpa [G0] using hb
      rcases hb' with rfl | rfl
      · rw [lean, welfare_lean_ind, welfare_lean_ind]; ring
      · rw [lean, welfare_lean_dol, welfare_lean_dol]
        have := hsum s; linarith
    · rw [ite_eq_right hb, welfare_out _ s hb, welfare_out _ s hb, add_zero]
  ·
    refine ⟨⟨true, y⟩, Set.mem_univ _, fun s b => ?_⟩
    by_cases hb : b ∈ G0
    · rw [ite_eq_left hb]
      have hw : ∀ c, contractB.welfare ⟨true, y⟩ s c = 4 := fun c => welfare_ample' y s c
      have h1 := hup s _ hf
      have h2 := hup s _ ht
      rw [hw] at h1 h2
      have hs := hsum s
      have hz : τ s b = 0 := by
        have hb' : b = (0, false) ∨ b = (0, true) := by simpa [G0] using hb
        rcases hb' with rfl | rfl <;> linarith
      rw [hz, add_zero]
    · rw [ite_eq_right hb, add_zero]

theorem not_transfers_G0 : ¬ Contract.Transfers contractB G0 :=
  Contract.not_transfers_of_presentEnv presentEnv (a := (0, false)) (c := (0, true)) (by simp [G0]) (by simp [G0])
    (by simp) rfl ⟨lAmple, Set.mem_univ _⟩

def y0 : Fin 3 → Set.Icc (-1 : ℝ) 1 := fun _ => ⟨0, by norm_num, by norm_num⟩

theorem transfer_realised :
    ∃ l'' ∈ contractB.feasible, Contract.WithTransfers contractB G0 l'' (lean y0)
      (fun _ b => if b = (0, false) then 1 / 2 else if b = (0, true) then -(1 / 2) else 0) := by
  unfold lean
  refine boundedTransfers_G0 _ (Set.mem_univ _) _ (fun s => ?_) (fun s b hb => ?_)
  · rw [G0, Finset.sum_pair (by simp)]; simp
  · have hb' : b = (0, false) ∨ b = (0, true) := by simpa [G0] using hb
    rcases hb' with rfl | rfl
    · refine Contract.withinReach_of_between (l₁ := ⟨false, y0⟩) (l₂ := lAmple) (Set.mem_univ _) (Set.mem_univ _) ?_ ?_
      · rw [welfare_lean_ind]; simp [y0]
      · rw [welfare_lean_ind, welfare_ample]; simp [y0]; norm_num
    · refine Contract.withinReach_of_between (l₁ := ⟨false, fun _ => ⟨1, by norm_num, by norm_num⟩⟩) (l₂ := lAmple)
        (Set.mem_univ _) (Set.mem_univ _) ?_ ?_
      · rw [welfare_lean_dol, welfare_lean_dol]; simp [y0]; norm_num
      · rw [welfare_lean_dol, welfare_ample]; simp [y0]; norm_num

theorem lean_not_justified (y : Fin 3 → Set.Icc (-1 : ℝ) 1) : ¬ contractB.Justified (lean y) := by
  have ht : ∀ (l : LawB) s, Contract.total contractB G0 l s = contractB.welfare l s (0, false) +
      contractB.welfare l s (0, true) := fun l s => by
    unfold Contract.total; rw [G0, Finset.sum_pair (by simp)]
  unfold lean
  refine boundedTransfers_G0.not_justified_of_redistribution (l' := lAmple) (Set.mem_univ _)
    (fun s b hb => by rw [welfare_out _ s hb, welfare_out _ s hb]) (fun s => ?_) ⟨0, ?_⟩
  · rw [ht, ht, welfare_lean_ind, welfare_lean_dol, welfare_ample, welfare_ample]; linarith
  · rw [ht, ht, welfare_lean_ind, welfare_lean_dol, welfare_ample, welfare_ample]; linarith

end Lex.BoundedTransfersModel

open Lex.BoundedTransfersModel in

theorem Lex.premisesV3_boundedTransfers_consistent :
    ∃ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (l : C.Law) (G : Finset W.Being),
      C.Justified l ∧ Lex.Derived.PremisesV3 C I l ∧ (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      2 ≤ G.card ∧ Lex.Contract.BoundedTransfers C G ∧ ¬ Lex.Contract.Transfers C G ∧
      (∃ l' ∈ C.feasible, ¬ C.Justified l') :=
  ⟨_, contractB, instB, lAmple, G0, justified_ample, premisesV3, ⟨(0, true), (0, false), rfl, rfl⟩,
    by decide, boundedTransfers_G0, not_transfers_G0, ⟨lean y0, Set.mem_univ _, lean_not_justified y0⟩⟩
