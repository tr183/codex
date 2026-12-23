import Lex.AlikeEligible
import Lex.CoreAPG
import Lex.CoreOD
import Lex.CostlyDraw

open Finset

namespace Lex

namespace AlikeReading

open Contract AlikeEligible

variable {W : World} {C : Contract W} {X Y : Type*}

def AlikeS (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : W.Being → W.Being → Prop :=
  AlikeO fun l s c => (obsJ C A l s c, (obsE C l s c).2)

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem AlikeR.alikeS {b b' : W.Being} (h : AlikeR C A b b') : AlikeS C A b b' :=
  AlikeO.map (fun p : ((ℝ × ℝ) × (Domain → ℝ)) × (ℝ × ℝ) => (p.2, p.1.2)) h

theorem alikeS_id_iff {b b' : W.Being} : AlikeS C id b b' ↔ AlikeE C b b' := by
  refine ⟨fun h => alikeE_iff_obs.2 ?_, fun h => (alikeR_id_iff.2 h).alikeS⟩
  have := AlikeO.map (fun p : (ℝ × ℝ) × (Domain → ℝ) => ((p.1.1, -p.1.2), p.2)) h
  have e : (fun l s c => ((((obsJ C id l s c, (obsE C l s c).2) : (ℝ × ℝ) × (Domain → ℝ)).1.1,
      -((obsJ C id l s c, (obsE C l s c).2) : (ℝ × ℝ) × (Domain → ℝ)).1.2), (obsE C l s c).2)) = obsE C := by
    funext l s c; simp only [obsJ, obsE, negS, id, neg_neg]
  rw [← e]; exact this

theorem alikeR_apg_of_sep (hs : C.Separating) (cap : W.Being → Prop) {b b' : W.Being} :
    AlikeR C (C.apgProfile cap) b b' ↔ AlikeE C b b' := by
  have e : C.apgProfile cap = id := funext (CoreOD.apgProfile_of_sep hs cap)
  rw [e]; exact alikeR_id_iff

theorem p1_equalRightsR {l : C.Law} (h : C.Justified l) (hp : EqualRights.PremiseAmong C (AlikeAt C A l)) :
    RightsTestR C A l := EqualRights.equalRightsAmong h hp

theorem premiseAmong_of_alikeE (hp : EqualRights.PremiseAmong C (AlikeE C)) :
    EqualRights.PremiseAmong C (AlikeR C A) :=
  ⟨fun r => (hp.each r).imp id fun h b b' hb hb' hal => h b b' hb hb' hal.alikeE⟩

section Moves

variable {O : C.Law → C.State → W.Being → X} {π ρ : Equiv.Perm W.Being} {l l' l'' : C.Law} {b b' : W.Being}

def Coupling.symm (m : Coupling C) : Coupling C := ⟨fun s' s => m.γ s s', fun _ _ => m.nonneg _ _, m.right, m.left⟩

noncomputable def Coupling.trans (m n : Coupling C) : Coupling C where
  γ s s'' := ∑ s' ∈ C.states, m.γ s s' * n.γ s' s'' / C.prob s'
  nonneg s s'' := Finset.sum_nonneg fun s' _ =>
    div_nonneg (mul_nonneg (m.nonneg _ _) (n.nonneg _ _)) (C.prob_pos s').le
  left s := by
    rw [Finset.sum_comm, ← m.left s]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, n.left, mul_div_assoc, div_self (C.prob_pos s').ne', mul_one]
  right s'' := by
    rw [Finset.sum_comm, ← n.right s'']
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, m.right, mul_comm, mul_div_assoc, div_self (C.prob_pos s').ne', mul_one]

theorem Coupling.trans_pos (m n : Coupling C) {s s'' : C.State} (h : 0 < (m.trans n).γ s s'') :
    ∃ s', 0 < m.γ s s' ∧ 0 < n.γ s' s'' := by
  by_contra hn
  push Not at hn
  refine h.ne' (Finset.sum_eq_zero fun s' _ => ?_)
  rcases (m.nonneg s s').eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [le_antisymm (hn s' h0) (n.nonneg s' s'')]; simp

def Moved (O : C.Law → C.State → W.Being → X) (π : Equiv.Perm W.Being) (l l' : C.Law) : Prop :=
  ∃ m : Coupling C, ObsLaw O O π m.γ l l'

theorem Moved.symm (h : Moved O π l l') : Moved O π.symm l' l := by
  obtain ⟨m, h⟩ := h
  exact ⟨m.symm, fun c r => by simpa using (h.holds (π.symm c) r).symm,
    fun s s' hs c => by simpa using (h.obs s' s hs (π.symm c)).symm⟩

theorem Moved.trans (h : Moved O π l l') (h' : Moved O ρ l' l'') : Moved O (ρ.trans π) l l'' := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  refine ⟨m.trans n, fun c r => (h'.holds c r).trans (h.holds (ρ c) r), fun s s'' hs c => ?_⟩
  obtain ⟨s', h1, h2⟩ := m.trans_pos n hs
  exact (h'.obs s' s'' h2 c).trans (h.obs s s' h1 (ρ c))

open Classical in

theorem rightsTestR_counterpart (hal : AlikeR C A b b')
    (h : Moved (full C A) (Equiv.swap b b') l l') : RightsTestR C A l' ↔ RightsTestR C A l := by
  have hcapσ : ∀ x r, W.capable (Equiv.swap b b' x) r ↔ W.capable x r := fun x r => by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [h1]; exact (hal.2.1 r).symm
    · rw [h2]; exact hal.2.1 r
    · exact Iff.rfl
  have hchσ : ∀ x, C.chance (Equiv.swap b b' x) = C.chance x := fun x => EqualRights.chance_swap hal.1 x
  obtain ⟨-, -, ⟨M⟩⟩ := hal
  have key : ∀ k k' : C.Law, Moved (full C A) (Equiv.swap b b') k k' → RightsTestR C A k → RightsTestR C A k' := by
    intro k k' h hR r x y hx hy hxy
    obtain ⟨g1, g2, j', hj', hn⟩ := hxy
    obtain ⟨j, hj, hmj⟩ := M.bwd j' hj'
    have e1 : Moved (full C A) (Equiv.swap b b') j j' := ⟨⟨M.γ, M.nonneg, M.left, M.right⟩, hmj⟩
    have e2 := (h.trans hn).trans e1.symm
    have e3 : (Equiv.swap b b').symm.trans ((Equiv.swap x y).trans (Equiv.swap b b')) =
        Equiv.swap (Equiv.swap b b' x) (Equiv.swap b b' y) := by
      rw [← Equiv.trans_assoc]; exact Equiv.symm_trans_swap_trans x y (Equiv.swap b b')
    rw [e3] at e2
    obtain ⟨hh⟩ := h
    rename_i hO
    rw [hO.holds, hO.holds]
    exact hR r _ _ ((hcapσ x r).2 hx) ((hcapσ y r).2 hy) ⟨by rw [hchσ, hchσ, g1],
      fun q => by rw [hcapσ, hcapσ, g2 q], j, hj, e2⟩
  refine ⟨key l' l ?_, key l l' h⟩
  have := h.symm
  rwa [Equiv.symm_swap] at this

end Moves

section Symmetry

open Classical in

def Counterpart (C : Contract W) (O : C.Law → C.State → W.Being → X) (b b' : W.Being)
    (m : ObsMatch O O (Equiv.swap b b')) (l l' : C.Law) : Prop :=
  C.chance b = C.chance b' ∧ ObsLaw O O (Equiv.swap b b') m.γ l l'

variable {b b' : W.Being}

theorem Counterpart.value {O : C.Law → C.State → W.Being → X} {m} {l l' : C.Law} (h : Counterpart C O b b' m l l')
    (f : X → ℝ) : ∀ T, max (W.gen b) (W.gen b') ≤ T → ∀ φ : ℝ → ℝ,
      valueP C T φ (fun s c => f (O l' s c)) = valueP C T φ (fun s c => f (O l s c)) := fun T hT φ =>
  valueP_of_lotteries h.1 (le_of_max_le_left hT) (le_of_max_le_right hT) φ fun c =>
    m.sum_eq fun s s' hs => by rw [h.2.obs s s' hs c]

def JustifiedA (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ k ∈ C.feasible, ¬ SuperiorP C (A (C.welfare k)) (A (C.welfare l))

theorem justifiedA_id {l : C.Law} : JustifiedA C id l ↔ C.Justified l := Iff.rfl

theorem justifiedA_apg {cap : W.Being → Prop} {l : C.Law} : JustifiedA C (C.apgProfile cap) l ↔ C.JustifiedAPG cap l :=
  Iff.rfl

abbrev seen (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) (s : C.State)
    (c : W.Being) := (obsJ C A l s c, (obsE C l s c).2)

section Seen

variable {m} {l l' : C.Law}

theorem Counterpart.value_welfare (h : Counterpart C (seen C A) b b' m l l') : ∀ T, max (W.gen b) (W.gen b') ≤ T →
    ∀ φ : ℝ → ℝ, valueP C T φ (A (C.welfare l')) = valueP C T φ (A (C.welfare l)) := h.value (·.1.1)

theorem Counterpart.value_suffering (h : Counterpart C (seen C A) b b' m l l') : ∀ T, max (W.gen b) (W.gen b') ≤ T →
    ∀ φ : ℝ → ℝ, valueP C T φ (A (negS C l')) = valueP C T φ (A (negS C l)) := h.value (·.1.2)

theorem Counterpart.justified (h : Counterpart C (seen C A) b b' m l l') (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible) :
    JustifiedA C A l' ↔ JustifiedA C A l :=
  and_congr (iff_of_true hl' hl) (forall₂_congr fun _ _ =>
    not_congr (superiorP_congr (N := max (W.gen b) (W.gen b')) (fun _ _ _ => rfl) h.value_welfare).2)

theorem Counterpart.suffering (h : Counterpart C (seen C A) b b' m l l') (S : Set C.Law) :
    SufferingTest C A S l' ↔ SufferingTest C A S l :=
  forall₂_congr fun _ _ => imp_congr
    (superiorP_congr (N := max (W.gen b) (W.gen b')) (fun _ _ _ => rfl) h.value_suffering).2
    (superiorP_congr (N := max (W.gen b) (W.gen b')) h.value_welfare (fun _ _ _ => rfl)).1

end Seen

open Classical in

theorem rights_counterpart {alike : W.Being → W.Being → Prop} (he : Equivalence alike)
    (hcap : ∀ x y, alike x y → ∀ r, W.capable x r ↔ W.capable y r) (hbb : alike b b') {l l' : C.Law}
    (h : ∀ c r, C.holds l' c r ↔ C.holds l (Equiv.swap b b' c) r) :
    EqualRightsAmong C alike l' ↔ EqualRightsAmong C alike l := by
  have hs : ∀ x, alike (Equiv.swap b b' x) x := fun x => by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [h1]; exact he.symm hbb
    · rw [h2]; exact hbb
    · exact he.refl x
  have key : ∀ k k' : C.Law, (∀ c r, C.holds k' c r ↔ C.holds k (Equiv.swap b b' c) r) →
      EqualRightsAmong C alike k → EqualRightsAmong C alike k' := fun k k' hk hR r x y hx hy hxy => by
    rw [hk, hk]
    exact hR r _ _ ((hcap _ _ (hs x) r).2 hx) ((hcap _ _ (hs y) r).2 hy)
      (he.trans (hs x) (he.trans hxy (he.symm (hs y))))
  exact ⟨key l' l fun c r => by rw [h, Equiv.swap_apply_self], key l l' h⟩

section Full

variable {m : ObsMatch (full C A) (full C A) (@Equiv.swap _ (fun _ _ => Classical.propDecidable _) b b')} {l l' : C.Law}

theorem Counterpart.toSeen (h : Counterpart C (full C A) b b' m l l') :
    Counterpart C (seen C A) b b' (m.map fun p => (p.2, p.1.2)) l l' :=
  ⟨h.1, h.2.holds, fun s s' hs c => congrArg (fun p => (p.2, p.1.2)) (h.2.obs s s' hs c)⟩

theorem Counterpart.floor (h : Counterpart C (full C A) b b' m l l') (t : ℝ) : Floor C t l' ↔ Floor C t l := by
  classical
  constructor
  · intro hf s c
    obtain ⟨s', hs⟩ := m.symm.exists_left s
    have e : C.welfare l' s' _ = C.welfare l s _ := congrArg (·.1.1.1) (h.2.obs s s' hs (Equiv.swap b b' c))
    have := hf s' (Equiv.swap b b' c)
    rw [e] at this
    convert this using 2
    exact (@Equiv.swap_apply_self _ (fun _ _ => Classical.propDecidable _) b b' c).symm
  · intro hf s' c
    obtain ⟨s, hs⟩ := m.exists_left s'
    have e : C.welfare l' s' c = C.welfare l s _ := congrArg (·.1.1.1) (h.2.obs s s' hs c)
    rw [e]; exact hf s _

open Classical in

theorem Counterpart.freedom {compt : C.State → W.Being → Prop} (h : Counterpart C (full C A) b b' m l l')
    (hcompt : ∀ s s', 0 < m.γ s s' → ∀ c, compt s' c ↔ compt s (Equiv.swap b b' c))
    (hfree : ∀ c x, C.free l' c x ↔ C.free l (Equiv.swap b b' c) x)
    (hlift : ∀ c x, ∀ k' ∈ C.feasible, ExactLift C l' c x k' → ∃ k ∈ C.feasible,
      ExactLift C l (Equiv.swap b b' c) x k ∧
        ∀ s s', 0 < m.γ s s' → ∀ d, C.welfare k' s' d = C.welfare k s (Equiv.swap b b' d))
    (hl : FreedomTest C compt l) : FreedomTest C compt l' := by
  intro c x hx k' hk' hL
  obtain ⟨k, hk, hLk, hw⟩ := hlift c x k' hk' hL
  refine ((hl _ x (fun hf => hx ((hfree c x).2 hf)) k hk hLk).and
    (Filter.eventually_ge_atTop (max (W.gen b) (W.gen b')))).mono fun T ⟨h1, hT⟩ => ?_
  have e1 : C.value T id l' = C.value T id l := h.value (·.1.1.1) T hT id
  have hwl : ∀ s s', 0 < m.γ s s' → ∀ d, C.welfare l' s' d = C.welfare l s (Equiv.swap b b' d) :=
    fun s s' hs d => congrArg (·.1.1.1) (h.2.obs s s' hs d)
  have e2 : valueP C T id (judged C compt l' k' c) = valueP C T id (judged C compt l k (Equiv.swap b b' c)) := by
    refine valueP_of_lotteries h.1 (le_of_max_le_left hT) (le_of_max_le_right hT) id fun d => m.sum_eq fun s s' hs => ?_
    simp only [judged, id, hw s s' hs, hwl s s' hs]
    by_cases hdc : d = c
    · subst hdc; simp only [true_and, hcompt s s' hs]
    · simp only [hdc, false_and, ite_false, (Equiv.swap b b').injective.ne hdc]
  rw [e1, e2]; exact h1

def OrderR (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law :=
  MinCascade.undom [SufferingTest C A {l | JustifiedA C A l}, FreedomTest C compt, RightsTestR C A, Floor C t]
    {l | JustifiedA C A l}

theorem mem_orderR_counterpart {compt : C.State → W.Being → Prop} {t : ℝ} (hal : AlikeR C A b b')
    (h : Counterpart C (full C A) b b' m l l') (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible)
    (hF : FreedomTest C compt l' ↔ FreedomTest C compt l) : l' ∈ OrderR C A compt t ↔ l ∈ OrderR C A compt t := by
  have h1 := h.toSeen.justified hl hl'
  have h2 := h.toSeen.suffering {l | JustifiedA C A l}
  have h3 : RightsTestR C A l' ↔ RightsTestR C A l :=
    rightsTestR_counterpart hal ⟨⟨m.γ, m.nonneg, m.left, m.right⟩, h.2⟩
  have h4 := h.floor t
  refine and_congr h1 (forall₂_congr fun k _ => not_congr ?_)
  simp only [MinCascade.Dom, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, h2, h3, h4, hF]

end Full

theorem orderR_eq_orderG {cap : W.Being → Prop} {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} :
    OrderR C (C.apgProfile cap) compt t = CoreOD.orderG C cap compt lift t := rfl

theorem orderR_id {compt : C.State → W.Being → Prop} {t : ℝ} :
    OrderR C id compt t = OrderOfDecision C id {l | C.Justified l} compt t := rfl

end Symmetry

open Lex.Checks.TwoOffices (world kindT)
open Lex.Inst.Restriction.UnequalModel (badU)

local notation "σ₀₁" => @Equiv.swap (Fin 5) (fun a b => Classical.propDecidable (a = b)) (0 : Fin 5) (1 : Fin 5)

noncomputable abbrev mkS {n : ℕ} (p : Fin n → ℝ) (hp : ∀ s, 0 < p s) (bad : Fin n → Fin 5 → Prop)
    (h1 : ∀ s, ∃ b, bad s b) (h2 : ∀ s, ∃ b, ¬ bad s b) (h3 : ∀ b, (∃ s, bad s b) ∧ ∃ s, ¬ bad s b) (L : Type)
    (loss : L → Fin n → Fin 5 → ℝ) (h0 : ∀ l s b, 0 ≤ loss l s b) (H : L → Fin 5 → Prop) : Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin n, states := Finset.univ, bad := bad, prob := p, prob_pos := hp
      some_bad := h1
      some_good := fun s => (h2 s).imp fun _ h => ⟨trivial, h⟩
      bad_possible := fun b _ => h3 b
      animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => 0 - loss l s b, suffering := fun l s b => loss l s b
      share := fun _ _ _ => 0, good := fun _ x _ => x, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := h0
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => h
      regen_mono := fun _ _ _ h => by simpa using h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := { holds := fun l b _ => H l b })

def par {n : ℕ} (q : Fin n → Bool) (s : Fin n) (b : Fin 5) : Prop := if q s then b.val % 2 = 0 else b.val % 2 = 1

noncomputable abbrev mkQ {n : ℕ} (p : Fin n → ℝ) (hp : ∀ s, 0 < p s) (q : Fin n → Bool) (s₁ s₂ : Fin n)
    (ht : q s₁ = true) (hf : q s₂ = false) (L : Type)
    (loss : L → Fin n → Fin 5 → ℝ) (h0 : ∀ l s b, 0 ≤ loss l s b) (H : L → Fin 5 → Prop) : Contract world :=
  mkS p hp (par q) (fun s => ⟨if q s then 0 else 1, by unfold par; split_ifs <;> decide⟩)
    (fun s => ⟨if q s then 1 else 0, by unfold par; split_ifs <;> decide⟩)
    (fun b => by
      have e₁ : par q s₁ b ↔ b.val % 2 = 0 := by simp [par, ht]
      have e₂ : par q s₂ b ↔ b.val % 2 = 1 := by simp [par, hf]
      rcases Nat.mod_two_eq_zero_or_one b.val with h | h
      · exact ⟨⟨s₁, e₁.2 h⟩, s₂, fun k => by have := e₂.1 k; omega⟩
      · exact ⟨⟨s₂, e₂.2 h⟩, s₁, fun k => by have := e₁.1 k; omega⟩) L loss h0 H

theorem conduct_mkQ {n : ℕ} {p : Fin n → ℝ} {hp : ∀ s, 0 < p s} {q : Fin n → Bool} {s₁ s₂ : Fin n}
    {ht : q s₁ = true} {hf : q s₂ = false} {L : Type}
    {loss : L → Fin n → Fin 5 → ℝ} {h0 : ∀ l s b, 0 ≤ loss l s b} {H : L → Fin 5 → Prop} (s t : Fin n) :
    (mkQ p hp q s₁ s₂ ht hf L loss h0 H).conduct t = (mkQ p hp q s₁ s₂ ht hf L loss h0 H).conduct s ↔ q t = q s := by
  constructor
  · intro h
    have := bad_iff_of_conduct (C := mkQ p hp q s₁ s₂ ht hf L loss h0 H) h (0 : Fin 5)
    change par q t 0 ↔ par q s 0 at this
    cases ht' : q t <;> cases hs' : q s <;> simp [par, ht', hs'] at this ⊢
  · intro h
    refine conduct_eq_of_bad fun a => ?_
    change par q t a ↔ par q s a
    unfold par; rw [h]

namespace Split

def H (l : Bool) (b : Fin 5) : Prop := if l then b ≠ 1 else b ≠ 0

def loss {n : ℕ} (q : Fin n → Bool) (_ : Bool) (s : Fin n) (b : Fin 5) : ℝ :=
  if b = 1 ∧ q s = true ∨ b = 0 ∧ q s = false then 1 else 0

theorem loss_nonneg {n : ℕ} (q : Fin n → Bool) (l : Bool) (s : Fin n) (b : Fin 5) : 0 ≤ loss q l s b := by
  unfold loss; split_ifs <;> norm_num

def q2 : Fin 2 → Bool := ![true, false]
def q3 : Fin 3 → Bool := ![true, false, false]

noncomputable abbrev two : Contract world :=
  mkQ (fun _ => 2) (fun _ => by norm_num) q2 0 1 rfl rfl Bool (loss q2) (loss_nonneg q2) H

noncomputable abbrev three : Contract world :=
  mkQ (![2, 1, 1] : Fin 3 → ℝ) (fun s => by fin_cases s <;> norm_num) q3 0 1 rfl rfl Bool (loss q3) (loss_nonneg q3) H

open Classical in

theorem alikePerm_two : AlikePerm two (0 : Fin 5) (1 : Fin 5) :=
  ⟨rfl, ⟨{ act := Equiv.swap true false
           τ := Equiv.swap 0 1
           prob_τ := fun _ => rfl
           capable_σ := fun _ => Iff.rfl
           feasible_act := fun _ => Iff.rfl
           welfare_act := fun l s c => by
             show 0 - loss q2 l _ c = 0 - loss q2 l s _
             cases l <;> fin_cases s <;> fin_cases c <;> simp [loss, q2, Equiv.swap_apply_def]
           suffering_act := fun l s c => by
             show loss q2 l _ c = loss q2 l s _
             cases l <;> fin_cases s <;> fin_cases c <;> simp [loss, q2, Equiv.swap_apply_def]
           holds_act := fun l c _ => by
             show H _ c ↔ H _ _
             cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
           power_act := fun _ _ _ _ => rfl }⟩⟩

theorem alikeV_two : AlikeV two (0 : Fin 5) (1 : Fin 5) := alikePerm_two.alikeV

open Classical in

theorem not_alikeV_three : ¬ AlikePerm three (0 : Fin 5) (1 : Fin 5) := by
  rintro ⟨-, ⟨σ⟩⟩
  have hw : (0 : ℝ) - loss q3 (σ.act true) (σ.τ (0 : Fin 3)) 0 = 0 - loss q3 true (0 : Fin 3) _ := σ.welfare_act true (0 : Fin 3) (0 : Fin 5)
  have hp : (![2, 1, 1] : Fin 3 → ℝ) (σ.τ (0 : Fin 3)) = (![2, 1, 1] : Fin 3 → ℝ) 0 := σ.prob_τ (0 : Fin 3)
  generalize (σ.τ (0 : Fin 3)) = t at hw hp
  change Fin 3 at t
  fin_cases t
  · simp [loss, q3] at hw
  · norm_num at hp
  · norm_num at hp

noncomputable def γ3 (s s' : Fin 3) : ℝ := if q3 s = q3 s' then 0 else 1

open Classical in
noncomputable def ex3 : SpaceMatch three three σ₀₁ where
  γ := γ3
  nonneg s s' := by unfold γ3; split_ifs <;> norm_num
  left s := by
    show ∑ s' : Fin 3, γ3 s s' = (![2, 1, 1] : Fin 3 → ℝ) s
    rw [Fin.sum_univ_three]; fin_cases s <;> simp [γ3, q3]; norm_num
  right s' := by
    show ∑ s : Fin 3, γ3 s s' = (![2, 1, 1] : Fin 3 → ℝ) s'
    rw [Fin.sum_univ_three]; fin_cases s' <;> simp [γ3, q3]; norm_num
  fwd l _ := ⟨!l, Set.mem_univ _, k l⟩
  bwd l _ := ⟨!l, Set.mem_univ _, by have := k (!l); rwa [Bool.not_not] at this⟩
where
  k (l : Bool) : LawMatch three three σ₀₁ γ3 l (!l) := by
    have kl : ∀ s s' : Fin 3, 0 < γ3 s s' → ∀ c : Fin 5,
        loss q3 (!l) s' c = loss q3 l s (σ₀₁ c) := fun s s' hs c => by
      have hq : q3 s ≠ q3 s' := fun h => by simp [γ3, h] at hs
      cases h1 : q3 s <;> cases h2 : q3 s' <;> simp only [h1, h2, ne_eq, not_true_eq_false] at hq <;>
        fin_cases c <;> simp [loss, h1, h2, Equiv.swap_apply_def]
    refine ⟨fun c _ => ?_, fun s s' hs c => ?_, kl, fun _ _ _ _ _ => rfl⟩
    · show H (!l) c ↔ H l _
      cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
    · show 0 - loss q3 (!l) s' c = 0 - loss q3 l s _
      rw [kl s s' hs c]

open Classical in
theorem alikeE_three : AlikeE three (0 : Fin 5) (1 : Fin 5) := ⟨rfl, fun _ => Iff.rfl, ⟨ex3⟩⟩

open Classical in

theorem alikeR_three (cap : Fin 5 → Prop) (h : cap 0 ↔ cap 1) :
    AlikeR three (three.apgProfile cap) (0 : Fin 5) (1 : Fin 5) := by
  refine alikeR_apg_of_keeps (C := three) (b := (0 : Fin 5)) (b' := (1 : Fin 5)) (cap := cap) rfl (fun _ => Iff.rfl) ex3 (fun s s' t t' hs ht => ?_) h
  have k : ∀ s s' : Fin 3, 0 < γ3 s s' → q3 s ≠ q3 s' := fun s s' hs h => by simp [γ3, h] at hs
  have h1 := k s s' hs
  have h2 := k t t' ht
  refine (conduct_mkQ s t).trans (Iff.trans ?_ (conduct_mkQ s' t').symm)
  revert h1 h2
  cases q3 s <;> cases q3 s' <;> cases q3 t <;> cases q3 t' <;> simp

theorem expWelfare_three (l : Bool) (b : Fin 5) :
    three.expWelfare l b = if b = 0 ∨ b = 1 then -2 else 0 := by
  show ∑ s : Fin 3, (![2, 1, 1] : Fin 3 → ℝ) s * (0 - loss q3 l s b) = _
  rw [Fin.sum_univ_three]
  fin_cases b <;> simp [loss, q3]; norm_num

theorem verdict_turns_on_splitting :
    ¬ RightsTestPerm two true ∧ RightsTestPerm three true ∧ ¬ RightsTest two true ∧ ¬ RightsTest three true ∧
      ¬ RightsTestR three (three.apgProfile fun _ => True) true := by
  have ne : ∀ b : Fin 5, b ≠ 1 → ¬ AlikePerm three (1 : Fin 5) b := fun b hb ha => by
    by_cases h0 : b = 0
    · subst h0; exact not_alikeV_three (alikePerm_symm ha)
    · obtain ⟨l', -, e⟩ := (alikeE_of_alikeV ha.alikeV).exists_expWelfare (l := true) (Set.mem_univ _)
      rw [expWelfare_three, expWelfare_three] at e
      simp [h0, hb] at e
  refine ⟨fun h => ?_, fun r b b' _ _ hal => ?_, not_rightsTest_of_alike two (r := ())
      (AlikeR.alikeAt alikeV_two (Set.mem_univ _)) trivial trivial
      (show H true 0 by simp [H]) (show ¬ H true 1 by simp [H]),
    not_rightsTest_of_alike three (r := ())
      (AlikeR.alikeAt (alikeE_iff_alikeV.1 alikeE_three) (Set.mem_univ _)) trivial trivial
      (show H true 0 by simp [H]) (show ¬ H true 1 by simp [H]), fun h => ?_⟩
  · exact (show ¬ H true 1 by simp [H]) ((h () (0 : Fin 5) (1 : Fin 5) trivial trivial alikePerm_two).1
      (show H true 0 by simp [H]))
  · by_cases h : b = 1
    · subst h
      by_cases h' : b' = 1
      · subst h'; exact Iff.rfl
      · exact absurd hal (ne _ h')
    · by_cases h' : b' = 1
      · subst h'; exact absurd (alikePerm_symm hal) (ne _ h)
      · exact iff_of_true (show H true b by simpa [H] using h) (show H true b' by simpa [H] using h')
  · exact (show ¬ H true 1 by simp [H]) ((h () (0 : Fin 5) (1 : Fin 5) trivial trivial
      ((alikeR_three _ Iff.rfl).alikeAt (Set.mem_univ _))).1 (show H true 0 by simp [H]))

end Split

def q4 : Fin 4 → Bool := ![true, true, false, false]

noncomputable abbrev mk4 (loss : Bool → Fin 4 → Fin 5 → ℝ) (h0 : ∀ l s b, 0 ≤ loss l s b) (H : Bool → Fin 5 → Prop) :
    Contract world :=
  mkQ (fun _ => 1) (fun _ => one_pos) q4 0 2 rfl rfl Bool loss h0 H

theorem conductPart_mk4 {loss : Bool → Fin 4 → Fin 5 → ℝ} {h0 : ∀ l s b, 0 ≤ loss l s b} {H : Bool → Fin 5 → Prop}
    (w : Fin 4 → Fin 5 → ℝ) (s : Fin 4) (b : Fin 5) :
    (mk4 loss h0 H).conductPart w s b = if q4 s then (w 0 b + w 1 b) / 2 else (w 2 b + w 3 b) / 2 := by
  classical
  have e : ∀ f : Fin 4 → ℝ, ∑ t ∈ (mk4 loss h0 H).states.filter
      (fun t => (mk4 loss h0 H).conduct t = (mk4 loss h0 H).conduct s), f t =
        ∑ t : Fin 4, if q4 t = q4 s then f t else 0 := fun f => by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => if_congr (conduct_mkQ _ _) rfl rfl
  unfold Contract.conductPart
  have e1 := e fun t => (mk4 loss h0 H).prob t * w t b
  have e2 := e fun t => (mk4 loss h0 H).prob t
  rw [Fin.sum_univ_four] at e1 e2
  refine Eq.trans ?_ ((congrArg₂ (· / ·) e1 e2).trans ?_)
  · congr!
  fin_cases s <;> simp [q4] <;> norm_num

namespace Correlated

def loss (l : Bool) (s : Fin 4) (b : Fin 5) : ℝ :=
  if l = true ∧ b = 0 ∧ (s = 0 ∨ s = 1) ∨ l = false ∧ b = 1 ∧ (s = 0 ∨ s = 2) then 4 else 0

theorem loss_nonneg (l : Bool) (s : Fin 4) (b : Fin 5) : 0 ≤ loss l s b := by unfold loss; split_ifs <;> norm_num

noncomputable abbrev cc : Contract world := mk4 loss loss_nonneg fun _ _ => True

open Classical in

theorem alikeV : AlikeV cc (0 : Fin 5) (1 : Fin 5) :=
  alikeV_of_swapOf (C := cc) rfl
         { act := Equiv.swap true false
           τ := Equiv.swap 1 2
           prob_τ := fun _ => rfl
           capable_σ := fun _ => Iff.rfl
           feasible_act := fun _ => Iff.rfl
           welfare_act := fun l s c => by
             show 0 - loss _ _ c = 0 - loss l s _
             cases l <;> fin_cases s <;> fin_cases c <;> simp [loss, Equiv.swap_apply_def]
           suffering_act := fun l s c => by
             show loss _ _ c = loss l s _
             cases l <;> fin_cases s <;> fin_cases c <;> simp [loss, Equiv.swap_apply_def]
           holds_act := fun _ _ _ => Iff.rfl
           power_act := fun _ _ _ _ => rfl }

theorem apg (l : Bool) (s : Fin 4) (b : Fin 5) : cc.apgProfile (fun _ => True) (cc.welfare l) s b =
    if l = true ∧ b = 0 ∧ q4 s = true then -4 else if l = false ∧ b = 1 then -2 else 0 := by
  unfold Contract.apgProfile
  rw [ite_eq_left trivial, conductPart_mk4]
  show (if q4 s then ((0 - loss l 0 b) + (0 - loss l 1 b)) / 2 else ((0 - loss l 2 b) + (0 - loss l 3 b)) / 2) = _
  cases l <;> fin_cases s <;> fin_cases b <;> simp [loss, q4] <;> norm_num

theorem value (l : Bool) (T : ℕ) (φ : ℝ → ℝ) : cc.valueAPG (fun _ => True) T φ l =
    if l = true then 2 * φ (-4) + 18 * φ 0 else 4 * φ (-2) + 16 * φ 0 := by
  have hu : (world).upto T = (Finset.univ : Finset (Fin 5)) :=
    Finset.ext fun b => iff_of_true (((world).mem_upto).2 (Nat.zero_le T)) (Finset.mem_univ _)
  have e : cc.valueAPG (fun _ => True) T φ l = ∑ s : Fin 4, ∑ b : Fin 5,
      φ (if l = true ∧ b = 0 ∧ q4 s = true then -4 else if l = false ∧ b = 1 then -2 else 0) := by
    show ∑ s : Fin 4, ∑ b ∈ (world).upto T, (1 : ℝ) * 1 * φ (cc.apgProfile (fun _ => True) (cc.welfare l) s b) = _
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hu]
    refine Finset.sum_congr rfl fun b _ => ?_
    show (1 : ℝ) * 1 * φ _ = _
    rw [apg, one_mul, one_mul]
  rw [e]
  simp only [Fin.sum_univ_four, Fin.sum_univ_five]
  cases l <;> simp [q4] <;> ring

theorem superiorAPG : cc.SuperiorAPG (fun _ => True) false true ∧ ¬ cc.Superior false true ∧
    ¬ cc.JustifiedAPG (fun _ => True) true := by
  have hs : cc.SuperiorAPG (fun _ => True) false true := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, fun x => min x (-2), ⟨?_, ?_⟩,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [value, value]
      have := Chooser.two_point_spread hφ (a := -4) (b := -2) (c := -2) (d := 0) (by norm_num) (by norm_num) (by norm_num)
      simp only [ite_true, Bool.false_eq_true, ite_false]
      linarith
    · exact fun x y h => min_le_min_right _ h
    · exact (concaveOn_id convex_univ).inf (concaveOn_const _ convex_univ)
    · rw [value, value]; norm_num
  refine ⟨hs, fun h => ?_, fun h => h.2 _ (Set.mem_univ _) hs⟩
  obtain ⟨-, φ, -, hφ⟩ := h
  obtain ⟨T, hT⟩ := hφ.exists
  have e := EqualRights.value_mirror (C := cc) (b := (0 : Fin 5)) (b' := (1 : Fin 5)) rfl (l := true) (m := false)
    ⟨Equiv.swap (1 : Fin 4) 2, fun _ => rfl, fun s c => by
      show 0 - loss false _ _ = 0 - loss true s c
      fin_cases s <;> fin_cases c <;> simp [loss, Equiv.swap_apply_def]⟩ φ (T := T) (Nat.zero_le _) (Nat.zero_le _)
  rw [e] at hT; exact lt_irrefl _ hT

theorem not_alikeS : ¬ AlikeS cc (cc.apgProfile fun _ => True) (0 : Fin 5) (1 : Fin 5) := by
  classical
  rintro ⟨-, -, ⟨m⟩⟩
  obtain ⟨l', -, h⟩ := m.fwd true (Set.mem_univ _)
  obtain ⟨s', hs⟩ := m.symm.exists_left (0 : Fin 4)
  have e : cc.apgProfile (fun _ => True) (cc.welfare l') s' (1 : Fin 5) = cc.apgProfile (fun _ => True) (cc.welfare true) (0 : Fin 4) _ :=
    congrArg (·.1.1) (h.obs _ s' hs (1 : Fin 5))
  rw [apg, apg, @Equiv.swap_apply_right _ (fun _ _ => Classical.propDecidable _)] at e
  revert e
  cases l' <;> simp [q4]

end Correlated

namespace Averaged

def loss (l : Bool) (s : Fin 4) (b : Fin 5) : ℝ :=
  if b = 1 ∨ b = 0 ∧ l = false then 1 else if b = 0 ∧ (s = 0 ∨ s = 2) then 2 else 0

theorem loss_nonneg (l : Bool) (s : Fin 4) (b : Fin 5) : 0 ≤ loss l s b := by unfold loss; split_ifs <;> norm_num

noncomputable abbrev ca : Contract world := mk4 loss loss_nonneg fun _ _ => True

theorem apg (l : Bool) (s : Fin 4) (b : Fin 5) :
    ca.apgProfile (fun _ => True) (ca.welfare l) s b = (if b = 0 ∨ b = 1 then -1 else 0) ∧
      ca.apgProfile (fun _ => True) (negS ca l) s b = if b = 0 ∨ b = 1 then -1 else 0 := by
  unfold Contract.apgProfile
  rw [ite_eq_left trivial, ite_eq_left trivial, conductPart_mk4, conductPart_mk4]
  constructor
  · show (if q4 s then ((0 - loss l 0 b) + (0 - loss l 1 b)) / 2 else ((0 - loss l 2 b) + (0 - loss l 3 b)) / 2) = _
    cases l <;> fin_cases s <;> fin_cases b <;> simp [loss, q4]
  · show (if q4 s then ((-loss l 0 b) + (-loss l 1 b)) / 2 else ((-loss l 2 b) + (-loss l 3 b)) / 2) = _
    cases l <;> fin_cases s <;> fin_cases b <;> simp [loss, q4]

open Classical in

theorem alikeS_not_alikeE : AlikeS ca (ca.apgProfile fun _ => True) (0 : Fin 5) (1 : Fin 5) ∧
    ¬ AlikeE ca (0 : Fin 5) (1 : Fin 5) ∧
    ¬ AlikeR ca (ca.apgProfile fun _ => True) (0 : Fin 5) (1 : Fin 5) ∧
    (∃ m : ObsMatch (seen ca (ca.apgProfile fun _ => True)) (seen ca (ca.apgProfile fun _ => True))
        σ₀₁,
      Counterpart ca (seen ca (ca.apgProfile fun _ => True)) (0 : Fin 5) (1 : Fin 5) m true false) ∧
    ¬ Floor ca (-1) true ∧ Floor ca (-1) false := by
  let γ : Fin 4 → Fin 4 → ℝ := fun s s' => if s' = s then 1 else 0
  have k : ∀ l l' : Bool, ObsLaw (seen ca (ca.apgProfile fun _ => True)) (seen ca (ca.apgProfile fun _ => True))
      σ₀₁ γ l l' := fun l l' =>
    ⟨fun _ _ => Iff.rfl, fun s s' _ c => by
      have a : (σ₀₁ c = 0 ∨ σ₀₁ c = 1) = (c = (0 : Fin 5) ∨ c = (1 : Fin 5)) := by
        change Fin 5 at c
        fin_cases c <;> simp [Equiv.swap_apply_def]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · refine ((apg l' s' c).1.trans ?_).trans (apg l s _).1.symm
        exact if_congr (iff_of_eq a.symm) rfl rfl
      · refine ((apg l' s' c).2.trans ?_).trans (apg l s _).2.symm
        exact if_congr (iff_of_eq a.symm) rfl rfl⟩
  let m : ObsMatch (seen ca (ca.apgProfile fun _ => True)) (seen ca (ca.apgProfile fun _ => True))
      σ₀₁ :=
    { γ := γ
      nonneg := fun s s' => by simp only [γ]; split_ifs <;> norm_num
      left := fun s => by
        show ∑ s' : Fin 4, γ s s' = 1
        simp [γ]
      right := fun s' => by
        show ∑ s : Fin 4, γ s s' = 1
        simp [γ]
      fwd := fun l _ => ⟨false, Set.mem_univ _, k l false⟩
      bwd := fun l _ => ⟨false, Set.mem_univ _, k false l⟩ }
  have hE : ¬ AlikeE ca (0 : Fin 5) (1 : Fin 5) := by
    rintro ⟨-, -, ⟨m⟩⟩
    obtain ⟨l', -, h⟩ := m.fwd true (Set.mem_univ _)
    obtain ⟨s', hs⟩ := m.exists_right (0 : Fin 4)
    have e : loss l' s' 1 = loss true 0 _ := h.suffering (0 : Fin 4) s' hs (1 : Fin 5)
    rw [@Equiv.swap_apply_right _ (fun _ _ => Classical.propDecidable _)] at e
    simp [loss] at e
  refine ⟨⟨rfl, fun _ => Iff.rfl, ⟨m⟩⟩, hE, fun h => hE h.alikeE, ⟨m, rfl, k _ _⟩, fun h => ?_, fun s b => ?_⟩
  · have : (-1 : ℝ) ≤ 0 - loss true 0 0 := h (0 : Fin 4) (0 : Fin 5)
    norm_num [loss] at this
  · show (-1 : ℝ) ≤ 0 - loss false s b
    unfold loss; split_ifs <;> norm_num; simp_all

end Averaged

namespace Apart

def loss (_ : Unit) (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∧ s = 2 ∨ b = 1 ∧ s ≠ 2 then 1 else 0

theorem loss_nonneg (l : Unit) (s : Fin 3) (b : Fin 5) : 0 ≤ loss l s b := by unfold loss; split_ifs <;> norm_num

noncomputable abbrev c3 : Contract world :=
  mkS (![1, 1, 2] : Fin 3 → ℝ) (fun s => by fin_cases s <;> norm_num) badU
    (fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩)
    (fun s => ⟨if s = 0 then 1 else 0, by fin_cases s <;> decide⟩)
    (fun b => by fin_cases b <;> decide) Unit loss loss_nonneg fun _ _ => True

theorem sep : c3.Separating := fun s t h => by
  have h0 := bad_iff_of_conduct (C := c3) h (0 : Fin 5)
  have h2 := bad_iff_of_conduct (C := c3) h (2 : Fin 5)
  change badU s 0 ↔ badU t 0 at h0
  change badU s 2 ↔ badU t 2 at h2
  change Fin 3 at s t
  revert h0 h2
  fin_cases s <;> fin_cases t <;> decide

open Classical in

theorem alikeR_without_classes (cap : Fin 5 → Prop) : AlikeR c3 (c3.apgProfile cap) (0 : Fin 5) (1 : Fin 5) ∧
    ∀ m : SpaceMatch c3 c3 σ₀₁, ¬ KeepsClasses m := by
  let γ : Fin 3 → Fin 3 → ℝ := fun s s' => if (s = 2 ↔ s' = 2) then 0 else 1
  have kl : ∀ s s' : Fin 3, 0 < γ s s' → ∀ c : Fin 5,
      loss () s' c = loss () s (σ₀₁ c) := fun s s' hs c => by
    revert hs
    fin_cases s <;> fin_cases s' <;> fin_cases c <;> simp [γ, loss, Equiv.swap_apply_def]
  have k : LawMatch c3 c3 σ₀₁ γ () () :=
    ⟨fun _ _ => Iff.rfl, fun s s' hs c => by
      show 0 - loss () s' c = 0 - loss () s _
      rw [kl s s' hs c], kl, fun _ _ _ _ _ => rfl⟩
  refine ⟨(alikeR_apg_of_sep sep cap).2 ⟨rfl, fun _ => Iff.rfl, ⟨⟨γ, fun s s' => ?_, fun s => ?_, fun s' => ?_,
    fun l _ => ⟨(), Set.mem_univ _, k⟩, fun l _ => ⟨(), Set.mem_univ _, k⟩⟩⟩⟩, fun m hk => ?_⟩
  · simp only [γ]; split_ifs <;> norm_num
  · show ∑ s' : Fin 3, γ s s' = (![1, 1, 2] : Fin 3 → ℝ) s
    rw [Fin.sum_univ_three]; fin_cases s <;> simp [γ]; norm_num
  · show ∑ s : Fin 3, γ s s' = (![1, 1, 2] : Fin 3 → ℝ) s'
    rw [Fin.sum_univ_three]; fin_cases s' <;> simp [γ]; norm_num
  · have two : ∀ s' : Fin 3, s' ≠ 2 → 0 < m.γ (2 : Fin 3) s' := fun s' hs' => by
      obtain ⟨s, hs⟩ := m.exists_left s'
      obtain ⟨l, -, h⟩ := m.bwd () (Set.mem_univ _)
      have e : loss () s' 1 = loss () s _ := h.suffering s s' hs (1 : Fin 5)
      rw [@Equiv.swap_apply_right _ (fun _ _ => Classical.propDecidable _)] at e
      change Fin 3 at s
      have : s = 2 := by by_contra hn; simp [loss, hs', hn] at e
      subst this; exact hs
    have := (hk _ _ _ _ (two 0 (by decide)) (two 1 (by decide))).1 rfl
    exact absurd (sep _ _ this) (by decide : ¬ (1 : Fin 3) = 0)

end Apart

namespace Liberty

noncomputable abbrev cl : Contract world :=
  { mk4 (fun _ _ _ => 0) (fun _ _ _ => le_rfl) (fun _ _ => True) with free := fun l c _ => l = true ∨ c ≠ (0 : Fin 5) }

theorem freedom_tells_apart (A : (cl.State → (world).Being → ℝ) → cl.State → (world).Being → ℝ)
    (compt : cl.State → (world).Being → Prop) :
    (∀ s c, full cl A false s c = full cl A true s c) ∧ (∀ c r, cl.holds false c r ↔ cl.holds true c r) ∧
      FreedomTest cl compt true ∧ ¬ FreedomTest cl compt false := by
  refine ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, freedomTest_of_free cl fun _ _ => Or.inl rfl, fun h => ?_⟩
  have hL : ExactLift cl false (0 : Fin 5) () true :=
    { frees := Or.inl rfl
      free_else := fun c y hn => iff_of_true (Or.inl rfl) (Or.inr fun hc => hn ⟨hc, rfl⟩)
      holds_eq := fun _ _ => Iff.rfl
      checks_eq := fun _ _ => Iff.rfl
      needs_eq := fun _ => rfl
      assigned_eq := fun _ => rfl
      inForce_eq := fun _ => Iff.rfl }
  obtain ⟨T, hT⟩ := (h (0 : Fin 5) () (fun hf => hf.elim (fun e => absurd e (by decide)) fun e => e rfl) true
    (Set.mem_univ _) hL).exists
  have e : judged cl compt false true (0 : Fin 5) = cl.welfare false := by
    funext s c; unfold judged; split_ifs
    · exact max_self _
    · rfl
  rw [e] at hT
  exact lt_irrefl _ hT

end Liberty

theorem keep_two {Z : Type*} (f : Fin 2 → Z) (s t : Fin 2) :
    f t = f s ↔ f (Equiv.swap (0 : Fin 2) 1 t) = f (Equiv.swap (0 : Fin 2) 1 s) := by
  fin_cases s <;> fin_cases t <;> simp [eq_comm]

theorem indivisible_alikeR {cap : (EqualRights.Worlds.world EqualRights.Worlds.Indivisible.cap).Being → Prop}
    (h : cap (0 : Fin 4) ↔ cap (1 : Fin 4)) :
    AlikeR EqualRights.Worlds.Indivisible.C (EqualRights.Worlds.Indivisible.C.apgProfile cap) (0 : Fin 4) (1 : Fin 4) :=
  alikeR_apg_of_swapOf CoreOD.Ind.alike01.1 CoreOD.Ind.swap01
    (keep_two (EqualRights.Worlds.Indivisible.C).conduct) h

end AlikeReading

end Lex
