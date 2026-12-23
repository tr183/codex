import Lex.CaseLot

open Finset Filter

namespace Lex.CaseLotTests

open Classical
open Contract

section Reads

variable {W : World} (C : Contract W)

theorem floor_iff (t : ℝ) (l : C.Law) : Floor C t l ↔ ∀ s b, t ≤ C.welfare l s b := Iff.rfl

theorem apg_negS_cap {cap : W.Being → Prop} {b : W.Being} (hb : cap b) (l : C.Law) (s : C.State) :
    C.apgProfile cap (negS C l) s b = C.conductPart (negS C l) s b := by
  simp only [Contract.apgProfile, if_pos hb]

theorem apg_negS_noncap {cap : W.Being → Prop} {b : W.Being} (hb : ¬ cap b) (l : C.Law) (s : C.State) :
    C.apgProfile cap (negS C l) s b = - C.suffering l s b := by
  simp only [Contract.apgProfile, if_neg hb, negS]

theorem judged_holder (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (s : C.State)
    (h : compt s b) : judged C compt l l' b s b = max (C.welfare l' s b) (C.welfare l s b) := by
  simp [judged, h]

end Reads

section Coupling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def IsCoupling (t : ι → ℝ) (p : Finset ι → ℝ) : Prop :=
  (∀ L, 0 ≤ p L) ∧ ∑ L, p L = 1 ∧ ∀ i, ∑ L, p L * (if i ∈ L then 1 else 0) = t i

def expect (p : Finset ι → ℝ) (h : Finset ι → ℝ) : ℝ := ∑ L, p L * h L

def FaceEq (h : Finset ι → ℝ) : Prop :=
  ∀ L i j, i ≠ j → i ∉ L → j ∉ L → h L + h (insert i (insert j L)) = h (insert i L) + h (insert j L)

def Affine (h : Finset ι → ℝ) : Prop := ∃ (c : ℝ) (d : ι → ℝ), ∀ L, h L = c + ∑ i ∈ L, d i

theorem sum_mem_eq (L : Finset ι) (d : ι → ℝ) : ∑ i ∈ L, d i = ∑ i, d i * (if i ∈ L then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp

theorem expect_affine {t : ι → ℝ} {p : Finset ι → ℝ} (hp : IsCoupling t p) (c : ℝ) (d : ι → ℝ) :
    expect p (fun L => c + ∑ i ∈ L, d i) = c + ∑ i, d i * t i := by
  unfold expect
  have e : ∀ L : Finset ι, p L * (c + ∑ i ∈ L, d i) =
      c * p L + ∑ i, d i * (p L * (if i ∈ L then 1 else 0)) := by
    intro L
    rw [sum_mem_eq L d, mul_add, Finset.mul_sum, mul_comm (p L) c]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl fun L _ => e L, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2.1, mul_one,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, hp.2.2 i]

theorem sum_prod_ite (f g : ι → ℝ) :
    ∑ L : Finset ι, ∏ i, (if i ∈ L then f i else g i) = ∏ i, (f i + g i) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

def prodLaw (t : ι → ℝ) (L : Finset ι) : ℝ := ∏ i, (if i ∈ L then t i else 1 - t i)

theorem prodLaw_pos {t : ι → ℝ} (ht : ∀ i, 0 < t i ∧ t i < 1) (L : Finset ι) : 0 < prodLaw t L :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith [ht i]

theorem prodLaw_coupling {t : ι → ℝ} (ht : ∀ i, 0 < t i ∧ t i < 1) : IsCoupling t (prodLaw t) := by
  refine ⟨fun L => (prodLaw_pos ht L).le, ?_, fun i0 => ?_⟩
  · unfold prodLaw
    rw [sum_prod_ite]
    exact Finset.prod_eq_one fun i _ => by ring
  · have key : ∀ L : Finset ι, prodLaw t L * (if i0 ∈ L then 1 else 0) =
        ∏ i, (if i ∈ L then t i else (if i = i0 then 0 else 1 - t i)) := by
      intro L
      by_cases h : i0 ∈ L
      · rw [if_pos h, mul_one]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ L
        · simp [hi]
        · have : i ≠ i0 := fun e => hi (e ▸ h)
          simp [hi, this]
      · rw [if_neg h, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [h])).symm
    simp only [key]
    rw [sum_prod_ite]
    rw [Finset.prod_eq_single i0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i0) h

def faceMove (L : Finset ι) (i j : ι) (M : Finset ι) : ℝ :=
  (if M = L then 1 else 0) + (if M = insert i (insert j L) then 1 else 0) -
    (if M = insert i L then 1 else 0) - (if M = insert j L then 1 else 0)

theorem sum_faceMove (L : Finset ι) (i j : ι) (g : Finset ι → ℝ) :
    ∑ M, faceMove L i j M * g M = g L + g (insert i (insert j L)) - g (insert i L) - g (insert j L) := by
  simp only [faceMove, add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem faceMove_marginal {L : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∉ L) (hj : j ∉ L) (m : ι) :
    ∑ M, faceMove L i j M * (if m ∈ M then 1 else 0) = 0 := by
  rw [sum_faceMove]
  by_cases hm : m = i
  · subst hm; simp [hi, hij]
  · by_cases hm' : m = j
    · subst hm'; simp [hj, hm, hij]
    · simp [hm, hm']

theorem coupling_criterion {t : ι → ℝ} (ht : ∀ i, 0 < t i ∧ t i < 1) (h : Finset ι → ℝ) :
    ((∀ p q, IsCoupling t p → IsCoupling t q → expect p h = expect q h) ↔ FaceEq h) ∧
      (FaceEq h ↔ Affine h) := by
  have aff_inv : Affine h → ∀ p q, IsCoupling t p → IsCoupling t q → expect p h = expect q h := by
    rintro ⟨c, d, hcd⟩ p q hp hq
    have e : h = fun L => c + ∑ i ∈ L, d i := funext hcd
    rw [e, expect_affine hp, expect_affine hq]
  have face_aff : FaceEq h → Affine h := by
    intro hf
    refine ⟨h ∅, fun i => h {i} - h ∅, ?_⟩
    have step : ∀ L : Finset ι, ∀ i ∉ L, h (insert i L) = h L + (h {i} - h ∅) := by
      intro L
      induction L using Finset.induction_on with
      | empty => intro i _; simp
      | insert j L0 hj ih =>
        intro i hi
        have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self _ _)
        have hi0 : i ∉ L0 := fun h' => hi (Finset.mem_insert_of_mem h')
        have := hf L0 i j hij hi0 hj
        rw [ih i hi0] at this
        linarith
    intro L
    induction L using Finset.induction_on with
    | empty => simp
    | insert j L0 hj ih => rw [step L0 j hj, ih, Finset.sum_insert hj]; ring
  have inv_face : (∀ p q, IsCoupling t p → IsCoupling t q → expect p h = expect q h) → FaceEq h := by
    intro hinv L i j hij hi hj
    have hπ := prodLaw_coupling ht
    set ε := min (prodLaw t (insert i L)) (prodLaw t (insert j L)) with hε
    have hεpos : 0 < ε := lt_min (prodLaw_pos ht _) (prodLaw_pos ht _)
    have hε1 : ε ≤ prodLaw t (insert i L) := min_le_left _ _
    have hε2 : ε ≤ prodLaw t (insert j L) := min_le_right _ _
    set p : Finset ι → ℝ := fun M => prodLaw t M + ε * faceMove L i j M with hpdef
    have hne1 : insert i L ≠ L := fun e => hi (e ▸ Finset.mem_insert_self i L)
    have hne2 : insert i L ≠ insert i (insert j L) := by
      intro e
      have : j ∈ insert i L := e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j L)
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hij h'.symm
      · exact hj h'
    have hne3 : insert i L ≠ insert j L := by
      intro e
      have : i ∈ insert j L := e ▸ Finset.mem_insert_self i L
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hij h'
      · exact hi h'
    have hne4 : insert j L ≠ L := fun e => hj (e ▸ Finset.mem_insert_self j L)
    have hne5 : insert j L ≠ insert i (insert j L) := by
      intro e
      have : i ∈ insert j L := e ▸ Finset.mem_insert_self i _
      rcases Finset.mem_insert.1 this with h' | h'
      · exact hij h'
      · exact hi h'
    have hp : IsCoupling t p := by
      refine ⟨fun M => ?_, ?_, fun m => ?_⟩
      · show 0 ≤ prodLaw t M + ε * faceMove L i j M
        by_cases h1 : M = insert i L
        · subst h1
          have : faceMove L i j (insert i L) = -1 := by
            simp [faceMove, hne1, hne2, hne3]
          rw [this]; linarith
        · by_cases h2 : M = insert j L
          · subst h2
            have : faceMove L i j (insert j L) = -1 := by
              simp [faceMove, hne4, hne5, hne3.symm]
            rw [this]; linarith
          · have : 0 ≤ faceMove L i j M := by
              simp only [faceMove, h1, h2, if_false, sub_zero]
              split_ifs <;> norm_num
            nlinarith [prodLaw_pos ht M]
      · have h1 := sum_faceMove L i j (fun _ => 1)
        simp only [mul_one] at h1
        simp only [hpdef, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hπ.2.1]
        ring
      · simp only [hpdef, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
          faceMove_marginal hij hi hj m, hπ.2.2 m]
        ring
    have heq := hinv p (prodLaw t) hp hπ
    unfold expect at heq
    simp only [hpdef, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_faceMove] at heq
    have : ε * (h L + h (insert i (insert j L)) - h (insert i L) - h (insert j L)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hεpos.ne'
    · linarith
  exact ⟨⟨inv_face, fun hf => aff_inv (face_aff hf)⟩,
    ⟨face_aff, fun ha => inv_face (aff_inv ha)⟩⟩

def DependsOn (k : Finset ι → ℝ) (i : ι) : Prop := ∀ L L', (i ∈ L ↔ i ∈ L') → k L = k L'

noncomputable def ind (h : Finset ι → ℝ) (c : ℝ) (L : Finset ι) : ℝ := if h L ≤ c then 1 else 0

theorem affine_01 {k : Finset ι → ℝ} (ha : Affine k) (h01 : ∀ L, k L = 0 ∨ k L = 1) :
    (∀ L L', k L = k L') ∨ ∃ i, DependsOn k i := by
  obtain ⟨c, d, hcd⟩ := ha
  have hc : k ∅ = c := by rw [hcd]; simp
  have hd : ∀ i, k {i} = c + d i := fun i => by rw [hcd]; simp
  have two : ∀ i j, i ≠ j → d i = 0 ∨ d j = 0 := by
    intro i j hij
    have hij2 : k {i, j} = c + d i + d j := by
      rw [hcd, Finset.sum_insert (by simpa using hij), Finset.sum_singleton]; ring
    have e0 := h01 ∅
    have e1 := h01 {i}
    have e2 := h01 {j}
    have e3 := h01 {i, j}
    rw [hc] at e0; rw [hd i] at e1; rw [hd j] at e2; rw [hij2] at e3
    rcases e0 with h0 | h0 <;> rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;>
      rcases e3 with h3 | h3 <;>
      first | (left; linarith) | (right; linarith) | (exfalso; linarith)
  by_cases hall : ∀ i, d i = 0
  · left; intro L L'; rw [hcd, hcd]; simp [hall]
  · push_neg at hall
    obtain ⟨i, hi⟩ := hall
    right; refine ⟨i, fun L L' hLL' => ?_⟩
    have red : ∀ M : Finset ι, ∑ j ∈ M, d j = if i ∈ M then d i else 0 := by
      intro M
      by_cases hiM : i ∈ M
      · rw [if_pos hiM]
        exact Finset.sum_eq_single i (fun j _ hj => (two i j (Ne.symm hj)).resolve_left hi)
          (fun h => absurd hiM h)
      · rw [if_neg hiM]
        exact Finset.sum_eq_zero fun j hj => (two i j (fun e => hiM (e ▸ hj))).resolve_left hi
    rw [hcd, hcd, red, red]
    by_cases h1 : i ∈ L
    · rw [if_pos h1, if_pos (hLL'.1 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hLL'.2 h))]

def splice (i : ι) (L M : Finset ι) : Finset ι := if i ∈ L then insert i (M.erase i) else M.erase i

theorem mem_splice_i (i : ι) (L M : Finset ι) : i ∈ splice i L M ↔ i ∈ L := by
  unfold splice; split_ifs with h <;> simp [h]

theorem mem_splice_j {i j : ι} (hij : i ≠ j) (L M : Finset ι) : j ∈ splice i L M ↔ j ∈ M := by
  unfold splice; split_ifs <;> simp [Ne.symm hij]

theorem nested_same_lot {h : Finset ι → ℝ} {c c' : ℝ} (hcc : c ≤ c') {i j : ι} (hij : i ≠ j)
    (hi : DependsOn (ind h c) i) (hj : DependsOn (ind h c') j) {L0 M0 : Finset ι} (hL0 : h L0 ≤ c)
    (hM0 : ¬ h M0 ≤ c') : False := by
  set N := splice i L0 M0
  have h1 : ind h c N = ind h c L0 := hi N L0 (mem_splice_i i L0 M0)
  have h2 : ind h c' N = ind h c' M0 := hj N M0 (mem_splice_j hij L0 M0)
  simp only [ind, hL0, hM0, if_true, if_false] at h1 h2
  split_ifs at h1 h2 <;> linarith

theorem dist_invariant_iff {t : ι → ℝ} (ht : ∀ i, 0 < t i ∧ t i < 1) (h : Finset ι → ℝ) :
    (∀ c p q, IsCoupling t p → IsCoupling t q → expect p (ind h c) = expect q (ind h c)) ↔
      ((∀ L L', h L = h L') ∨ ∃ i, ∀ L L', (i ∈ L ↔ i ∈ L') → h L = h L') := by
  constructor
  · intro hinv
    have each : ∀ c, (∀ L L', ind h c L = ind h c L') ∨ ∃ i, DependsOn (ind h c) i := fun c =>
      affine_01 (((coupling_criterion ht _).2.1) (((coupling_criterion ht _).1.1) (hinv c)))
        (fun L => by unfold ind; split_ifs <;> simp)
    by_cases hex : ∃ c i, DependsOn (ind h c) i ∧ ∃ L0 M0, h L0 ≤ c ∧ ¬ h M0 ≤ c
    · obtain ⟨c0, i, hi, L0, M0, hL0, hM0⟩ := hex
      right; refine ⟨i, ?_⟩
      have half : ∀ L L', (i ∈ L ↔ i ∈ L') → h L' ≤ h L := by
        intro L L' hLL'
        have key : ind h (h L) L' = ind h (h L) L := by
          rcases each (h L) with hk | ⟨j, hj⟩
          · exact hk L' L
          · by_cases hji : j = i
            · subst hji; exact hj L' L hLL'.symm
            · by_cases hM : ∃ M, ¬ h M ≤ h L
              · obtain ⟨M, hM⟩ := hM
                rcases le_total c0 (h L) with hle | hle
                · exact (nested_same_lot hle (Ne.symm hji) hi hj hL0 hM).elim
                · exact (nested_same_lot hle hji hj hi (le_refl (h L)) hM0).elim
              · push_neg at hM
                simp [ind, hM]
        simp only [ind, le_refl, if_true] at key
        split_ifs at key with hh
        · exact hh
        · norm_num at key
      exact fun L L' hLL' => le_antisymm (half L' L hLL'.symm) (half L L' hLL')
    · left
      push_neg at hex
      have half : ∀ L L', h L' ≤ h L := by
        intro L L'
        have key : ind h (h L) L' = ind h (h L) L := by
          rcases each (h L) with hk | ⟨j, hj⟩
          · exact hk L' L
          · have := fun M0 => hex (h L) j hj L M0 (le_refl _)
            simp [ind, this]
        simp only [ind, le_refl, if_true] at key
        split_ifs at key with hh
        · exact hh
        · norm_num at key
      exact fun L L' => le_antisymm (half L' L) (half L L')
  · intro hdep c p q hp hq
    have aff : Affine (ind h c) := by
      rcases hdep with hk | ⟨i, hi⟩
      · refine ⟨ind h c ∅, fun _ => 0, fun L => ?_⟩
        simp only [Finset.sum_const_zero, add_zero]
        unfold ind; rw [hk L ∅]
      · refine ⟨ind h c ∅, fun j => if j = i then ind h c {i} - ind h c ∅ else 0, fun L => ?_⟩
        rw [Finset.sum_ite_eq']
        by_cases hiL : i ∈ L
        · rw [if_pos hiL]
          have : ind h c L = ind h c {i} := by
            unfold ind; rw [hi L {i} (by simp [hiL])]
          rw [this]; ring
        · rw [if_neg hiL, add_zero]
          unfold ind; rw [hi L ∅ (by simp [hiL])]
    exact ((coupling_criterion ht _).1.2 ((coupling_criterion ht _).2.2 aff)) p q hp hq

end Coupling

section Floor

variable {W : World} {C : Contract W} {S0 : Type}

theorem fairLot_both {β : C.State → S0} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {σ : C.State → Bool}
    (hσ : CaseLot.FairLot C β t σ) (s : C.State) (v : Bool) : ∃ s', β s' = β s ∧ σ s' = v := by
  by_contra hno
  push_neg at hno
  set F : S0 → Bool → ℝ := fun z c => if z = β s ∧ c = v then 1 else 0 with hF
  have key := hσ F
  have lhs : ∑ s' ∈ C.states, C.prob s' * F (β s') (σ s') = 0 :=
    Finset.sum_eq_zero fun s' _ => by
      have : ¬ (β s' = β s ∧ σ s' = v) := fun h => hno s' h.1 h.2
      simp [hF, this]
  have hpos : 0 < ∑ s' ∈ C.states, C.prob s' * (t * F (β s') true + (1 - t) * F (β s') false) := by
    refine Finset.sum_pos' (fun s' _ => mul_nonneg (C.prob_pos s').le ?_) ⟨s, C.mem_states s, ?_⟩
    · simp only [hF]; split_ifs <;> nlinarith
    · simp only [hF]
      cases v <;> simp <;>
        first | nlinarith [C.prob_pos s] | exact mul_pos (C.prob_pos s) (by linarith) |
          exact ⟨C.prob_pos s, by linarith⟩ | exact C.prob_pos s
  linarith

theorem floor_lots_iff {K : Type} (k : S0 → W.Being → K) {β : C.State → S0} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    {X Y : K → S0 → W.Being → ℝ} {σ σ' : K → C.State → Bool} {l l' : C.Law}
    (hσ : ∀ κ, CaseLot.FairLot C β t (σ κ)) (hσ' : ∀ κ, CaseLot.FairLot C β t (σ' κ))
    (hl : ∀ s b, C.welfare l s b = if σ (k (β s) b) s then X (k (β s) b) (β s) b else Y (k (β s) b) (β s) b)
    (hl' : ∀ s b, C.welfare l' s b = if σ' (k (β s) b) s then X (k (β s) b) (β s) b else Y (k (β s) b) (β s) b)
    (θ : ℝ) : Floor C θ l ↔ Floor C θ l' := by
  have one : ∀ (ρ ρ' : K → C.State → Bool) (m m' : C.Law), (∀ κ, CaseLot.FairLot C β t (ρ' κ)) →
      (∀ s b, C.welfare m s b = if ρ (k (β s) b) s then X (k (β s) b) (β s) b else Y (k (β s) b) (β s) b) →
      (∀ s b, C.welfare m' s b = if ρ' (k (β s) b) s then X (k (β s) b) (β s) b else Y (k (β s) b) (β s) b) →
      Floor C θ m' → Floor C θ m := by
    intro ρ ρ' m m' hρ' hm hm' hf s b
    obtain ⟨s', hβ, hv⟩ := fairLot_both h0 h1 (hρ' (k (β s) b)) s (ρ (k (β s) b) s)
    have := hf s' b
    rw [hm' s' b, hβ, hv] at this
    rw [hm s b]; exact this
  exact ⟨one σ' σ l' l hσ hl' hl, one σ σ' l l' hσ' hl hl'⟩

theorem floor_gap {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (d : ι → ℝ) :
    let P := ∑ i, max (d i) 0
    let N := ∑ i, max (- d i) 0
    (∀ L : Finset ι, c - N ≤ c + ∑ i ∈ L, d i) ∧
      c + ∑ i ∈ Finset.univ.filter (fun i => d i < 0), d i = c - N ∧
      min (c + ∑ i ∈ (∅ : Finset ι), d i) (c + ∑ i ∈ Finset.univ, d i) = c + min 0 (P - N) ∧
      (c + min 0 (P - N)) - (c - N) = min P N := by
  intro P N
  have hsplit : ∑ i, d i = P - N := by
    simp only [P, N, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (show (0 : ℝ) ≤ - d i by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (show - d i ≤ 0 by linarith)]; ring
  refine ⟨fun L => ?_, ?_, ?_, ?_⟩
  · have hle : ∑ i ∈ L, (- max (- d i) 0) ≤ ∑ i ∈ L, d i :=
      Finset.sum_le_sum fun i _ => by
        rcases le_total (d i) 0 with h | h
        · rw [max_eq_left (show (0 : ℝ) ≤ - d i by linarith)]; linarith
        · rw [max_eq_right (show - d i ≤ 0 by linarith)]; linarith
    have hge : - N ≤ ∑ i ∈ L, (- max (- d i) 0) := by
      simp only [N, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L) fun i _ _ => le_max_right _ _
    linarith
  · have : ∑ i ∈ Finset.univ.filter (fun i => d i < 0), d i = - N := by
      rw [Finset.sum_filter]
      simp only [N, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [max_eq_left (show (0 : ℝ) ≤ - d i by linarith)]; ring
      · rw [max_eq_right (show - d i ≤ 0 by linarith)]; ring
    rw [this]; ring
  · simp only [Finset.sum_empty, add_zero, hsplit]
    rcases le_total 0 (P - N) with h | h
    · rw [min_eq_left (show c ≤ c + (P - N) by linarith), min_eq_left h]; ring
    · rw [min_eq_right (show c + (P - N) ≤ c by linarith), min_eq_right h]
  · rcases le_total P N with h | h
    · rw [min_eq_right (show P - N ≤ 0 by linarith), min_eq_left h]; ring
    · rw [min_eq_left (show (0 : ℝ) ≤ P - N by linarith), min_eq_right h]; ring

theorem floor_differs {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    let w : Bool × Bool → ℝ := fun c => 1 + (if c.1 then 1 else 0) - (if c.2 then 1 else 0)
    (∑ c : Bool × Bool, CaseLot.common t c * w c = 1) ∧ (∑ c : Bool × Bool, CaseLot.indep t c * w c = 1) ∧
      (∀ c, CaseLot.common t c ≠ 0 → 1 ≤ w c) ∧ (CaseLot.indep t (false, true) ≠ 0 ∧ w (false, true) = 0) := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [w, CaseLot.common, Fintype.sum_prod_type, Fintype.sum_bool]; try ring
  · simp [w, CaseLot.indep, Fintype.sum_prod_type, Fintype.sum_bool]; try ring
  · rintro ⟨a, b⟩ hc
    cases a <;> cases b <;> simp_all [w, CaseLot.common]
  · refine ⟨?_, by simp [w]⟩
    have e : CaseLot.indep t (false, true) = (1 - t) * t := by simp [CaseLot.indep]
    rw [e]; exact mul_ne_zero (sub_pos.2 h1).ne' h0.ne'

theorem kind_floor_differs {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    let w : Bool × Bool → ℝ := fun c => -7/2 + 7/2 * (if c.1 then 1 else 0) - 5/2 * (if c.2 then 1 else 0)
    (∀ c, CaseLot.common t c ≠ 0 → -7/2 ≤ w c) ∧ (CaseLot.indep t (false, true) ≠ 0 ∧ w (false, true) = -6) := by
  intro w
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ hc
    cases a <;> cases b <;> simp_all [w, CaseLot.common] <;> norm_num
  · refine ⟨?_, by simp [w]; norm_num⟩
    have e : CaseLot.indep t (false, true) = (1 - t) * t := by simp [CaseLot.indep]
    rw [e]; exact mul_ne_zero (sub_pos.2 h1).ne' h0.ne'

end Floor

section Suffering

variable {W : World} (C : Contract W) {S0 : Type}

theorem valueP_apg_cases_eq {K : Type} {cap : W.Being → Prop} (ks : W.Being → Finset K) {β : C.State → S0}
    {κ : S0 → W.Being → Bool} (hκ : ∀ s, C.conduct s = κ (β s)) {t : ℝ} {X Y : K → S0 → W.Being → ℝ}
    {σ σ' : K → W.Being → C.State → Bool} {U V : S0 → W.Being → ℝ} {ρ ρ' : W.Being → C.State → Bool}
    {w w' : C.State → W.Being → ℝ}
    (hσ : ∀ b, cap b → ∀ k ∈ ks b, CaseLot.FairLot C β t (σ k b))
    (hσ' : ∀ b, cap b → ∀ k ∈ ks b, CaseLot.FairLot C β t (σ' k b))
    (hl : ∀ b, cap b → ∀ s, w s b = ∑ k ∈ ks b, if σ k b s then X k (β s) b else Y k (β s) b)
    (hl' : ∀ b, cap b → ∀ s, w' s b = ∑ k ∈ ks b, if σ' k b s then X k (β s) b else Y k (β s) b)
    (hρ : ∀ b, ¬ cap b → CaseLot.FairLot C β t (ρ b)) (hρ' : ∀ b, ¬ cap b → CaseLot.FairLot C β t (ρ' b))
    (hn : ∀ b, ¬ cap b → ∀ s, w s b = if ρ b s then U (β s) b else V (β s) b)
    (hn' : ∀ b, ¬ cap b → ∀ s, w' s b = if ρ' b s then U (β s) b else V (β s) b)
    (T : ℕ) (φ : ℝ → ℝ) : C.valueP T φ (C.apgProfile cap w) = C.valueP T φ (C.apgProfile cap w') := by
  rw [C.valueP_eq_beings, C.valueP_eq_beings]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  by_cases hb : cap b
  · have hcp : ∀ s, C.conductPart w s b = C.conductPart w' s b := by
      intro s
      unfold Contract.conductPart
      congr 1
      have one : ∀ (ρ0 : K → W.Being → C.State → Bool), (∀ k ∈ ks b, CaseLot.FairLot C β t (ρ0 k b)) →
          ∀ k ∈ ks b, ∑ s' ∈ C.states, (if C.conduct s' = C.conduct s then
              C.prob s' * (if ρ0 k b s' then X k (β s') b else Y k (β s') b) else 0) =
            ∑ s' ∈ C.states, C.prob s' * (t * (if κ (β s') = C.conduct s then X k (β s') b else 0) +
              (1 - t) * (if κ (β s') = C.conduct s then Y k (β s') b else 0)) := by
        intro ρ0 hρ0 k hk
        have key := hρ0 k hk (fun z c => if κ z = C.conduct s then (if c then X k z b else Y k z b) else 0)
        refine Eq.trans ?_ (Eq.trans key ?_)
        · refine Finset.sum_congr rfl fun s' _ => ?_
          simp only [hκ s']
          by_cases h : κ (β s') = C.conduct s <;> by_cases h2 : ρ0 k b s' = true <;> simp [h, h2]
        · refine Finset.sum_congr rfl fun s' _ => ?_
          by_cases h : κ (β s') = C.conduct s <;> simp [h]
      have expand : ∀ (v : C.State → ℝ) (g : K → C.State → ℝ), (∀ s', v s' = ∑ k ∈ ks b, g k s') →
          ∑ s' ∈ C.states.filter (fun s' => C.conduct s' = C.conduct s), C.prob s' * v s' =
            ∑ k ∈ ks b, ∑ s' ∈ C.states, (if C.conduct s' = C.conduct s then C.prob s' * g k s' else 0) := by
        intro v g hv
        rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [hv s', Finset.mul_sum]
        split_ifs with h <;> simp [h]
      rw [expand (fun s' => w s' b) _ (hl b hb), expand (fun s' => w' s' b) _ (hl' b hb)]
      exact Finset.sum_congr rfl fun k hk => (one σ (hσ b hb) k hk).trans (one σ' (hσ' b hb) k hk).symm
    simp only [Contract.apgProfile, if_pos hb, hcp]
  · simp only [Contract.apgProfile, if_neg hb]
    have key := hρ b hb (fun z c => φ (if c then U z b else V z b))
    have key' := hρ' b hb (fun z c => φ (if c then U z b else V z b))
    calc ∑ s ∈ C.states, C.prob s * φ (w s b)
        = ∑ s ∈ C.states, C.prob s * (fun z (c : Bool) => φ (if c then U z b else V z b)) (β s) (ρ b s) :=
          Finset.sum_congr rfl fun s _ => by rw [hn b hb s]
      _ = _ := key
      _ = _ := key'.symm
      _ = ∑ s ∈ C.states, C.prob s * φ (w' s b) :=
          Finset.sum_congr rfl fun s _ => by rw [hn' b hb s]

variable {C}

theorem sufferingTest_congr {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l l' : C.Law}
    (hw : ∀ T φ, C.valueP T φ (A (C.welfare l)) = C.valueP T φ (A (C.welfare l')))
    (hs : ∀ T φ, C.valueP T φ (A (negS C l)) = C.valueP T φ (A (negS C l'))) (S : Set C.Law) :
    (SufferingTest C A S l ↔ SufferingTest C A S l') ∧
      ∀ m, ((SuperiorP C (A (negS C l)) (A (negS C m)) → ExcusedV C A m l) ↔
        (SuperiorP C (A (negS C l')) (A (negS C m)) → ExcusedV C A m l')) := by
  refine ⟨?_, fun m => ?_⟩
  · simp only [SufferingTest, ExcusedV, SuperiorP, PrefersP, hw, hs]
  · simp only [ExcusedV, SuperiorP, PrefersP, hw, hs]

theorem suffering_differs :
    let S1 : Bool × Bool → ℝ := fun c => 1 + (if c.1 then 1 else 0) - (if c.2 then 1 else 0)
    let S2 : Bool × Bool → ℝ := fun c => 1 - (if c.1 then 1 else 0) + (if c.2 then 1 else 0)
    (∑ c : Bool × Bool, CaseLot.common (1/2) c * (min (- S1 c) (-1) + min (- S2 c) (-1)) = -2) ∧
      (∑ c : Bool × Bool, CaseLot.indep (1/2) c * (min (- S1 c) (-1) + min (- S2 c) (-1)) = -5/2) := by
  intro S1 S2
  refine ⟨?_, ?_⟩ <;>
    simp [S1, S2, CaseLot.common, CaseLot.indep, Fintype.sum_prod_type, Fintype.sum_bool, min_def] <;> norm_num

end Suffering

section Freedom

variable {W : World} {C : Contract W} {S0 : Type}

theorem weighedFreedomStrict_congr {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l l' : C.Law} (hfree : ∀ b x, C.free l b x ↔ C.free l' b x)
    (hfeas : ∀ b x, lift l b x ∈ C.feasible ↔ lift l' b x ∈ C.feasible)
    (hv : ∀ T, C.value T id l = C.value T id l')
    (hj : ∀ b x T, valueP C T id (judged C compt l (lift l b x) b) =
      valueP C T id (judged C compt l' (lift l' b x) b)) :
    WeighedFreedomStrict C compt lift l ↔ WeighedFreedomStrict C compt lift l' := by
  simp only [WeighedFreedomStrict, hfree, hfeas, hv, hj]

theorem freedomTest_congr {compt : C.State → W.Being → Prop} {l l' : C.Law}
    (hfree : ∀ b x, C.free l b x ↔ C.free l' b x)
    (hex : ∀ b x, ¬ C.free l b x →
      ((∃ k ∈ C.feasible, ExactLift C l b x k) ↔ (∃ k ∈ C.feasible, ExactLift C l' b x k)))
    (hv : ∀ T, C.value T id l = C.value T id l')
    (hj : ∀ b x, ¬ C.free l b x → ∀ k ∈ C.feasible, ExactLift C l b x k → ∀ k' ∈ C.feasible,
      ExactLift C l' b x k' → ∀ T, valueP C T id (judged C compt l k b) = valueP C T id (judged C compt l' k' b)) :
    FreedomTest C compt l ↔ FreedomTest C compt l' := by
  constructor
  · intro h b x hx k' hk' he'
    have hx0 : ¬ C.free l b x := fun h0 => hx ((hfree b x).1 h0)
    obtain ⟨k, hk, he⟩ := (hex b x hx0).2 ⟨k', hk', he'⟩
    refine (h b x hx0 k hk he).mono fun T hT => ?_
    rw [← hj b x hx0 k hk he k' hk' he' T, ← hv T]; exact hT
  · intro h b x hx k hk he
    have hx1 : ¬ C.free l' b x := fun h0 => hx ((hfree b x).2 h0)
    obtain ⟨k', hk', he'⟩ := (hex b x hx).1 ⟨k, hk, he⟩
    refine (h b x hx1 k' hk' he').mono fun T hT => ?_
    rw [hj b x hx k hk he k' hk' he' T, hv T]; exact hT

theorem judged_holder_lot {b : W.Being} {β : C.State → S0} {t : ℝ} {σ : C.State → Bool} (hσ : CaseLot.FairLot C β t σ)
    {compt : C.State → W.Being → Prop} {cb : S0 → Prop} (hc : ∀ s, compt s b ↔ cb (β s))
    {X Y X2 Y2 : S0 → ℝ} {l l2 : C.Law}
    (hl : ∀ s, C.welfare l s b = if σ s then X (β s) else Y (β s))
    (hl2 : ∀ s, C.welfare l2 s b = if σ s then X2 (β s) else Y2 (β s)) :
    ∑ s ∈ C.states, C.prob s * judged C compt l l2 b s b =
      ∑ s ∈ C.states, C.prob s * (t * (if cb (β s) then max (X2 (β s)) (X (β s)) else X2 (β s)) +
        (1 - t) * (if cb (β s) then max (Y2 (β s)) (Y (β s)) else Y2 (β s))) := by
  have key := hσ (fun z v => if cb z then max (if v then X2 z else Y2 z) (if v then X z else Y z)
    else (if v then X2 z else Y2 z))
  refine Eq.trans ?_ (Eq.trans key ?_)
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [judged, true_and, hc, hl, hl2, and_true]
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp

theorem freedom_differs :
    let g : Bool × Bool → ℝ := fun c => max ((if c.1 then 1 else 0) - (if c.2 then 1 else 0)) 0
    (∑ c : Bool × Bool, CaseLot.common (1/2) c * g c = 0) ∧
      (∑ c : Bool × Bool, CaseLot.indep (1/2) c * g c = 1/4) ∧ (0 : ℝ) < 1/8 ∧ (1/8 : ℝ) < 1/4 := by
  intro g
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;>
    simp [g, CaseLot.common, CaseLot.indep, Fintype.sum_prod_type, Fintype.sum_bool] <;> norm_num

end Freedom

section Rights

variable {W : World} {C : Contract W}

theorem rightsTest_congr {l l' : C.Law} (hh : ∀ b r, C.holds l b r ↔ C.holds l' b r)
    (hT : AlikeReading.TiedAlike C id l l') : RightsTest C l ↔ RightsTest C l' :=
  AlikeReading.rightsTestR_congr hh hT

end Rights

section Dom

variable {α : Type*}

theorem dom_congr_left {Ps : List (α → Prop)} {a a' : α} (h : ∀ P ∈ Ps, (P a ↔ P a')) (b : α) :
    MinCascade.Dom Ps b a ↔ MinCascade.Dom Ps b a' := by
  unfold MinCascade.Dom
  constructor
  · rintro ⟨h1, P, hP, h2, h3⟩
    exact ⟨fun Q hQ hb => (h Q hQ).1 (h1 Q hQ hb), P, hP, (h P hP).1 h2, h3⟩
  · rintro ⟨h1, P, hP, h2, h3⟩
    exact ⟨fun Q hQ hb => (h Q hQ).2 (h1 Q hQ hb), P, hP, (h P hP).2 h2, h3⟩

theorem dom_congr_right {Ps : List (α → Prop)} {a a' : α} (h : ∀ P ∈ Ps, (P a ↔ P a')) (b : α) :
    MinCascade.Dom Ps a b ↔ MinCascade.Dom Ps a' b := by
  unfold MinCascade.Dom
  constructor
  · rintro ⟨h1, P, hP, h2, h3⟩
    exact ⟨fun Q hQ ha => h1 Q hQ ((h Q hQ).2 ha), P, hP, h2, fun ha => h3 ((h P hP).2 ha)⟩
  · rintro ⟨h1, P, hP, h2, h3⟩
    exact ⟨fun Q hQ ha => h1 Q hQ ((h Q hQ).1 ha), P, hP, h2, fun ha => h3 ((h P hP).1 ha)⟩

end Dom

theorem coin_selects_worst (t : ℝ) :
    let a : Bool → ℝ := fun z => 2 * (if z then 1 else 0)
    let b : Bool → ℝ := fun z => 2 * (1 - (if z then 1 else 0))
    let first : Bool → Bool := fun z => !z
    ((1/2 : ℝ) * a true + 1/2 * a false = 1) ∧ ((1/2 : ℝ) * b true + 1/2 * b false = 1) ∧
      (t * 1 + (1 - t) * 1 = (1 : ℝ)) ∧
      ((1/2 : ℝ) * (if first true then a true else b true) + 1/2 * (if first false then a false else b false) = 0) ∧
      ((1/2 : ℝ) * (if first true ∧ true = false then 1 else 0) +
          1/2 * (if first false ∧ false = false then 1 else 0) = 1/2) ∧
      ((1/2 : ℝ) ≠ 1/2 * (1/2)) := by
  intro a b first
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [a, b, first] <;> norm_num

theorem rule2_scale_one_coordinate (p : ℝ) :
    (0 ≤ p * 3 + (1 - p) * (-2) ↔ 2/5 ≤ p) ∧ (0 ≤ p * (3/4) + (1 - p) * (-2) ↔ 8/11 ≤ p) ∧
      (0 ≤ p * (-2) + (1 - p) * 3 ↔ p ≤ 3/5) ∧
      ((0 : ℝ) < 2/3 * 1 + (1 - 2/3) * 0 ∧ (0 : ℝ) < 2/3 * 3 + (1 - 2/3) * (-2)) ∧
      ((2/3 : ℝ) * (3/4) + (1 - 2/3) * (-2) < 0 ∧ (2/3 : ℝ) * (-2) + (1 - 2/3) * 3 < 0) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

theorem rule2_scale_common {lam p gA gB : ℝ} (hl : 0 < lam) :
    (0 ≤ p * (lam * gA) + (1 - p) * (lam * gB) ↔ 0 ≤ p * gA + (1 - p) * gB) ∧
      (0 < p * (lam * gA) + (1 - p) * (lam * gB) ↔ 0 < p * gA + (1 - p) * gB) := by
  have e : p * (lam * gA) + (1 - p) * (lam * gB) = lam * (p * gA + (1 - p) * gB) := by ring
  rw [e]
  exact ⟨⟨fun h => by nlinarith, fun h => mul_nonneg hl.le h⟩, ⟨fun h => by nlinarith, fun h => mul_pos hl h⟩⟩

end Lex.CaseLotTests
