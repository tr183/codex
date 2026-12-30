import Lex.PairByFreedom
import Lex.AttainedFloor
import Lex.ReadingsDerived
import Lex.SmallTable

namespace Lex.GoodsAgainstSuffering

open Finset Contract

variable {W : World} {C : Contract W} {S : Set C.Law} {p m : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem not_preferred {u v : C.State → W.Being → ℝ} {k : ℝ} {s₀ : C.State} {b₀ : W.Being} (h0 : u s₀ b₀ < k)
    (hup : u s₀ b₀ < v s₀ b₀) (hk : ∀ s b, v s b < u s b → k ≤ v s b) : ¬ PrefersP C u v := by
  refine PairByFreedom.not_prefersP_of_cap k (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · rcases lt_or_ge (v s b) (u s b) with h | h
    · rw [min_eq_right (hk s b h), min_eq_right ((hk s b h).trans h.le)]
    · exact min_le_min_right k h
  · rw [min_eq_left h0.le]; exact lt_min hup h0

theorem level_of_finite [Finite W.Being] {u v : C.State → W.Being → ℝ} {x : ℝ} (h : ∀ s b, v s b < u s b → x < v s b) :
    ∃ k, x < k ∧ ∀ s b, v s b < u s b → k ≤ v s b := by
  have : Finite C.State := Set.finite_univ_iff.1 ((C.states.finite_toSet).subset fun s _ => C.mem_states s)
  rcases Set.eq_empty_or_nonempty {q : C.State × W.Being | v q.1 q.2 < u q.1 q.2} with he | hne
  · exact ⟨x + 1, by linarith, fun s b hb => absurd (show (s, b) ∈ {q : C.State × W.Being | v q.1 q.2 < u q.1 q.2} from hb)
      (he ▸ Set.notMem_empty _)⟩
  · obtain ⟨q, hq, hm⟩ := (Set.toFinite {q : C.State × W.Being | v q.1 q.2 < u q.1 q.2}).exists_minimalFor
      (fun q => v q.1 q.2) _ hne
    refine ⟨v q.1 q.2, h _ _ hq, fun s b hb => ?_⟩
    rcases le_total (v q.1 q.2) (v s b) with h' | h'
    · exact h'
    · exact hm (j := (s, b)) hb h'

def Respects (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : Prop :=
  ∀ u v : C.State → W.Being → ℝ, (∀ s b, u s b ≤ v s b) → (∃ s b, u s b < v s b) →
    (∀ s b, A u s b ≤ A v s b) ∧ ∃ s b, A u s b < A v s b

theorem respects_id : Respects C id := fun _ _ h h' => ⟨h, h'⟩

theorem respects_apg (cap : W.Being → Prop) : Respects C (C.apgProfile cap) := by
  have mono : ∀ u v : C.State → W.Being → ℝ, (∀ s b, u s b ≤ v s b) → ∀ s b, C.conductPart u s b ≤ C.conductPart v s b :=
    fun u v h s b => RegCivil.conductPart_le_of_classSum_diff (by
      unfold classSum
      exact Finset.sum_nonneg fun x _ => mul_nonneg (C.prob_pos x).le (sub_nonneg.2 (h x b)))
  refine fun u v h h' => ⟨fun s b => ?_, ?_⟩
  · unfold apgProfile
    split_ifs
    · exact mono u v h s b
    · exact h s b
  · obtain ⟨s, b, hlt⟩ := h'
    refine ⟨s, b, ?_⟩
    unfold apgProfile
    split_ifs
    · rw [conductPart_eq, conductPart_eq]
      apply div_lt_div_of_pos_right _ (C.classWeight_pos s)
      unfold classSum
      exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (h x b) (C.prob_pos x).le)
        ⟨s, C.mem_conductClass_self s, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩
    · exact hlt

theorem apg_lt {cap : W.Being → Prop} {w : C.State → W.Being → ℝ} {k : ℝ} {s : C.State} {b : W.Being}
    (h : ∀ s', w s' b ≤ k) (hs : w s b < k) : C.apgProfile cap w s b < k := by
  unfold apgProfile
  split_ifs
  · rw [conductPart_eq, div_lt_iff₀ (C.classWeight_pos s)]
    unfold classSum classWeight
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum (fun x _ => by rw [mul_comm k]; exact mul_le_mul_of_nonneg_left (h x) (C.prob_pos x).le)
      ⟨s, C.mem_conductClass_self s, by rw [mul_comm k]; exact mul_lt_mul_of_pos_left hs (C.prob_pos s)⟩
  · exact hs

theorem suffering_superior (hA : Respects C A) (hle : ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∃ s b, C.suffering p s b < C.suffering m s b) : SuperiorP C (A (negS C p)) (A (negS C m)) :=
  let h := hA (negS C m) (negS C p) (fun s b => neg_le_neg (hle s b)) (let ⟨s, b, h⟩ := hlt; ⟨s, b, neg_lt_neg h⟩)
  superiorP_of_le h.1 h.2

theorem kept (hA : Respects C A) (hp : p ∈ S) (hle : ∀ m ∈ S, ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∀ m ∈ S, m ≠ p → ∃ s b, C.suffering p s b < C.suffering m s b)
    (hx : ∀ m ∈ S, m ≠ p → ¬ PrefersP C (A (C.welfare m)) (A (C.welfare p))) :
    p ∈ OrderOfDecision C A S compt t := by
  refine ⟨hp, fun m hm hd => ?_⟩
  by_cases e : m = p
  · obtain ⟨-, P, -, h1, h2⟩ := hd; rw [e] at h1; exact h2 h1
  · refine hx m hm e (hd.1 _ ((PairModels.mem_odTests C).2 (Or.inl rfl)) (fun n hn hsup => ?_) p hp
      (suffering_superior hA (hle m hm) (hlt m hm e)))
    by_cases e' : n = p
    · rw [e'] at hsup; exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · exact absurd hsup (CrossingLottery.superiorP_asymm (suffering_superior hA (hle n hn) (hlt n hn e')))

theorem alone (hp : p ∈ S) (hle : ∀ m ∈ S, ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∀ m ∈ S, m ≠ p → ∃ s b, C.suffering p s b < C.suffering m s b)
    (habove : ∀ m ∈ S, m ≠ p → ∃ k s₀ b₀, C.welfare m s₀ b₀ < k ∧ C.welfare m s₀ b₀ < C.welfare p s₀ b₀ ∧
      ∀ s b, C.welfare p s b < C.welfare m s b → k ≤ C.welfare p s b)
    (fp : FreedomTest C compt p) (hR : ∀ m ∈ S, RightsTest C m → RightsTest C p) :
    OrderOfDecision C id S compt t = {p} := by
  refine PairByFreedom.rung_alone hp (fun m hm e => ⟨suffering_superior respects_id (hle m hm) (hlt m hm e), ?_⟩) fp hR
    fun m hm hf s b => ?_
  · obtain ⟨k, s₀, b₀, h0, hup, hk⟩ := habove m hm e
    exact not_preferred h0 hup hk
  · by_cases e : m = p
    · rw [← e]; exact hf s b
    · obtain ⟨k, s₀, b₀, h0, hup, hk⟩ := habove m hm e
      rcases lt_or_ge (C.welfare p s b) (C.welfare m s b) with h | h
      · exact (hf s₀ b₀).trans (h0.le.trans (hk s b h))
      · exact (hf s b).trans h

theorem alone_averaged (cap : W.Being → Prop) (hp : p ∈ S)
    (hle : ∀ m ∈ S, ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∀ m ∈ S, m ≠ p → ∃ s b, C.suffering p s b < C.suffering m s b)
    (habove : ∀ m ∈ S, m ≠ p → ∃ k s₀ b₀, C.apgProfile cap (C.welfare m) s₀ b₀ < k ∧
      C.apgProfile cap (C.welfare m) s₀ b₀ < C.apgProfile cap (C.welfare p) s₀ b₀ ∧
      ∀ s b, C.apgProfile cap (C.welfare p) s b < C.apgProfile cap (C.welfare m) s b → k ≤ C.apgProfile cap (C.welfare p) s b)
    (hlow : ∀ m ∈ S, ∀ s b, C.welfare p s b < C.welfare m s b → ∃ s' b', C.welfare m s' b' ≤ C.welfare p s b)
    (fp : FreedomTest C compt p)
    (hR : ∀ m ∈ S, AlikeReading.RightsTestR C (C.apgProfile cap) m → AlikeReading.RightsTestR C (C.apgProfile cap) p) :
    OrderOfDecision C (C.apgProfile cap) S compt t = {p} := by
  refine PairByFreedom.rung_alone hp
    (fun m hm e => ⟨suffering_superior (respects_apg cap) (hle m hm) (hlt m hm e), ?_⟩) fp hR fun m hm hf s b => ?_
  · obtain ⟨k, s₀, b₀, h0, hup, hk⟩ := habove m hm e
    exact not_preferred h0 hup hk
  · rcases lt_or_ge (C.welfare p s b) (C.welfare m s b) with h | h
    · obtain ⟨s', b', h'⟩ := hlow m hm s b h
      exact (hf s' b').trans h'
    · exact (hf s b).trans h

theorem goods_alone [Finite W.Being] {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ}
    (hD : Step1Goods.Deprivation C g d σ θ) (hd : ∀ s b, d p s b ≤ d m s b) {s₀ : C.State} {b₀ : W.Being}
    (h0 : d p s₀ b₀ < d m s₀ b₀) (hup : C.welfare m s₀ b₀ < C.welfare p s₀ b₀)
    (hline : ∀ s b, g p s b < g m s b → θ ≤ g p s b)
    (hpay : ∀ s b, C.welfare p s b < C.welfare m s b → C.welfare m s₀ b₀ < C.welfare p s b)
    (fp : FreedomTest C compt p) (hR : RightsTest C m → RightsTest C p) :
    OrderOfDecision C id {p, m} compt t = {p} := by
  have hσ : ∀ s b, σ (g p s b) ≤ σ (g m s b) := fun s b => by
    rcases lt_or_ge (g p s b) (g m s b) with h | h
    · rw [hD.zero _ (hline s b h)]; exact hD.nonneg _
    · exact hD.anti h
  have hs : ∀ s b, C.suffering p s b ≤ C.suffering m s b := fun s b => by
    rw [hD.split, hD.split]; exact add_le_add (hd s b) (hσ s b)
  have hs0 : C.suffering p s₀ b₀ < C.suffering m s₀ b₀ := by
    rw [hD.split, hD.split]; exact add_lt_add_of_lt_of_le h0 (hσ s₀ b₀)
  refine alone (Or.inl rfl) (fun n hn s b => ?_) (fun n hn e => ?_) (fun n hn e => ?_) fp fun n hn h => ?_
  · rcases hn with rfl | hn
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hn]; exact hs s b
  · rcases hn with rfl | hn
    · exact absurd rfl e
    · rw [Set.mem_singleton_iff.1 hn]; exact ⟨s₀, b₀, hs0⟩
  · rcases hn with rfl | hn
    · exact absurd rfl e
    · rw [Set.mem_singleton_iff.1 hn]
      obtain ⟨k, hk, hk'⟩ := level_of_finite hpay
      exact ⟨k, s₀, b₀, hk, hup, hk'⟩
  · rcases hn with rfl | hn
    · exact h
    · rw [Set.mem_singleton_iff.1 hn] at h; exact hR h

theorem never_rejected_for {k : ℝ} {s₀ : C.State} {b₀ : W.Being} (h0 : C.welfare m s₀ b₀ < k)
    (hup : C.welfare m s₀ b₀ < C.welfare p s₀ b₀) (hk : ∀ s b, C.welfare p s b < C.welfare m s b → k ≤ C.welfare p s b) :
    ¬ PrefersP C (C.welfare m) (C.welfare p) := not_preferred h0 hup hk

theorem alone_iff (hA : Respects C A) (hle : ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∃ s b, C.suffering p s b < C.suffering m s b) (fp : FreedomTest C compt p) (fm : FreedomTest C compt m)
    (rp : AlikeReading.RightsTestR C A p) (rm : AlikeReading.RightsTestR C A m) (tp : Floor C t p) (tm : Floor C t m) :
    OrderOfDecision C A {p, m} compt t = {p} ↔ ¬ PrefersP C (A (C.welfare m)) (A (C.welfare p)) := by
  have hne : m ≠ p := by rintro rfl; obtain ⟨s, b, h⟩ := hlt; exact lt_irrefl _ h
  constructor
  · intro h hx
    have hm : m ∈ OrderOfDecision C A {p, m} compt t := by
      refine ⟨Or.inr rfl, fun n _ hd => ?_⟩
      obtain ⟨-, P, hP, -, h2⟩ := hd
      refine h2 ?_
      rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
      · rintro l (rfl | hl) hsup
        · exact hx
        · rw [Set.mem_singleton_iff.1 hl] at hsup
          exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
      · exact fm
      · exact rm
      · exact tm
    rw [h] at hm
    exact hne hm
  · intro hx
    refine PairByFreedom.rung_alone (Or.inl rfl) (fun n hn e => ?_) fp (fun _ _ _ => rp) fun _ _ _ => tp
    rcases hn with rfl | hn
    · exact absurd rfl e
    · rw [Set.mem_singleton_iff.1 hn]; exact ⟨suffering_superior hA hle hlt, hx⟩

theorem both_if_it_curtails (hA : Respects C A) (hle : ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∃ s b, C.suffering p s b < C.suffering m s b) (hx : ¬ PrefersP C (A (C.welfare m)) (A (C.welfare p)))
    (fp : ¬ FreedomTest C compt p) (fm : FreedomTest C compt m) :
    OrderOfDecision C A {p, m} compt t = {p, m} := by
  have hsup := suffering_superior hA hle hlt
  refine PairModels.od_conflict ((PairModels.mem_odTests C).2 (Or.inl rfl)) ((PairModels.mem_odTests C).2 (Or.inr (Or.inl rfl)))
    (fun n hn h => ?_) (fun h => hx (h p (Or.inl rfl) hsup)) fm fp
  rcases hn with rfl | hn
  · exact absurd h (OrdinalSuffering.not_superiorP_self _)
  · rw [Set.mem_singleton_iff.1 hn] at h; exact absurd h (CrossingLottery.superiorP_asymm hsup)

theorem other_out (hA : Respects C A) (hp : p ∈ S) (hle : ∀ s b, C.suffering p s b ≤ C.suffering m s b)
    (hlt : ∃ s b, C.suffering p s b < C.suffering m s b) (hx : ¬ PrefersP C (A (C.welfare m)) (A (C.welfare p)))
    (sp : SufferingTest C A S p) (fp : FreedomTest C compt p)
    (hR : AlikeReading.RightsTestR C A m → AlikeReading.RightsTestR C A p) (hF : Floor C t m → Floor C t p) :
    m ∉ OrderOfDecision C A S compt t := by
  intro hm
  refine hm.2 p hp ⟨fun P hP h => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), sp,
    fun h => hx (h p hp (suffering_superior hA hle hlt))⟩
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact sp
  · exact fp
  · exact hR h
  · exact hF h

namespace Model

open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

variable {Law : Type}

noncomputable abbrev mk (g d : Law → Fin 3 → Fin 5 → ℝ) (hg : ∀ l s b, 0 ≤ g l s b) (hd : ∀ l s b, 0 ≤ d l s b) :
    Contract world :=
  Assemble.assemble Law Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => g l s b - d l s b
      suffering := d
      share := g
      good := fun _ x _ => x
      env := fun l s _ _ => ∑ c : Fin 5, g l s c
      use := fun l s _ _ => ∑ c : Fin 5, g l s c
      regen := fun _ x => 2 * x
      suffering_nonneg := hd
      suffering_sentient := fun _ _ _ h => absurd trivial h
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      good_mono_env := fun _ _ _ _ _ => le_rfl
      use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _
      env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := hg
      budget := fun _ _ _ _ s _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => hg _ _ _ }

variable {g d : Law → Fin 3 → Fin 5 → ℝ} {hg : ∀ l s b, 0 ≤ g l s b} {hd : ∀ l s b, 0 ≤ d l s b}

theorem rights (A : (Fin 3 → Fin 5 → ℝ) → Fin 3 → Fin 5 → ℝ) (l : Law) : AlikeReading.RightsTestR (mk g d hg hd) A l :=
  (rightsTest_of_same_holds (C := mk g d hg hd) fun _ _ _ _ _ => Iff.rfl).toR

theorem free (compt : Fin 3 → Fin 5 → Prop) (l : Law) : FreedomTest (mk g d hg hd) compt l :=
  freedomTest_of_free _ fun _ _ => trivial

theorem valueP_eq (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) :
    valueP (mk g d hg hd) T φ v = ∑ s : Fin 3, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

noncomputable def gT (c : Fin 5 → ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 10 else if l = true then 20 - c b else 20

noncomputable def dT (h : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∧ s = 0 ∧ l = false then h else 0

theorem gT_nonneg {c : Fin 5 → ℝ} (hc : ∀ b, c b ≤ 20) (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ gT c l s b := by
  unfold gT; split_ifs <;> linarith [hc b]

theorem dT_nonneg {h : ℝ} (hh : 0 < h) (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ dT h l s b := by
  unfold dT; split_ifs <;> linarith

theorem dT_true (h : ℝ) (s : Fin 3) (b : Fin 5) : dT h true s b = 0 := by simp [dT]

theorem dT_le {h : ℝ} (hh : 0 < h) (m : Bool) (s : Fin 3) (b : Fin 5) : dT h true s b ≤ dT h m s b := by
  rw [dT_true]; exact dT_nonneg hh m s b

theorem dT_lt {h : ℝ} (hh : 0 < h) {m : Bool} (e : m ≠ true) : ∃ (s : Fin 3) (b : Fin 5), dT h true s b < dT h m s b :=
  ⟨0, 0, by simp [dT, Bool.eq_false_of_not_eq_true e, hh]⟩

noncomputable abbrev cH {h : ℝ} (hh : 0 < h) {c : Fin 5 → ℝ} (hc : ∀ b, c b ≤ 20) : Contract world :=
  mk (gT c) (dT h) (gT_nonneg hc) (dT_nonneg hh)

theorem w_false {h : ℝ} (hh : 0 < h) {c : Fin 5 → ℝ} (hc : ∀ b, c b ≤ 20) : (cH hh hc).welfare false (0 : Fin 3) (0 : Fin 5) = 10 - h := by
  show gT c false 0 0 - dT h false 0 0 = _
  simp [gT, dT]

theorem alone_whatever {h : ℝ} (hh : 0 < h) {c : Fin 5 → ℝ} (hc : ∀ b, c b ≤ 20) (hc' : ∀ b, c b ≤ 10) (t : ℝ)
    (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (cH hh hc) id ({true, false} : Set Bool) compt t = {true} ∧
      ∀ cap : Fin 5 → Prop,
        OrderOfDecision (cH hh hc) ((cH hh hc).apgProfile cap) ({true, false} : Set Bool) compt t = {true} := by
  have w1 : Floor (cH hh hc) 10 true := fun s b => by
    show (10 : ℝ) ≤ gT c true s b - dT h true s b
    rw [dT_true]
    unfold gT; simp only [ite_true]; split_ifs <;> linarith [hc' b]
  have w0 := w_false hh hc
  constructor
  · refine alone (C := cH hh hc) (p := true) (Or.inl rfl) (fun m _ => dT_le hh m) (fun m _ => dT_lt hh) (fun m _ e => ?_)
      (free compt true) fun _ _ _ => rights id true
    rw [Bool.eq_false_of_not_eq_true e]
    exact ⟨10, (0 : Fin 3), (0 : Fin 5), by rw [w0]; linarith, by rw [w0]; linarith [w1 (0 : Fin 3) (0 : Fin 5)], fun s b _ => w1 s b⟩
  · intro cap
    have a1 : ∀ (s : Fin 3) (b : Fin 5), 10 ≤ (cH hh hc).apgProfile cap ((cH hh hc).welfare true) s b :=
      fun s b => AttainedFloor.apgProfile_ge w1 s b
    have a0 : (cH hh hc).apgProfile cap ((cH hh hc).welfare false) (0 : Fin 3) (0 : Fin 5) < 10 := by
      refine apg_lt (C := cH hh hc) (fun s' => ?_) (by rw [w0]; linarith)
      show gT c false s' 0 - dT h false s' 0 ≤ 10
      have := dT_nonneg hh false s' 0
      simp only [gT, ite_true]; linarith
    refine alone_averaged (C := cH hh hc) cap (p := true) (Or.inl rfl) (fun m _ => dT_le hh m) (fun m _ => dT_lt hh)
      (fun m _ e => ?_) (fun m _ s b _ => ?_) (free compt true) fun _ _ _ => rights _ true
    · rw [Bool.eq_false_of_not_eq_true e]
      exact ⟨10, (0 : Fin 3), (0 : Fin 5), a0, a0.trans_le (a1 0 0), fun s b _ => a1 s b⟩
    · cases m
      · exact ⟨(0 : Fin 3), (0 : Fin 5), by rw [w0]; linarith [w1 s b]⟩
      · exact ⟨s, b, le_rfl⟩

example (t : ℝ) : OrderOfDecision (cH (h := 5) (by norm_num) (c := fun _ => 10) fun _ => by norm_num) id ({true, false} : Set Bool)
    (fun _ _ => False) t = {true} := by
  have : Finite world.Being := inferInstanceAs (Finite (Fin 5))
  refine goods_alone (C := cH (h := 5) (by norm_num) (c := fun _ => 10) fun _ => by norm_num) (g := gT fun _ => 10) (d := dT 5)
    (σ := fun x => max (-x) 0) (θ := 0) (s₀ := (0 : Fin 3)) (b₀ := (0 : Fin 5)) ⟨fun l s b => ?_, fun x y h => ?_, fun x h => ?_⟩
    (dT_le (by norm_num) false) ?_ ?_ (fun s b _ => gT_nonneg (fun _ => by norm_num) true s b) (fun s b _ => ?_) (free _ true)
    fun _ => rights id true
  · show dT 5 l s b = dT 5 l s b + max (-(gT (fun _ => 10) l s b)) 0
    rw [max_eq_right (by linarith [gT_nonneg (c := fun _ => 10) (fun _ => by norm_num) l s b]), add_zero]
  · exact max_le_max_right 0 (by linarith)
  · exact max_eq_right (by linarith)
  · simp [dT]
  · show gT _ false 0 0 - dT 5 false 0 0 < gT _ true 0 0 - dT 5 true 0 0
    simp [gT, dT]
  · show gT _ false 0 0 - dT 5 false 0 0 < gT _ true s b - dT 5 true s b
    rw [dT_true]
    simp only [gT, dT, ite_true, and_self, reduceCtorEq, ite_false]
    split_ifs <;> norm_num

theorem no_lower_fails {h : ℝ} (hh : 0 < h) (hh' : h ≤ 10) (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    ∃ hc : ∀ b : Fin 5, (if b = 1 then 10 + h else 0) ≤ (20 : ℝ),
      (cH hh hc).welfare true (0 : Fin 3) (1 : Fin 5) = (cH hh hc).welfare false (0 : Fin 3) (0 : Fin 5) ∧
      (cH hh hc).Superior false true ∧
      OrderOfDecision (cH hh hc) id ({true, false} : Set Bool) compt t = {true, false} := by
  have hc : ∀ b : Fin 5, (if b = 1 then 10 + h else 0) ≤ (20 : ℝ) := fun b => by split_ifs <;> linarith
  have v : ∀ (T : ℕ) (φ : ℝ → ℝ) (l : Bool), valueP (cH hh hc) T φ ((cH hh hc).welfare l) =
      ∑ s : Fin 3, ∑ b : Fin 5, φ (gT (fun b => if b = 1 then 10 + h else 0) l s b - dT h l s b) := fun T φ l => valueP_eq T φ _
  have pref : SuperiorP (cH hh hc) ((cH hh hc).welfare false) ((cH hh hc).welfare true) := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    · have e : (20 : ℝ) - (10 + h) = 10 - h := by ring
      have h1 : φ (10 - h) ≤ φ 20 := hφ.1 (by linarith)
      have h2 : φ 10 ≤ φ 20 := hφ.1 (by norm_num)
      rw [v, v]
      simp [Fin.sum_univ_five, Fin.sum_univ_three, gT, dT, e]
      linarith
    · rw [v, v]
      simp [Fin.sum_univ_five, gT, dT]
      linarith
  refine ⟨hc, ?_, pref, PairModels.od_tie fun P hP => ?_⟩
  · rw [w_false hh hc]
    show gT _ true 0 1 - dT h true 0 1 = _
    simp [gT, dT]; ring
  · rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
    · refine iff_of_true (fun n hn hs => ?_) fun n hn hs => ?_
      · rcases hn with rfl | hn
        · exact absurd hs (OrdinalSuffering.not_superiorP_self _)
        · rw [Set.mem_singleton_iff.1 hn] at hs
          exact absurd hs (CrossingLottery.superiorP_asymm
            (suffering_superior (C := cH hh hc) respects_id (dT_le hh false) (dT_lt hh (by simp))))
      · rcases hn with rfl | hn
        · exact pref.1
        · rw [Set.mem_singleton_iff.1 hn] at hs; exact absurd hs (OrdinalSuffering.not_superiorP_self _)
    · exact iff_of_true (free compt _) (free compt _)
    · exact iff_of_true (rights _ _) (rights _ _)
    · constructor
      · intro H s b
        have := H (0 : Fin 3) (1 : Fin 5)
        have e : (cH hh hc).welfare true (0 : Fin 3) (1 : Fin 5) = 10 - h := by
          show gT _ true 0 1 - dT h true 0 1 = _
          simp [gT, dT]; ring
        rw [e] at this
        refine this.trans ?_
        show 10 - h ≤ gT _ false s b - dT h false s b
        unfold gT dT; simp only [reduceCtorEq, ite_false, and_true]; split_ifs <;> linarith
      · intro H s b
        have := H (0 : Fin 3) (0 : Fin 5)
        rw [w_false hh hc] at this
        refine this.trans ?_
        show 10 - h ≤ gT _ true s b - dT h true s b
        rw [dT_true]
        unfold gT; simp only [ite_true]; split_ifs <;> linarith

inductive L3 | bare | spare | more
  deriving DecidableEq

open L3

noncomputable def gN : L3 → Fin 3 → Fin 5 → ℝ
  | bare, _, b => if b = 2 then 20 else 10
  | spare, _, _ => 10
  | more, _, b => if b = 2 then 3 else if b = 3 then 100 else 10

noncomputable def dN : L3 → Fin 3 → Fin 5 → ℝ
  | bare, _, b => if b = 0 ∨ b = 1 then 5 else 0
  | spare, _, b => if b = 1 then 5 else 0
  | more, _, _ => 0

theorem gN_nonneg (l : L3) (s : Fin 3) (b : Fin 5) : 0 ≤ gN l s b := by
  cases l <;> simp only [gN] <;> (try split_ifs) <;> norm_num
theorem dN_nonneg (l : L3) (s : Fin 3) (b : Fin 5) : 0 ≤ dN l s b := by
  cases l <;> simp only [dN] <;> (try split_ifs) <;> norm_num

noncomputable abbrev cN : Contract world := mk gN dN gN_nonneg dN_nonneg

theorem not_pref {u w : L3} (k : ℝ) (hlt : (∑ s : Fin 3, ∑ b : Fin 5, min (gN u s b - dN u s b) k) <
    ∑ s : Fin 3, ∑ b : Fin 5, min (gN w s b - dN w s b) k) : ¬ PrefersP cN (cN.welfare u) (cN.welfare w) := by
  have v : ∀ (T : ℕ) (φ : ℝ → ℝ) (l : L3), valueP cN T φ (cN.welfare l) =
      ∑ s : Fin 3, ∑ b : Fin 5, φ (gN l s b - dN l s b) := fun T φ l => valueP_eq T φ _
  intro hp
  obtain ⟨T, hT⟩ := hp.exists
  have := hT _ (chooser_min k)
  rw [v, v] at this
  exact absurd this (not_le.2 hlt)

theorem split {u w : L3} (h : u ≠ w) : ¬ PrefersP cN (cN.welfare u) (cN.welfare w) := by
  cases u <;> cases w <;> try exact absurd rfl h
  · exact not_pref 10 (by simp [Fin.sum_univ_five, gN, dN]; norm_num)
  · exact not_pref 100 (by simp [Fin.sum_univ_five, gN, dN]; norm_num)
  · exact not_pref 100 (by simp [Fin.sum_univ_five, gN, dN]; norm_num)
  · exact not_pref 100 (by simp [Fin.sum_univ_five, gN, dN]; norm_num)
  · exact not_pref 5 (by simp [Fin.sum_univ_five, gN, dN]; norm_num)
  · exact not_pref 5 (by simp [Fin.sum_univ_five, gN, dN]; norm_num)

theorem s10 : SuperiorP cN (negS cN spare) (negS cN bare) :=
  suffering_superior (C := cN) (A := id) (p := spare) (m := bare) respects_id
    (fun s b => by show dN spare s b ≤ dN bare s b; simp only [dN]; split_ifs <;> simp_all)
    ⟨(0 : Fin 3), (0 : Fin 5), by show dN spare 0 0 < dN bare 0 0; simp [dN]⟩

theorem s2 {l : L3} (hl : l ≠ more) : SuperiorP cN (negS cN more) (negS cN l) :=
  suffering_superior (C := cN) (A := id) (p := more) (m := l) respects_id
    (fun s b => dN_nonneg l s b)
    ⟨(0 : Fin 3), (1 : Fin 5), by show dN more 0 1 < dN l 0 1; cases l <;> simp [dN] at hl ⊢⟩

theorem f5 {l : L3} (hl : l ≠ more) : Floor cN 5 l := fun s b => by
  show (5 : ℝ) ≤ gN l s b - dN l s b
  cases l <;> simp only [gN, dN] <;> first | exact absurd rfl hl | (split_ifs <;> norm_num)

theorem f2 {t : ℝ} (H : Floor cN t more) : t ≤ 3 := by
  have h : t ≤ gN more 0 2 - dN more 0 2 := H (0 : Fin 3) (2 : Fin 5)
  simpa [gN, dN] using h

theorem p2 : SufferingTest cN id Set.univ more := fun n _ hs => by
  by_cases e : n = more
  · rw [e] at hs; exact absurd hs (OrdinalSuffering.not_superiorP_self _)
  · exact absurd hs (CrossingLottery.superiorP_asymm (s2 e))

theorem q2 {l : L3} (hl : l ≠ more) : ¬ SufferingTest cN id Set.univ l := fun H =>
  split hl (H more (Set.mem_univ _) (s2 hl))

theorem low5 {t : ℝ} {l : L3} (H : Floor cN t l) : t ≤ 5 := by
  have h : t ≤ gN l 0 1 - dN l 0 1 := H (0 : Fin 3) (1 : Fin 5)
  cases l
  · simp [gN, dN] at h; linarith
  · simp [gN, dN] at h; linarith
  · exact (f2 H).trans (by norm_num)

theorem other_stays (compt : Fin 3 → Fin 5 → Prop) :
    (∀ l, cN.Justified l) ∧ (∀ t, OrderOfDecision cN id {spare, bare} compt t = {spare}) ∧
      OrderOfDecision cN id Set.univ compt 5 = Set.univ ∧ ∀ (t : ℝ) (l : L3), Floor cN t l → t ≤ 5 := by
  refine ⟨fun l => ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, fun t => ?_, ?_, fun t l H => low5 H⟩
  · by_cases e : l' = l
    · rw [e] at hs; exact OrdinalSuffering.not_superiorP_self _ (Freedom.superior_iff.1 hs)
    · exact split e (Freedom.superior_iff.1 hs).1
  · refine PairByFreedom.rung_alone (C := cN) (l := spare) (Or.inl rfl) (fun n hn e => ?_) (free compt _)
      (fun _ _ _ => rights id _) fun n hn H => ?_
    · rcases hn with rfl | hn
      · exact absurd rfl e
      · rw [Set.mem_singleton_iff.1 hn]; exact ⟨s10, split (by decide)⟩
    · exact fun s b => (low5 H).trans (f5 (by decide) s b)
  · refine Set.Subset.antisymm (Set.subset_univ _) fun l _ => ⟨Set.mem_univ _, fun n _ hd => ?_⟩
    obtain ⟨h1, P, hP, h2, h3⟩ := hd
    by_cases hl : l = more
    · by_cases hn : n = more
      · rw [hn] at h2; rw [hl] at h3; exact h3 h2
      · rw [hl] at h1; exact q2 hn (h1 _ ((PairModels.mem_odTests _).2 (Or.inl rfl)) p2)
    · by_cases hn : n = more
      · have := h1 _ ((PairModels.mem_odTests _).2 (Or.inr (Or.inr (Or.inr rfl)))) (f5 hl)
        rw [hn] at this
        exact absurd (f2 this) (by norm_num)
      · rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
        · exact q2 hn h2
        · exact h3 (free compt l)
        · exact h3 (rights _ l)
        · exact h3 (f5 hl)

noncomputable def wB (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l.1 = true then (if b = 0 then 20 else if b = 1 then -1 else 0) else if b = 0 then 1 else 0

theorem ban_beside (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    OrderOfDecision (SmallTable.mk wB GroupLift.Example.freeE) id {(false, true), (true, true)} compt t =
      {(false, true), (true, true)} := by
  have hw : ∀ (l : Bool × Bool) (s : Fin 3) (b : Fin 5),
      (SmallTable.mk wB GroupLift.Example.freeE).suffering l s b = max (-(wB l s b)) 0 := fun _ _ _ => rfl
  refine both_if_it_curtails (C := SmallTable.mk wB GroupLift.Example.freeE) (p := (false, true)) (m := (true, true)) respects_id
    (fun s b => ?_) ⟨(0 : Fin 3), (1 : Fin 5), ?_⟩ ?_ ?_ (freedomTest_of_free _ SmallTable.free_all)
  · rw [hw, hw]; simp only [wB, ite_true, reduceCtorEq, ite_false]; split_ifs <;> norm_num
  · rw [hw, hw]; simp [wB]
  · refine not_preferred (C := SmallTable.mk wB GroupLift.Example.freeE) (k := 0) (s₀ := (0 : Fin 3)) (b₀ := (1 : Fin 5)) ?_ ?_ fun s b _ => ?_
    · show wB (true, true) 0 1 < 0
      simp [wB]
    · show wB (true, true) 0 1 < wB (false, true) 0 1
      simp [wB]
    · show 0 ≤ wB (false, true) s b
      simp only [wB, reduceCtorEq, ite_false]; split_ifs <;> norm_num
  · refine PairModels.freedom_fail (SmallTable.not_free_zero true) (SmallTable.lift_zero true) (Set.mem_univ _)
      (Filter.Eventually.of_forall fun T => ?_)
    rw [SmallTable.value_eq, SmallTable.value_eq]
    simp [Fin.sum_univ_five, wB]
    norm_num

end Model

end Lex.GoodsAgainstSuffering
