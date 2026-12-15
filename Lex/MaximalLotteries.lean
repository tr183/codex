import Mathlib.Topology.Sion

set_option linter.unusedSectionVars false

namespace Lex
namespace MaximalLotteries

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Skew (M : ι → ι → ℝ) : Prop := ∀ a b, M a b = - M b a

theorem Skew.diag {M : ι → ι → ℝ} (h : Skew M) (a : ι) : M a a = 0 := by
  have := h a a; linarith

def Lottery (A : Finset ι) (p : ι → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∀ a, a ∉ A → p a = 0) ∧ ∑ a, p a = 1

def adv (M : ι → ι → ℝ) (p : ι → ℝ) (b : ι) : ℝ := ∑ a, p a * M a b

def phi (M : ι → ι → ℝ) (p q : ι → ℝ) : ℝ := ∑ b, q b * adv M p b

def Maximal (M : ι → ι → ℝ) (A : Finset ι) (p : ι → ℝ) : Prop :=
  Lottery A p ∧ ∀ b ∈ A, 0 ≤ adv M p b

def delta (c : ι) : ι → ℝ := fun a => if a = c then 1 else 0

theorem adv_delta (M : ι → ι → ℝ) (c b : ι) : adv M (delta c) b = M c b := by
  simp [adv, delta, ite_mul]

theorem phi_delta (M : ι → ι → ℝ) (p : ι → ℝ) (b : ι) : phi M p (delta b) = adv M p b := by
  simp [phi, delta, ite_mul]

theorem lottery_delta {A : Finset ι} {c : ι} (hc : c ∈ A) : Lottery A (delta c) := by
  refine ⟨fun a => by unfold delta; split_ifs <;> norm_num, fun a ha => ?_, by simp [delta]⟩
  have hac : a ≠ c := fun h => ha (h ▸ hc)
  simp [delta, hac]

theorem Lottery.le_one {A : Finset ι} {p : ι → ℝ} (h : Lottery A p) (a : ι) : p a ≤ 1 := by
  rw [← h.2.2]
  exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ a)

theorem Lottery.mem_of_pos {A : Finset ι} {p : ι → ℝ} (h : Lottery A p) {a : ι} (ha : 0 < p a) : a ∈ A := by
  by_contra hn
  rw [h.2.1 a hn] at ha
  exact lt_irrefl _ ha

theorem phi_swap {M : ι → ι → ℝ} (hM : Skew M) (p q : ι → ℝ) : phi M p q = - phi M q p := by
  have h1 : phi M p q = ∑ a, ∑ b, p a * q b * M a b := by
    unfold phi adv
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : phi M q p = ∑ a, ∑ b, p a * q b * M b a := by
    unfold phi adv
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hM a b]
  ring

theorem phi_self {M : ι → ι → ℝ} (hM : Skew M) (p : ι → ℝ) : phi M p p = 0 := by
  have := phi_swap hM p p
  linarith

theorem phi_nonneg {M : ι → ι → ℝ} {A : Finset ι} {p q : ι → ℝ} (hp : Maximal M A p) (hq : Lottery A q) :
    0 ≤ phi M p q := by
  refine Finset.sum_nonneg fun b _ => ?_
  by_cases hb : b ∈ A
  · exact mul_nonneg (hq.1 b) (hp.2 b hb)
  · rw [hq.2.1 b hb, zero_mul]

theorem term_eq_zero {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} {p : ι → ℝ} (hp : Maximal M A p) (b : ι) :
    p b * adv M p b = 0 := by
  have hnn : ∀ c ∈ (Finset.univ : Finset ι), 0 ≤ p c * adv M p c := fun c _ => by
    by_cases hc : c ∈ A
    · exact mul_nonneg (hp.1.1 c) (hp.2 c hc)
    · rw [hp.1.2.1 c hc, zero_mul]
  have h0 : ∑ c, p c * adv M p c = 0 := phi_self hM p
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 b (Finset.mem_univ b)

theorem adv_eq_zero_of_pos {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} {p : ι → ℝ} (hp : Maximal M A p) {b : ι}
    (hb : 0 < p b) : adv M p b = 0 := by
  have := term_eq_zero hM hp b
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hb.ne'
  · exact h

def Lot (A : Finset ι) : Set (ι → ℝ) := {p | Lottery A p}

theorem convex_lot (A : Finset ι) : Convex ℝ (Lot A) := by
  intro x hx' y hy' a b ha hb hab
  have hx : Lottery A x := hx'
  have hy : Lottery A y := hy'
  show Lottery A (a • x + b • y)
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hx.2.1 i hi, hy.2.1 i hi]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2.2, hy.2.2]
    linarith

theorem isClosed_lot (A : Finset ι) : IsClosed (Lot A) := by
  have e : Lot A = (⋂ a, {p : ι → ℝ | 0 ≤ p a}) ∩ ((⋂ a, {p : ι → ℝ | a ∉ A → p a = 0}) ∩
      {p : ι → ℝ | ∑ a, p a = 1}) := by
    ext p
    simp [Lot, Lottery]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a))
    (IsClosed.inter (isClosed_iInter fun a => ?_) (isClosed_eq (by fun_prop) continuous_const))
  · by_cases ha : a ∈ A
    · have : {p : ι → ℝ | a ∉ A → p a = 0} = Set.univ := by
        ext p; simp [ha]
      rw [this]; exact isClosed_univ
    · have : {p : ι → ℝ | a ∉ A → p a = 0} = {p : ι → ℝ | p a = 0} := by
        ext p; simp [ha]
      rw [this]; exact isClosed_eq (continuous_apply a) continuous_const

theorem isCompact_lot (A : Finset ι) : IsCompact (Lot A) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) (isClosed_lot A) ?_
  intro p hp'
  have hp : Lottery A p := hp'
  exact Set.mem_Icc.2 ⟨fun a => hp.1 a, fun a => hp.le_one a⟩

theorem lin_convexOn {s : Set (ι → ℝ)} (hs : Convex ℝ s) (c : ι → ℝ) :
    ConvexOn ℝ s (fun x => ∑ i, x i * c i) := by
  refine ⟨hs, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem lin_concaveOn {s : Set (ι → ℝ)} (hs : Convex ℝ s) (c : ι → ℝ) :
    ConcaveOn ℝ s (fun x => ∑ i, x i * c i) := by
  refine ⟨hs, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem lin_continuous (c : ι → ℝ) : Continuous (fun x : ι → ℝ => ∑ i, x i * c i) := by
  fun_prop

theorem phi_left (M : ι → ι → ℝ) (x : ι → ℝ) :
    (fun y => phi M y x) = fun y => ∑ a, y a * ∑ j, M a j * x j := by
  funext y
  unfold phi adv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem phi_right (M : ι → ι → ℝ) (y : ι → ℝ) : (fun x => phi M y x) = fun x => ∑ j, x j * adv M y j := rfl

theorem exists_maximal {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} (hA : A.Nonempty) :
    ∃ p, Maximal M A p := by
  obtain ⟨c, hc⟩ := hA
  have ne : (Lot A).Nonempty := ⟨delta c, lottery_delta hc⟩
  obtain ⟨a, ha, b, hb, hs⟩ := Sion.exists_isSaddlePointOn (f := fun x y => phi M y x) (X := Lot A) (Y := Lot A)
    (ne_X := ne) (cX := convex_lot A) (kX := isCompact_lot A)
    (hfy := fun y _ => by
      show LowerSemicontinuousOn (fun x => ∑ j, x j * adv M y j) (Lot A)
      exact (lin_continuous _).lowerSemicontinuous.lowerSemicontinuousOn _)
    (hfy' := fun y _ => by
      show QuasiconvexOn ℝ (Lot A) (fun x => ∑ j, x j * adv M y j)
      exact (lin_convexOn (convex_lot A) _).quasiconvexOn)
    (cY := convex_lot A) (ne_Y := ne) (kY := isCompact_lot A)
    (hfx := fun x _ => by
      show UpperSemicontinuousOn (fun y => phi M y x) (Lot A)
      rw [phi_left M x]
      exact (lin_continuous _).upperSemicontinuous.upperSemicontinuousOn _)
    (hfx' := fun x _ => by
      show QuasiconcaveOn ℝ (Lot A) (fun y => phi M y x)
      rw [phi_left M x]
      exact (lin_concaveOn (convex_lot A) _).quasiconcaveOn)

  refine ⟨a, ha, fun d hd => ?_⟩
  have h1 : phi M (delta d) a ≤ phi M b b := hs b hb (delta d) (lottery_delta hd)
  rw [phi_self hM, phi_swap hM, phi_delta] at h1
  linarith

def CondorcetWinner (M : ι → ι → ℝ) (A : Finset ι) (c : ι) : Prop := c ∈ A ∧ ∀ b ∈ A, b ≠ c → 0 < M c b

def CondorcetLoser (M : ι → ι → ℝ) (A : Finset ι) (d : ι) : Prop := d ∈ A ∧ ∀ b ∈ A, b ≠ d → 0 < M b d

def Dominant (M : ι → ι → ℝ) (A S : Finset ι) : Prop :=
  S ⊆ A ∧ S.Nonempty ∧ ∀ s ∈ S, ∀ t ∈ A, t ∉ S → 0 < M s t

theorem zero_off_dominant {M : ι → ι → ℝ} (hM : Skew M) {A S : Finset ι} {p : ι → ℝ} (hp : Maximal M A p)
    (hS : Dominant M A S) : ∀ t, t ∉ S → p t = 0 := by
  classical
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨t0, ht0S, ht0⟩ := hne
  have ht0pos : 0 < p t0 := lt_of_le_of_ne (hp.1.1 t0) (Ne.symm ht0)
  have ht0A : t0 ∈ A := hp.1.mem_of_pos ht0pos

  set pS : ι → ℝ := fun a => if a ∈ S then p a else 0 with hpS
  set pT : ι → ℝ := fun a => if a ∈ S then 0 else p a with hpT
  have hadv : ∀ b, adv M p b = adv M pS b + adv M pT b := fun b => by
    unfold adv
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hpS, hpT]
    split_ifs <;> ring

  have hZ : ∑ t, pT t * adv M p t = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [hpT]
    split_ifs
    · ring
    · exact term_eq_zero hM hp t
  have hsplit : ∑ t, pT t * adv M p t = phi M pS pT + phi M pT pT := by
    unfold phi
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hadv t]; ring
  rw [hsplit, phi_self hM, add_zero] at hZ

  have hterm : ∀ t, ∀ s, 0 ≤ pT t * (pS s * M s t) := by
    intro t s
    simp only [hpS, hpT]
    by_cases hs : s ∈ S
    · by_cases ht : t ∈ S
      · simp [ht]
      · simp only [hs, ht, ↓reduceIte]
        by_cases hpt : p t = 0
        · simp [hpt]
        · have htA : t ∈ A := hp.1.mem_of_pos (lt_of_le_of_ne (hp.1.1 t) (Ne.symm hpt))
          exact mul_nonneg (hp.1.1 t) (mul_nonneg (hp.1.1 s) (hS.2.2 s hs t htA ht).le)
    · simp [hs]
  have hphi : phi M pS pT = ∑ t, ∑ s, pT t * (pS s * M s t) := by
    unfold phi adv
    simp only [Finset.mul_sum]
  rw [hphi] at hZ
  have hinner : ∀ t, ∑ s, pT t * (pS s * M s t) = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Finset.sum_nonneg fun s _ => hterm t s)).1 hZ
    exact fun t => this t (Finset.mem_univ t)

  have hSzero : ∀ s ∈ S, p s = 0 := by
    intro s hs
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hterm t0 s)).1 (hinner t0) s (Finset.mem_univ s)
    simp only [hpS, hpT, hs, ht0S, ↓reduceIte] at h1
    have hM' : 0 < M s t0 := hS.2.2 s hs t0 ht0A ht0S
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h ht0pos.ne'
    · rcases mul_eq_zero.1 h with h' | h'
      · exact h'
      · exact absurd h' hM'.ne'

  obtain ⟨s0, hs0⟩ := hS.2.1
  have hlt : adv M p s0 < 0 := by
    unfold adv
    refine Finset.sum_neg' (fun a _ => ?_) ⟨t0, Finset.mem_univ _, ?_⟩
    · by_cases ha : a ∈ S
      · rw [hSzero a ha, zero_mul]
      · by_cases hpa : p a = 0
        · rw [hpa, zero_mul]
        · have haA : a ∈ A := hp.1.mem_of_pos (lt_of_le_of_ne (hp.1.1 a) (Ne.symm hpa))
          have : M a s0 < 0 := by rw [hM a s0]; linarith [hS.2.2 s0 hs0 a haA ha]
          exact mul_nonpos_of_nonneg_of_nonpos (hp.1.1 a) this.le
    · have : M t0 s0 < 0 := by rw [hM t0 s0]; linarith [hS.2.2 s0 hs0 t0 ht0A ht0S]
      exact mul_neg_of_pos_of_neg ht0pos this
  exact absurd (hp.2 s0 (hS.1 hs0)) (not_le.2 hlt)

theorem maximal_iff_condorcet {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} {c : ι} (hc : CondorcetWinner M A c)
    (p : ι → ℝ) : Maximal M A p ↔ p = delta c := by
  constructor
  · intro hp
    have hdom : Dominant M A {c} :=
      ⟨Finset.singleton_subset_iff.2 hc.1, Finset.singleton_nonempty c, fun s hs t ht hts => by
        rw [Finset.mem_singleton] at hs hts
        subst hs
        exact hc.2 t ht hts⟩
    have hz := zero_off_dominant hM hp hdom
    have hpc : p c = 1 := by
      have hsum := hp.1.2.2
      rw [← Finset.sum_subset (Finset.subset_univ {c}) (fun t _ ht => hz t ht), Finset.sum_singleton] at hsum
      exact hsum
    funext a
    unfold delta
    split_ifs with h
    · rw [h, hpc]
    · exact hz a (by simpa using h)
  · rintro rfl
    refine ⟨lottery_delta hc.1, fun b hb => ?_⟩
    rw [adv_delta]
    by_cases hbc : b = c
    · rw [hbc, hM.diag]
    · exact (hc.2 b hb hbc).le

theorem zero_condorcet_loser {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} {d : ι} (hd : CondorcetLoser M A d)
    {e : ι} (he : e ∈ A) (hed : e ≠ d) {p : ι → ℝ} (hp : Maximal M A p) : p d = 0 := by
  refine zero_off_dominant hM hp ⟨Finset.erase_subset d A, ⟨e, Finset.mem_erase.2 ⟨hed, he⟩⟩, ?_⟩ d
    (Finset.notMem_erase d A)
  intro s hs t ht hts
  have htd : t = d := by
    by_contra h
    exact hts (Finset.mem_erase.2 ⟨h, ht⟩)
  subst htd
  exact hd.2 s (Finset.mem_of_mem_erase hs) (Finset.ne_of_mem_erase hs)

theorem zero_off_smith {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} {p : ι → ℝ} (hp : Maximal M A p) {t : ι}
    (ht : ∃ S, Dominant M A S ∧ t ∉ S) : p t = 0 := by
  obtain ⟨S, hS, htS⟩ := ht
  exact zero_off_dominant hM hp hS t htS

theorem maximal_pair_pos {M : ι → ι → ℝ} (hM : Skew M) {a b : ι} (hab : 0 < M a b) (p : ι → ℝ) :
    Maximal M {a, b} p ↔ p = delta a := by
  have hne : a ≠ b := fun h => by rw [h, hM.diag] at hab; exact lt_irrefl _ hab
  refine maximal_iff_condorcet hM ⟨Finset.mem_insert_self a {b}, fun x hx hxa => ?_⟩ p
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hxa
  · rw [Finset.mem_singleton.1 h]; exact hab

theorem maximal_pair_zero {M : ι → ι → ℝ} (hM : Skew M) {a b : ι} (hab : M a b = 0) {p : ι → ℝ}
    (hp : Lottery {a, b} p) : Maximal M {a, b} p := by
  refine ⟨hp, fun x hx => ?_⟩
  have hz : ∀ y, y ∉ ({a, b} : Finset ι) → p y = 0 := hp.2.1
  have hMx : ∀ y ∈ ({a, b} : Finset ι), M y x = 0 := by
    intro y hy
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hM.diag _
      · rw [Finset.mem_singleton.1 hy', hM]; linarith
    · rw [Finset.mem_singleton.1 hx']
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hab
      · rw [Finset.mem_singleton.1 hy', hM.diag]
  unfold adv
  refine Finset.sum_nonneg fun y _ => ?_
  by_cases hy : y ∈ ({a, b} : Finset ι)
  · rw [hMx y hy, mul_zero]
  · rw [hz y hy, zero_mul]

theorem maximal_restrict {M : ι → ι → ℝ} {A B : Finset ι} {p : ι → ℝ} (hp : Maximal M B p) (hAB : A ⊆ B)
    (hsupp : ∀ a, a ∉ A → p a = 0) : Maximal M A p :=
  ⟨⟨hp.1.1, hsupp, hp.1.2.2⟩, fun b hb => hp.2 b (hAB hb)⟩

theorem restrict_eq {M : ι → ι → ℝ} {A B : Finset ι} {p q : ι → ℝ} (hp : Maximal M B p) (hAB : A ⊆ B)
    (hsupp : ∀ a, a ∉ A → p a = 0) (huniq : ∀ r, Maximal M A r → r = q) : p = q :=
  huniq p (maximal_restrict hp hAB hsupp)

theorem maximal_add {M N : ι → ι → ℝ} {A : Finset ι} {p : ι → ℝ} (hM : Maximal M A p) (hN : Maximal N A p) :
    Maximal (fun a b => M a b + N a b) A p := by
  refine ⟨hM.1, fun b hb => ?_⟩
  have e : adv (fun a b => M a b + N a b) p b = adv M p b + adv N p b := by
    unfold adv; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  exact add_nonneg (hM.2 b hb) (hN.2 b hb)

theorem maximal_smul {M : ι → ι → ℝ} {A : Finset ι} {p : ι → ℝ} {k : ℝ} (hk : 0 ≤ k) (hM : Maximal M A p) :
    Maximal (fun a b => k * M a b) A p := by
  refine ⟨hM.1, fun b hb => ?_⟩
  have e : adv (fun a b => k * M a b) p b = k * adv M p b := by
    unfold adv; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  exact mul_nonneg hk (hM.2 b hb)

theorem maximal_convex (M : ι → ι → ℝ) (A : Finset ι) : Convex ℝ {p | Maximal M A p} := by
  intro x hx' y hy' a b ha hb hab
  have hx : Maximal M A x := hx'
  have hy : Maximal M A y := hy'
  show Maximal M A (a • x + b • y)
  refine ⟨convex_lot A hx.1 hy.1 ha hb hab, fun c hc => ?_⟩
  have e : adv M (a • x + b • y) c = a * adv M x c + b * adv M y c := by
    unfold adv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact add_nonneg (mul_nonneg ha (hx.2 c hc)) (mul_nonneg hb (hy.2 c hc))

theorem phi_eq_zero_of_maximal {M : ι → ι → ℝ} (hM : Skew M) {A : Finset ι} {p q : ι → ℝ} (hp : Maximal M A p)
    (hq : Maximal M A q) : phi M p q = 0 := by
  have h1 := phi_nonneg hp hq.1
  have h2 := phi_nonneg hq hp.1
  rw [phi_swap hM] at h2
  linarith

def Regular (f : Finset ι → ι → ℝ) : Prop := ∀ A B : Finset ι, A ⊆ B → ∀ a ∈ A, f B a ≤ f A a

theorem no_regular_condorcet (M : ι → ι → ℝ) (f : Finset ι → ι → ℝ)
    (hlot : ∀ A : Finset ι, A.Nonempty → Lottery A (f A))
    (hcw : ∀ A c, CondorcetWinner M A c → f A = delta c) {x y z : ι} (hxy : 0 < M x y) (hyz : 0 < M y z)
    (hzx : 0 < M z x) (hxy' : x ≠ y) (hyz' : y ≠ z) (hxz' : x ≠ z) : ¬ Regular f := by
  intro hreg
  have pair : ∀ u v : ι, u ≠ v → 0 < M u v → f {u, v} = delta u := fun u v huv h =>
    hcw {u, v} u ⟨Finset.mem_insert_self u {v}, fun b hb hbu => by
      rcases Finset.mem_insert.1 hb with h' | h'
      · exact absurd h' hbu
      · rw [Finset.mem_singleton.1 h']; exact h⟩
  have hy0 : f {x, y, z} y ≤ 0 := by
    have := hreg {x, y} {x, y, z} (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto) y
      (by simp)
    rw [pair x y hxy' hxy] at this
    simpa [delta, Ne.symm hxy'] using this
  have hz0 : f {x, y, z} z ≤ 0 := by
    have := hreg {y, z} {x, y, z} (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto) z
      (by simp)
    rw [pair y z hyz' hyz] at this
    simpa [delta, Ne.symm hyz'] using this
  have hx0 : f {x, y, z} x ≤ 0 := by
    have := hreg {z, x} {x, y, z} (by intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto) x
      (by simp)
    rw [pair z x (Ne.symm hxz') hzx] at this
    simpa [delta, hxz'] using this
  have hL := hlot {x, y, z} ⟨x, by simp⟩
  have hsum := hL.2.2
  rw [← Finset.sum_subset (Finset.subset_univ {x, y, z}) (fun t _ ht => hL.2.1 t ht)] at hsum
  rw [Finset.sum_insert (by simp [hxy', hxz']), Finset.sum_pair hyz'] at hsum
  linarith

theorem maximal_not_regular {M : ι → ι → ℝ} (hM : Skew M) (f : Finset ι → ι → ℝ)
    (hf : ∀ A : Finset ι, A.Nonempty → Maximal M A (f A)) {x y z : ι} (hxy : 0 < M x y) (hyz : 0 < M y z)
    (hzx : 0 < M z x) (hxy' : x ≠ y) (hyz' : y ≠ z) (hxz' : x ≠ z) : ¬ Regular f :=
  no_regular_condorcet M f (fun A hA => (hf A hA).1)
    (fun A c hc => (maximal_iff_condorcet hM hc (f A)).1 (hf A ⟨c, hc.1⟩)) hxy hyz hzx hxy' hyz' hxz'

end MaximalLotteries
end Lex
