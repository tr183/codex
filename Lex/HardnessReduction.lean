import Lex.Hardness

namespace Lex.HardnessReduction

open Lex.Hardness

structure NF (P : Type) (a d : ℕ) where
  num : P → ℕ
  num_inj : Function.Injective num
  num_lt : ∀ k, num k < d
  nxt : Equiv.Perm P
  occ : P × Bool → Option (Fin a)
  link : ∀ k, occ (k, true) = none ∨ occ (nxt k, false) = none
  pos : 0 < a

namespace NF

inductive Term (P : Type) (a : ℕ) where
  | orig : Fin a → Term P a
  | abs : P → Term P a
  | cyc : P → Term P a
  deriving DecidableEq, Fintype

variable {P : Type} {a d : ℕ} (F : NF P a d)

def m (_ : NF P a d) : ℕ := a + 2 * d
def M : ℤ := 4 * (F.m : ℤ) ^ 2 + 4
def N : ℤ := F.M * F.m + F.m
def K : ℤ := 4 * F.N ^ 2 + 5
def z (t : ℤ) : ℤ := 2 * (F.N ^ 2 + 1 - t ^ 2)
def A (i : ℤ) : ℤ := 2 * F.M * ((F.m : ℤ) ^ 2 + 1 - i ^ 2)

def idx : Term P a → ℤ
  | .orig i => i.val + 1
  | .abs k => a + F.num k + 1
  | .cyc k => a + d + F.num k + 1

def lk (k : P) : ℤ :=
  match F.occ (k, true), F.occ (F.nxt k, false) with
  | some i, _ => i.val + 1
  | none, some i => i.val + 1
  | none, none => 0

def t (k : P) : ℤ := F.M * F.lk k + (F.num k + 1)

def cy (b : P × Bool) : P := if b.2 then b.1 else F.nxt.symm b.1

def r (b : P × Bool) : ℤ := F.M * (a + F.num b.1 + 1) + (if b.2 then 0 else 1)

def bo (b : P × Bool) : ℤ :=
  match F.occ b with
  | some i => F.A (i.val + 1) + 1
  | none => 0

inductive Law (F : NF P a d) where
  | U : Term P a → Law F
  | B : P × Bool → Law F
  | X : P × Bool → Law F
  | G : {p : Term P a × Term P a // F.idx p.1 < F.idx p.2} → Law F

def u : Law F → ℤ × ℤ × ℤ
  | .U t => (1, 2 * F.M * F.idx t, F.z (F.M * F.idx t + 1))
  | .B b => (0, 2 * F.r b, F.z (F.r b))
  | .X b => (1, 2 * F.r b, F.z (F.r b))
  | .G p => (1, F.M * (F.idx p.1.1 + F.idx p.1.2),
      2 * (F.N ^ 2 + 1) - (F.M * F.idx p.1.1 + 1) ^ 2 - (F.M * F.idx p.1.2 + 1) ^ 2 + 1)

def v : Law F → ℤ × ℤ × ℤ
  | .U (.orig i) => (F.A (i.val + 1), 2 * F.M * (i.val + 1), 0)
  | .U (.abs k) => (F.A (a + F.num k + 1), 2 * F.M * (a + F.num k + 1), 0)
  | .U (.cyc k) => (0, 2 * F.t k, F.z (F.t k))
  | .B b => (F.bo b, 2 * F.t (F.cy b), F.z (F.t (F.cy b)) + 1)
  | .X _ => (0, 0, 0)
  | .G _ => (0, 0, 0)

def w (c : Law F) : Fin 3 → ℤ :=
  ![(F.u c).1, F.K + (F.u c).2.1 - (F.u c).1, 2 * F.K + (F.u c).2.2 - (F.u c).2.1]

def l (c : Law F) : Fin 3 → ℤ :=
  ![3 * F.K - (F.v c).1, 2 * F.K - (F.v c).2.1 + (F.v c).1, F.K - (F.v c).2.2 + (F.v c).2.1]

def wge (c c' : Law F) : Prop :=
  F.w c' 0 ≤ F.w c 0 ∧ F.w c' 0 + F.w c' 1 ≤ F.w c 0 + F.w c 1 ∧
    F.w c' 0 + F.w c' 1 + F.w c' 2 ≤ F.w c 0 + F.w c 1 + F.w c 2

def sge (c c' : Law F) : Prop :=
  F.l c 0 ≤ F.l c' 0 ∧ F.l c 0 + F.l c 1 ≤ F.l c' 0 + F.l c' 1 ∧
    F.l c 0 + F.l c 1 + F.l c 2 ≤ F.l c' 0 + F.l c' 1 + F.l c' 2

theorem wge_iff (c c' : Law F) : F.wge c c' ↔
    (F.u c').1 ≤ (F.u c).1 ∧ (F.u c').2.1 ≤ (F.u c).2.1 ∧ (F.u c').2.2 ≤ (F.u c).2.2 := by
  simp only [wge, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem sge_iff (c c' : Law F) : F.sge c c' ↔
    (F.v c').1 ≤ (F.v c).1 ∧ (F.v c').2.1 ≤ (F.v c).2.1 ∧ (F.v c').2.2 ≤ (F.v c).2.2 := by
  simp only [sge, l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

def C : Cmp (Law F) where
  wge := F.wge
  sge := F.sge
  floor c := 1 ≤ F.w c 0
  wge_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  wge_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  sge_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  sge_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

theorem m_pos : (1 : ℤ) ≤ F.m := by have := F.pos; simp only [m]; push_cast; omega
theorem M_ge : (8 : ℤ) ≤ F.M := by have := F.m_pos; simp only [M]; nlinarith
theorem M_big : 4 * (F.m : ℤ) ^ 2 < F.M := by simp only [M]; linarith
theorem N_pos : (1 : ℤ) ≤ F.N := by have := F.m_pos; have := F.M_ge; simp only [N]; nlinarith

theorem num0 (k : P) : (0 : ℤ) ≤ F.num k := Int.natCast_nonneg _
theorem numd (k : P) : (F.num k : ℤ) + 1 ≤ d := by have := F.num_lt k; omega
theorem m_eq : (F.m : ℤ) = a + 2 * d := by simp [m]

theorem idx_ge (t : Term P a) : 1 ≤ F.idx t := by
  cases t with
  | orig i => simp only [idx]; omega
  | abs k => simp only [idx]; omega
  | cyc k => simp only [idx]; omega

theorem idx_le (t : Term P a) : F.idx t ≤ F.m := by
  rw [m_eq]
  cases t with
  | orig i => have := i.2; simp only [idx]; omega
  | abs k => have := F.num_lt k; simp only [idx]; omega
  | cyc k => have := F.num_lt k; simp only [idx]; omega

theorem idx_inj {t t' : Term P a} (h : F.idx t = F.idx t') : t = t' := by
  cases t with
  | orig i =>
    have hi := i.2
    cases t' with
    | orig j => simp only [idx] at h; congr 1; ext; omega
    | abs k => simp only [idx] at h; omega
    | cyc k => simp only [idx] at h; omega
  | abs i =>
    have hi := F.num_lt i
    cases t' with
    | orig j => have := j.2; simp only [idx] at h; omega
    | abs k => simp only [idx] at h; congr 1; apply F.num_inj; omega
    | cyc k => simp only [idx] at h; omega
  | cyc i =>
    cases t' with
    | orig j => have := j.2; simp only [idx] at h; omega
    | abs k => have := F.num_lt k; simp only [idx] at h; omega
    | cyc k => simp only [idx] at h; congr 1; apply F.num_inj; omega

theorem lk_nonneg (k : P) : 0 ≤ F.lk k := by unfold lk; split <;> omega
theorem lk_le (k : P) : F.lk k ≤ a := by
  unfold lk; split
  · rename_i i _; have := i.2; omega
  · rename_i i _ _; have := i.2; omega
  · omega

theorem lk_of_occ {b : P × Bool} {i : Fin a} (h : F.occ b = some i) : F.lk (F.cy b) = i.val + 1 := by
  obtain ⟨k, s⟩ := b
  cases s with
  | true => simp only [cy, ite_true, lk, h]
  | false =>
    have hc : F.cy (k, false) = F.nxt.symm k := by simp [cy]
    have hl := F.link (F.nxt.symm k)
    rw [Equiv.apply_symm_apply, h] at hl
    have h1 : F.occ (F.nxt.symm k, true) = none := by simpa using hl
    rw [hc]; unfold lk; rw [Equiv.apply_symm_apply, h1, h]

theorem num_lt_M (k : P) : (F.num k : ℤ) + 1 < F.M := by
  have h1 := F.numd k; have h2 := F.M_big; have h3 := F.m_pos; have h4 := F.m_eq
  nlinarith

theorem t_pos (k : P) : 1 ≤ F.t k := by
  have := mul_nonneg (by linarith [F.M_ge] : 0 ≤ F.M) (F.lk_nonneg k); have := F.num0 k; unfold t; linarith

theorem t_le (k : P) : F.t k ≤ F.N := by
  have h1 := F.lk_le k; have h2 := F.numd k; have h3 := F.m_eq; have h4 := F.M_ge
  have h5 : F.M * F.lk k ≤ F.M * F.m := mul_le_mul_of_nonneg_left (by linarith [F.num0 k]) (by linarith)
  unfold t N; linarith

theorem lt_of_mul_add {M x y p q : ℤ} (hM : 0 < M) (hp : 0 ≤ p) (hq : q < M) (h : M * x + p ≤ M * y + q) : x ≤ y := by
  by_contra hc
  push Not at hc
  have : M * (y + 1) ≤ M * x := mul_le_mul_of_nonneg_left (by omega) (by linarith)
  nlinarith

theorem t_inj {k k' : P} (h : F.t k = F.t k') : k = k' := by
  have h1 := F.num_lt_M k; have h2 := F.num_lt_M k'; have h3 := F.num0 k; have h4 := F.num0 k'
  unfold t at h
  have e : F.lk k = F.lk k' := le_antisymm (lt_of_mul_add (by linarith [F.M_ge]) (by linarith) h2 h.le)
    (lt_of_mul_add (by linarith [F.M_ge]) (by linarith) h1 h.ge)
  rw [e] at h
  apply F.num_inj; omega

theorem r_bounds (b : P × Bool) : F.M * F.idx (.abs b.1) ≤ F.r b ∧ F.r b ≤ F.M * F.idx (.abs b.1) + 1 := by
  simp only [r, idx]; split <;> constructor <;> linarith

theorem r_ne {b : P × Bool} {i : ℤ} (h1 : F.M * i ≤ F.r b) (h2 : F.r b ≤ F.M * i + 1) : i = F.idx (.abs b.1) := by
  have hM := F.M_ge; obtain ⟨h3, h4⟩ := F.r_bounds b
  exact le_antisymm (lt_of_mul_add (M := F.M) (p := 0) (q := 1) (by linarith) le_rfl (by linarith) (by linarith))
    (lt_of_mul_add (M := F.M) (p := 0) (q := 1) (by linarith) le_rfl (by linarith) (by linarith))

theorem r_inj {b b' : P × Bool} (h : F.r b = F.r b') : b = b' := by
  obtain ⟨h3, h4⟩ := F.r_bounds b'
  have e := F.idx_inj (F.r_ne (b := b) (by rw [h]; exact h3) (by rw [h]; exact h4))
  have e1 : b'.1 = b.1 := by simpa using e
  obtain ⟨k, s⟩ := b; obtain ⟨k', s'⟩ := b'
  simp only at e1; subst e1
  unfold r at h
  cases s <;> cases s' <;> simp at h ⊢

theorem r_pos (b : P × Bool) : 1 ≤ F.r b := by
  have := (F.r_bounds b).1; have := F.idx_ge (.abs b.1); have := F.M_ge; nlinarith

theorem r_le (b : P × Bool) : F.r b ≤ F.N := by
  have h1 := (F.r_bounds b).2; have h2 := F.idx_le (.abs b.1); have h3 := F.M_ge; have h4 := F.m_pos
  have : F.M * F.idx (.abs b.1) ≤ F.M * F.m := mul_le_mul_of_nonneg_left h2 (by linarith)
  unfold N; linarith

theorem z_anti {x y : ℤ} (hx : 0 ≤ x) (h : F.z x ≤ F.z y) (hy : 0 ≤ y) : y ≤ x := by
  unfold z at h
  by_contra hc; push Not at hc
  nlinarith

theorem A_pos {i : ℤ} (h0 : 0 ≤ i) (h : i ≤ F.m) : 2 * F.M ≤ F.A i := by
  have hM := F.M_ge
  have : 1 ≤ (F.m : ℤ) ^ 2 + 1 - i ^ 2 := by nlinarith
  unfold A; nlinarith

theorem A_anti {i j : ℤ} (hj : 0 ≤ j) (h : F.A i ≤ F.A j + 1) : j ≤ i ∨ i < 0 := by
  by_contra hc; push Not at hc
  have hM := F.M_ge
  have h1 : 1 ≤ j ^ 2 - i ^ 2 := by nlinarith
  have h2 : F.A i - F.A j = 2 * F.M * (j ^ 2 - i ^ 2) := by unfold A; ring
  nlinarith

theorem bo_nonneg (b : P × Bool) : 0 ≤ F.bo b := by
  unfold bo; split
  · rename_i i _
    have := F.A_pos (i := i.val + 1) (by omega) (by have := i.2; have := F.m_eq; omega)
    linarith [F.M_ge]
  · exact le_rfl

theorem z_t (k : P) : 2 ≤ F.z (F.t k) := by
  have h1 := F.t_pos k; have h2 := F.t_le k; unfold z; nlinarith

def pos' [Fintype P] [DecidableEq P] : Term P a → Finset (P × Bool)
  | .orig i => Finset.univ.filter (fun b => F.occ b = some i)
  | .abs _ => ∅
  | .cyc k => {(k, true), (F.nxt k, false)}

def neg' (_ : NF P a d) [DecidableEq P] : Term P a → Finset (P × Bool)
  | .abs k => {(k, true), (k, false)}
  | _ => ∅

theorem beats_iff (c c' : Law F) : F.C.beats c c' ↔
    ((F.u c').1 ≤ (F.u c).1 ∧ (F.u c').2.1 ≤ (F.u c).2.1 ∧ (F.u c').2.2 ≤ (F.u c).2.2) ∧
    ¬ ((F.u c).1 ≤ (F.u c').1 ∧ (F.u c).2.1 ≤ (F.u c').2.1 ∧ (F.u c).2.2 ≤ (F.u c').2.2) := by
  rw [← F.wge_iff, ← F.wge_iff]; rfl

theorem sup_iff (c c' : Law F) : F.C.sup c c' ↔
    ((F.v c').1 ≤ (F.v c).1 ∧ (F.v c').2.1 ≤ (F.v c).2.1 ∧ (F.v c').2.2 ≤ (F.v c).2.2) ∧
    ¬ ((F.v c).1 ≤ (F.v c').1 ∧ (F.v c).2.1 ≤ (F.v c').2.1 ∧ (F.v c).2.2 ≤ (F.v c').2.2) := by
  rw [← F.sge_iff, ← F.sge_iff]; rfl

theorem floor_iff (c : Law F) : F.C.floor c ↔ 1 ≤ (F.u c).1 := by
  show 1 ≤ F.w c 0 ↔ _
  simp [w]

theorem guard_short (p : {p : Term P a × Term P a // F.idx p.1 < F.idx p.2}) {r : ℤ} (hr : 0 ≤ r)
    (h1 : 2 * r ≤ F.M * (F.idx p.1.1 + F.idx p.1.2))
    (h2 : F.z r ≤ 2 * (F.N ^ 2 + 1) - (F.M * F.idx p.1.1 + 1) ^ 2 - (F.M * F.idx p.1.2 + 1) ^ 2 + 1) : False := by
  unfold z at h2
  have a1 := F.idx_ge p.1.1; have a2 := F.idx_ge p.1.2; have hM := F.M_ge
  set x := F.M * F.idx p.1.1; set y := F.M * F.idx p.1.2
  have hxy : 2 * r ≤ x + y := by simp only [x, y]; linarith
  nlinarith [sq_nonneg (x - y), mul_self_le_mul_self (by linarith : 0 ≤ 2 * r) hxy]

theorem guard_short' (p : {p : Term P a × Term P a // F.idx p.1 < F.idx p.2}) {i : ℤ} (hi : 1 ≤ i)
    (h1 : 2 * F.M * i ≤ F.M * (F.idx p.1.1 + F.idx p.1.2))
    (h2 : F.z (F.M * i + 1) ≤
      2 * (F.N ^ 2 + 1) - (F.M * F.idx p.1.1 + 1) ^ 2 - (F.M * F.idx p.1.2 + 1) ^ 2 + 1) : False := by
  unfold z at h2
  have a1 := F.idx_ge p.1.1; have a2 := F.idx_ge p.1.2; have hM := F.M_ge; have hlt := p.2
  have hd : F.M ≤ F.M * F.idx p.1.2 - F.M * F.idx p.1.1 := by nlinarith
  have hxy : 2 * (F.M * i) ≤ F.M * F.idx p.1.1 + F.M * F.idx p.1.2 := by linarith
  have h0 : 0 ≤ F.M * i := by nlinarith
  set x := F.M * F.idx p.1.1; set y := F.M * F.idx p.1.2; set q := F.M * i
  have h3 := mul_self_le_mul_self (by linarith : 0 ≤ 2 * q) hxy
  have h4 : 64 ≤ (y - x) * (y - x) := by nlinarith
  nlinarith

theorem bo_of_some {b : P × Bool} {i : Fin a} (h : F.occ b = some i) : F.bo b = F.A (i.val + 1) + 1 := by
  simp [bo, h]

theorem first_block (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ a + d) (c : Law F) (ha : F.A i ≤ (F.v c).1)
    (hb : 2 * F.M * i ≤ (F.v c).2.1) :
    (∃ b j, c = .B b ∧ F.occ b = some j ∧ (j.val : ℤ) + 1 = i) ∨
    (∃ t, c = .U t ∧ F.idx t = i) := by
  have hM := F.M_ge; have hm := F.m_eq
  have hAi := F.A_pos (i := i) (by linarith) (by omega)
  have key : ∀ i' : ℤ, 1 ≤ i' → F.A i ≤ F.A i' → 2 * F.M * i ≤ 2 * F.M * i' → i' = i := by
    intro i' h1' hA' hB'
    refine le_antisymm ?_ (by nlinarith)
    rcases F.A_anti (i := i) (j := i') (by linarith) (by linarith) with h | h <;> linarith
  cases c with
  | U t =>
    cases t with
    | orig j => right; exact ⟨_, rfl, key _ (F.idx_ge _) ha hb⟩
    | abs k => right; exact ⟨_, rfl, key _ (F.idx_ge _) ha hb⟩
    | cyc k => simp only [v] at ha; linarith
  | B b =>
    left
    simp only [v] at ha hb
    cases h : F.occ b with
    | none => rw [bo, h] at ha; simp only at ha; linarith
    | some j =>
      refine ⟨b, j, rfl, h, ?_⟩
      rw [F.bo_of_some h] at ha
      have hl := F.lk_of_occ h
      unfold t at hb; rw [hl] at hb
      refine le_antisymm ?_ ?_
      · rcases F.A_anti (i := i) (j := j.val + 1) (by omega) ha with h | h <;> linarith
      · exact lt_of_mul_add (M := F.M) (p := 0) (by linarith) le_rfl (F.num_lt_M (F.cy b)) (by linarith)
  | X b => simp only [v] at ha; linarith
  | G p => simp only [v] at ha; linarith

theorem mem_cyc [Fintype P] [DecidableEq P] {b : P × Bool} {k : P} (h : F.cy b = k) : b ∈ F.pos' (.cyc k) := by
  obtain ⟨k', s⟩ := b
  subst h
  cases s <;> simp [pos', cy]

theorem cy_of_mem [Fintype P] [DecidableEq P] {b : P × Bool} {k : P} (h : b ∈ F.pos' (.cyc k)) : F.cy b = k := by
  simp only [pos', Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> simp [cy]

theorem mem_orig [Fintype P] [DecidableEq P] {b : P × Bool} {i : Fin a} :
    b ∈ F.pos' (.orig i) ↔ F.occ b = some i := by simp [pos']

def gadget [Fintype P] [DecidableEq P] : Gadget F.C (Term P a) (P × Bool) where
  U := .U
  B := .B
  X := .X
  pos := F.pos'
  neg := F.neg'
  X_inj := fun _ _ h => by simpa using h
  B_ne_X := fun _ _ h => by simp at h
  U_ne_X := fun _ _ h => by simp at h
  U_ne_B := fun _ _ h => by simp at h
  XB := fun b => by
    rw [beats_iff]; simp only [u]
    exact ⟨⟨by norm_num, le_rfl, le_rfl⟩, fun h => by have := h.1; norm_num at this⟩
  BJ := fun b c h => by
    rw [beats_iff] at h; obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    have hr := F.r_pos b
    cases c with
    | U t =>
      simp only [u] at h2 h3
      have hi := F.idx_ge t; have hM := F.M_ge
      have := F.z_anti (by linarith) h3 (by nlinarith)
      linarith
    | B b' =>
      simp only [u] at h2 h3
      have := F.z_anti (by linarith) h3 (by linarith [F.r_pos b'])
      have e := F.r_inj (b := b') (b' := b) (by linarith)
      subst e; exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ h4
    | X b' =>
      simp only [u] at h2 h3
      have := F.z_anti (by linarith) h3 (by linarith [F.r_pos b'])
      rw [F.r_inj (b := b') (b' := b) (by linarith)]
    | G p => simp only [u] at h2 h3; exact (F.guard_short p (by linarith) h2 h3).elim
  UJ1 := fun t c h => by
    rw [beats_iff] at h; obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    have hi := F.idx_ge t; have hM := F.M_ge
    have hMi : F.M ≤ F.M * F.idx t := by nlinarith
    cases c with
    | U t' =>
      simp only [u] at h2 h3
      have hi' := F.idx_ge t'
      have := F.z_anti (by linarith) h3 (by nlinarith)
      have e : F.idx t' = F.idx t := by
        apply mul_left_cancel₀ (by linarith : F.M ≠ 0); linarith
      rw [F.idx_inj e] at h4; exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ h4
    | B b => simp only [u] at h1; norm_num at h1
    | X b =>
      simp only [u] at h2 h3
      have := F.z_anti (by linarith) h3 (by linarith [F.r_pos b])
      have e := F.idx_inj (F.r_ne (b := b) (i := F.idx t) (by linarith) this)
      subst e
      refine ⟨b, ?_, rfl⟩
      obtain ⟨k, s⟩ := b; cases s <;> simp [neg']
    | G p => simp only [u] at h2 h3; exact (F.guard_short' p hi h2 h3).elim
  UJ2 := fun t b h => by
    have e : t = .abs b.1 := by
      cases t with
      | abs k =>
        simp only [neg', Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> rfl
      | orig i => simp [neg'] at h
      | cyc k => simp [neg'] at h
    subst e
    obtain ⟨h3, h4⟩ := F.r_bounds b; have hr := F.r_pos b
    have hM := F.M_ge; have hi := F.idx_ge (.abs b.1)
    rw [beats_iff]; simp only [u]
    refine ⟨⟨le_rfl, by linarith, ?_⟩, fun h => ?_⟩
    · unfold z; nlinarith
    · have := F.z_anti (by nlinarith) h.2.2 (by linarith)
      linarith [h.2.1]
  UT := fun t c h => by
    rw [sup_iff] at h; obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
    have fin : ∀ i : ℤ, F.idx t = i → 1 ≤ i → i ≤ a + d → F.A i ≤ (F.v c).1 → 2 * F.M * i ≤ (F.v c).2.1 →
        ∃ b ∈ F.pos' t, c = .B b := by
      intro i ht hi1 hi2 ha hb
      rcases F.first_block i hi1 hi2 c ha hb with ⟨b, j, rfl, ho, hj⟩ | ⟨t', rfl, ht'⟩
      · have : t = .orig j := F.idx_inj (by rw [ht]; exact hj.symm)
        subst this
        exact ⟨b, by simp [pos', ho], rfl⟩
      · have : t' = t := F.idx_inj (by rw [ht', ht])
        subst this; exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ h4
    cases t with
    | orig i => exact fin _ rfl (F.idx_ge _) (by have := i.2; simp only [idx]; omega) h1 h2
    | abs k => exact fin _ rfl (F.idx_ge _) (by have := F.numd k; simp only [idx]; omega) h1 h2
    | cyc k =>
      simp only [v] at h2 h3
      have hz := F.z_t k; have ht := F.t_pos k
      cases c with
      | U t' =>
        cases t' with
        | orig j => simp only at h3; linarith
        | abs k' => simp only at h3; linarith
        | cyc k' =>
          simp only at h2 h3
          have := F.z_anti (by linarith) h3 (by linarith [F.t_pos k'])
          rw [F.t_inj (k := k') (k' := k) (by linarith)] at h4
          exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ h4
      | B b =>
        simp only at h2 h3
        refine ⟨b, F.mem_cyc (F.t_inj (le_antisymm ?_ (by linarith))), rfl⟩
        have := F.t_pos (F.cy b)
        unfold z at h3; by_contra hc; push Not at hc; nlinarith
      | X b => simp only at h3; linarith
      | G p => simp only at h3; linarith
  OB := fun t b h => by
    rw [sup_iff]
    have hb0 := F.bo_nonneg b; have hz := F.z_t (F.cy b)
    cases t with
    | orig i =>
      have ho : F.occ b = some i := by simpa [pos'] using h
      have hl := F.lk_of_occ ho; have hM := F.M_ge; have := F.num0 (F.cy b)
      simp only [v]; rw [F.bo_of_some ho]
      refine ⟨⟨by linarith, ?_, by linarith⟩, fun h => by linarith [h.1]⟩
      unfold NF.t; rw [hl]; linarith
    | abs k => simp [pos'] at h
    | cyc k =>
      have := F.cy_of_mem h; subst this
      simp only [v]
      exact ⟨⟨hb0, le_rfl, by linarith⟩, fun h => by linarith [h.2.2]⟩
  OP := fun c b hf hU => by
    have hb0 := F.bo_nonneg b; have hz := F.z_t (F.cy b); have ht := F.t_pos (F.cy b)
    rw [sup_iff]
    cases c with
    | U t => exact absurd rfl (hU t)
    | B b' => rw [floor_iff] at hf; simp only [u] at hf; norm_num at hf
    | X b' => simp only [v]; exact ⟨⟨hb0, by linarith, by linarith⟩, fun h => by linarith [h.2.2]⟩
    | G p => simp only [v]; exact ⟨⟨hb0, by linarith, by linarith⟩, fun h => by linarith [h.2.2]⟩
  eqFloor := fun c c' h1 h2 => by
    have e1 : F.w c' 0 ≤ F.w c 0 := h1.1
    have e2 : F.w c 0 ≤ F.w c' 0 := h2.1
    show 1 ≤ F.w c 0 ↔ 1 ≤ F.w c' 0
    constructor <;> intro h <;> linarith
  F := fun c => by
    rw [floor_iff]
    cases c <;> simp [u]
  C0 := ⟨.orig ⟨0, F.pos⟩, rfl⟩

theorem off_u (c : Law F) : (0 ≤ (F.u c).1 ∧ (F.u c).1 ≤ 1) ∧ (0 ≤ (F.u c).2.1 ∧ (F.u c).2.1 ≤ 2 * F.N) ∧
    0 ≤ (F.u c).2.2 ∧ (F.u c).2.2 ≤ 2 * F.N ^ 2 + 1 := by
  have hM := F.M_ge; have hm := F.m_pos
  have hi : ∀ t : Term P a, 1 ≤ F.M * F.idx t ∧ F.M * F.idx t + 1 ≤ F.N := fun t => by
    have h1 := F.idx_ge t
    have h2 : F.M * F.idx t ≤ F.M * F.m := mul_le_mul_of_nonneg_left (F.idx_le t) (by linarith)
    refine ⟨by nlinarith, ?_⟩
    unfold N; linarith
  have hz : ∀ x : ℤ, 1 ≤ x → x ≤ F.N → 0 ≤ F.z x ∧ F.z x ≤ 2 * F.N ^ 2 + 1 := fun x h1 h2 => by
    unfold z; constructor <;> nlinarith
  cases c with
  | U t =>
    obtain ⟨h1, h2⟩ := hi t
    exact ⟨⟨by simp [u], by simp [u]⟩, ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩, hz _ (by linarith) h2⟩
  | B b =>
    have h1 := F.r_pos b; have h2 := F.r_le b
    exact ⟨⟨by simp [u], by simp [u]⟩, ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩, hz _ h1 h2⟩
  | X b =>
    have h1 := F.r_pos b; have h2 := F.r_le b
    exact ⟨⟨by simp [u], by simp [u]⟩, ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩, hz _ h1 h2⟩
  | G p =>
    obtain ⟨h1, h2⟩ := hi p.1.1; obtain ⟨h3, h4⟩ := hi p.1.2
    refine ⟨⟨by simp [u], by simp [u]⟩, ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩, ?_, ?_⟩ <;>
      simp only [u] <;> nlinarith

theorem A_le (i : ℤ) : F.A i ≤ 2 * F.N ^ 2 := by
  have hM := F.M_ge; have hm := F.m_pos
  have h1 : F.A i ≤ 2 * F.M * ((F.m : ℤ) ^ 2 + 1) := by unfold A; nlinarith [mul_nonneg (by linarith : 0 ≤ F.M) (sq_nonneg i)]
  have h2 : F.N ^ 2 = F.M * F.M * (F.m : ℤ) ^ 2 + (2 * F.M + 1) * (F.m : ℤ) ^ 2 := by unfold N; ring
  have h3 : 1 ≤ (F.m : ℤ) ^ 2 := by nlinarith
  have h4 : F.M * (F.m : ℤ) ^ 2 ≤ F.M * F.M * (F.m : ℤ) ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ F.M) (by linarith : 0 ≤ (F.m : ℤ) ^ 2)]
  nlinarith

theorem off_v (c : Law F) : (0 ≤ (F.v c).1 ∧ (F.v c).1 ≤ 2 * F.N ^ 2 + 1) ∧
    (0 ≤ (F.v c).2.1 ∧ (F.v c).2.1 ≤ 2 * F.N) ∧ 0 ≤ (F.v c).2.2 ∧ (F.v c).2.2 ≤ 2 * F.N ^ 2 + 1 := by
  have hM := F.M_ge; have hm := F.m_pos; have hN := F.N_pos
  have first : ∀ i : ℤ, 1 ≤ i → i ≤ F.m →
      (0 ≤ F.A i ∧ F.A i ≤ 2 * F.N ^ 2) ∧ 0 ≤ 2 * F.M * i ∧ 2 * F.M * i ≤ 2 * F.N := fun i h1 h2 => by
    have h3 : F.M * i ≤ F.M * F.m := mul_le_mul_of_nonneg_left h2 (by linarith)
    refine ⟨⟨by linarith [F.A_pos (by linarith) h2], F.A_le i⟩, by nlinarith, ?_⟩
    unfold N; linarith
  have ht : ∀ k, 0 ≤ 2 * F.t k ∧ 2 * F.t k ≤ 2 * F.N ∧ 0 ≤ F.z (F.t k) ∧ F.z (F.t k) + 1 ≤ 2 * F.N ^ 2 + 1 := fun k => by
    have h1 := F.t_pos k; have h2 := F.t_le k
    refine ⟨by linarith, by linarith, by linarith [F.z_t k], ?_⟩
    unfold z; nlinarith
  cases c with
  | U t =>
    cases t with
    | orig i =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := first (i.val + 1) (by omega) (F.idx_le (.orig i))
      simp only [v]; exact ⟨⟨h1, by linarith⟩, ⟨h3, h4⟩, le_rfl, by positivity⟩
    | abs k =>
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := first (a + F.num k + 1) (F.idx_ge (.abs k)) (F.idx_le (.abs k))
      simp only [v]; exact ⟨⟨h1, by linarith⟩, ⟨h3, h4⟩, le_rfl, by positivity⟩
    | cyc k =>
      obtain ⟨h1, h2, h3, h4⟩ := ht k
      simp only [v]; exact ⟨⟨le_rfl, by positivity⟩, ⟨h1, h2⟩, h3, by linarith⟩
  | B b =>
    obtain ⟨h1, h2, h3, h4⟩ := ht (F.cy b)
    simp only [v]
    refine ⟨⟨F.bo_nonneg b, ?_⟩, ⟨h1, h2⟩, by linarith, h4⟩
    unfold bo; split
    · rename_i i _; linarith [F.A_le (i.val + 1)]
    · positivity
  | X b => simp only [v]; exact ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by linarith⟩, le_rfl, by positivity⟩
  | G p => simp only [v]; exact ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by linarith⟩, le_rfl, by positivity⟩

theorem rows_order (c : Law F) : (0 ≤ F.w c 0 ∧ F.w c 0 ≤ F.w c 1 ∧ F.w c 1 ≤ F.w c 2) ∧
    0 ≤ F.l c 2 ∧ F.l c 2 ≤ F.l c 1 ∧ F.l c 1 ≤ F.l c 0 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := F.off_u c
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := F.off_v c
  have hN := F.N_pos
  have hK : F.K = 4 * F.N ^ 2 + 5 := rfl
  have h1 : F.N ≤ F.N ^ 2 := by nlinarith
  simp only [w, l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨⟨a1, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem rows_le (c : Law F) (s : Fin 3) : F.w c s ≤ 3 * F.K ∧ F.l c s ≤ 3 * F.K := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := F.off_u c
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := F.off_v c
  have hN := F.N_pos
  have hK : F.K = 4 * F.N ^ 2 + 5 := rfl
  have h1 : F.N ≤ F.N ^ 2 := by nlinarith
  fin_cases s <;> simp only [w, l, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> constructor <;> linarith

theorem K_eq : F.K = 4 * (F.m : ℤ) ^ 2 * (4 * (F.m : ℤ) ^ 2 + 5) ^ 2 + 5 := by
  unfold K N M; ring

def lawEquiv : Law F ≃ Term P a ⊕ (P × Bool) ⊕ (P × Bool) ⊕ {p : Term P a × Term P a // F.idx p.1 < F.idx p.2} where
  toFun | .U t => .inl t | .B b => .inr (.inl b) | .X b => .inr (.inr (.inl b)) | .G p => .inr (.inr (.inr p))
  invFun | .inl t => .U t | .inr (.inl b) => .B b | .inr (.inr (.inl b)) => .X b | .inr (.inr (.inr p)) => .G p
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with t | b | b | p <;> rfl

def termEquiv : Term P a ≃ Fin a ⊕ P ⊕ P where
  toFun | .orig i => .inl i | .abs k => .inr (.inl k) | .cyc k => .inr (.inr k)
  invFun | .inl i => .orig i | .inr (.inl k) => .abs k | .inr (.inr k) => .cyc k
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with t | b | b <;> rfl

instance [Fintype P] [DecidableEq P] : Fintype (Law F) := Fintype.ofEquiv _ F.lawEquiv.symm

theorem card_law_le [Fintype P] [DecidableEq P] : Fintype.card (Law F) ≤ F.m + 4 * d + F.m ^ 2 := by
  have hP : Fintype.card P ≤ d := by
    simpa using Fintype.card_le_of_injective (fun k => (⟨F.num k, F.num_lt k⟩ : Fin d))
      (fun a b h => F.num_inj (by simpa using h))
  have hT : Fintype.card (Term P a) ≤ F.m := by
    rw [Fintype.card_congr termEquiv]; simp [m]; omega
  have hG : Fintype.card {p : Term P a × Term P a // F.idx p.1 < F.idx p.2} ≤ F.m ^ 2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, sq]; exact Nat.mul_le_mul hT hT
  rw [Fintype.card_congr F.lawEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

end NF

namespace DNF

variable {n a : ℕ} (T : Fin (a + 1) → Finset (Fin n × Bool))

def Holds (v : Fin n → Bool) (i : Fin (a + 1)) : Prop := ∀ x ∈ T i, v x.1 = x.2

def nf : NF (Fin n × Fin (4 * (a + 1))) (a + 1) (n * (4 * (a + 1))) where
  num k := (finProdFinEquiv k).val
  num_inj _ _ h := finProdFinEquiv.injective (Fin.ext h)
  num_lt k := (finProdFinEquiv k).2
  nxt := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  occ b := if b.1.2.val % 4 = (if b.2 then 0 else 2) ∧ (b.1.1, b.2) ∈ T ⟨b.1.2.val / 4, by have := b.1.2.2; omega⟩
    then some ⟨b.1.2.val / 4, by have := b.1.2.2; omega⟩ else none
  link k := by
    obtain ⟨x, c⟩ := k
    by_cases h : c.val % 4 = 0
    · right
      have h1 : ((c + 1 : Fin (4 * (a + 1))).val) % 4 = 1 := by
        rw [Fin.val_add, Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), Fin.val_one', Nat.add_mod,
          Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), h]
      simp [h1]
    · left; simp [h]
  pos := Nat.succ_pos a

def enc (v : Fin n → Bool) : Finset ((Fin n × Fin (4 * (a + 1))) × Bool) :=
  Finset.univ.filter (fun b => b.2 = v b.1.1)

noncomputable def menu (s : Finset ((Fin n × Fin (4 * (a + 1))) × Bool)) : Finset (NF.Law (nf T)) :=
  (nf T).gadget.menu s

theorem occ_iff (b : (Fin n × Fin (4 * (a + 1))) × Bool) (i : Fin (a + 1)) : (nf T).occ b = some i ↔
    b.1.2.val = 4 * i.val + (if b.2 then 0 else 2) ∧ (b.1.1, b.2) ∈ T i := by
  obtain ⟨⟨x, c⟩, s⟩ := b
  have hc := c.2
  simp only [nf]
  constructor
  · intro h
    by_cases h1 : c.val % 4 = (if s then 0 else 2) ∧ (x, s) ∈ T ⟨c.val / 4, by omega⟩
    · rw [ite_eq_left h1] at h
      have hi : (⟨c.val / 4, by omega⟩ : Fin (a + 1)) = i := Option.some.inj h
      subst hi
      exact ⟨by have := h1.1; cases s <;> simp at this ⊢ <;> omega, h1.2⟩
    · rw [ite_eq_right h1] at h; simp at h
  · rintro ⟨h1, h2⟩
    have e1 : c.val % 4 = (if s then 0 else 2) := by cases s <;> simp at h1 ⊢ <;> omega
    have e2 : (⟨c.val / 4, by omega⟩ : Fin (a + 1)) = i := by
      ext; cases s <;> simp at h1 ⊢ <;> omega
    rw [ite_eq_left ⟨e1, by rw [e2]; exact h2⟩, e2]

theorem mem_enc (v : Fin n → Bool) (b : (Fin n × Fin (4 * (a + 1))) × Bool) : b ∈ enc (a := a) v ↔ b.2 = v b.1.1 := by
  simp [enc]

theorem orig_iff (v : Fin n → Bool) (i : Fin (a + 1)) : (nf T).pos' (.orig i) ⊆ enc v ↔ Holds T v i := by
  constructor
  · rintro h ⟨x, s⟩ hx
    have hlt : 4 * i.val + (if s then 0 else 2) < 4 * (a + 1) := by have := i.2; split <;> omega
    exact ((mem_enc v _).1 (h ((nf T).mem_orig.2 ((occ_iff T ((x, ⟨_, hlt⟩), s) i).2 ⟨rfl, hx⟩)))).symm
  · intro h b hb
    exact (mem_enc v b).2 (h _ ((occ_iff T b i).1 ((nf T).mem_orig.1 hb)).2).symm

theorem nxt_ofNat (x : Fin n) (k : ℕ) :
    (nf T).nxt (x, Fin.ofNat (4 * (a + 1)) k) = (x, Fin.ofNat (4 * (a + 1)) (k + 1)) := by
  show (x, Fin.ofNat (4 * (a + 1)) k + 1) = _
  congr 1
  ext
  simp only [Fin.val_add, Fin.val_one', Fin.ofNat, Nat.add_mod, Nat.mod_mod]

theorem fails_iff (s : Finset ((Fin n × Fin (4 * (a + 1))) × Bool)) :
    (nf T).C.Fails (menu T s) ↔ ∃ v, s = enc v ∧ ∀ i, ¬ Holds T v i := by
  rw [menu, Gadget.fails_iff_none]
  constructor
  · intro h
    have cyc : ∀ x : Fin n,
        (∀ k, ((x, Fin.ofNat (4 * (a + 1)) k), true) ∈ s ∧ ¬ ((x, Fin.ofNat (4 * (a + 1)) k), false) ∈ s) ∨
        (∀ k, ¬ ((x, Fin.ofNat (4 * (a + 1)) k), true) ∈ s ∧ ((x, Fin.ofNat (4 * (a + 1)) k), false) ∈ s) := by
      intro x
      have per : ∀ k, Fin.ofNat (4 * (a + 1)) (k + (4 * a + 3 + 1)) = Fin.ofNat (4 * (a + 1)) k := by
        intro k; ext
        show (k + (4 * a + 3 + 1)) % (4 * (a + 1)) = k % (4 * (a + 1))
        rw [show 4 * a + 3 + 1 = 4 * (a + 1) by ring, Nat.add_mod_right]
      refine cycle_consistent (4 * a + 3) (fun k => ((x, Fin.ofNat (4 * (a + 1)) k), true) ∈ s)
        (fun k => ((x, Fin.ofNat (4 * (a + 1)) k), false) ∈ s) (fun k => by simp only [per])
        (fun k => by simp only [per]) (fun k => ?_) (fun k hk => ?_)
      · by_contra hc; push Not at hc
        refine h (.abs (x, Fin.ofNat (4 * (a + 1)) k)) ⟨by simp [NF.gadget, NF.pos'], fun b hb => ?_⟩
        simp only [NF.gadget, NF.neg', Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact hc.1
        · exact hc.2
      · refine h (.cyc (x, Fin.ofNat (4 * (a + 1)) k)) ⟨fun b hb => ?_, by simp [NF.gadget, NF.neg']⟩
        simp only [NF.gadget, NF.pos', Finset.mem_insert, Finset.mem_singleton, nxt_ofNat] at hb
        rcases hb with rfl | rfl
        · exact hk.1
        · exact hk.2
    have sur : ∀ c : Fin (4 * (a + 1)), Fin.ofNat (4 * (a + 1)) c.val = c := fun c => by
      ext; exact Nat.mod_eq_of_lt c.2
    have hs : s = enc (fun x => decide (((x, 0), true) ∈ s)) := by
      ext ⟨⟨x, c⟩, b⟩
      rw [mem_enc]
      have h0 : Fin.ofNat (4 * (a + 1)) 0 = 0 := by ext; simp
      rcases cyc x with hx | hx
      · have h1 := (hx 0).1; have h2 := hx c.val
        rw [h0] at h1; rw [sur] at h2
        cases b <;> simp [h1, h2.1, h2.2]
      · have h1 := (hx 0).1; have h2 := hx c.val
        rw [h0] at h1; rw [sur] at h2
        cases b <;> simp [h1, h2.1, h2.2]
    refine ⟨_, hs, fun i hi => h (.orig i) ⟨?_, by simp [NF.gadget, NF.neg']⟩⟩
    rw [hs]; exact (orig_iff T _ i).2 hi
  · rintro ⟨v, rfl, hv⟩ t ⟨h1, h2⟩
    cases t with
    | orig i => exact hv i ((orig_iff T v i).1 h1)
    | abs k =>
      have h3 := h2 (k, true) (by simp [NF.gadget, NF.neg'])
      have h4 := h2 (k, false) (by simp [NF.gadget, NF.neg'])
      rw [mem_enc] at h3 h4
      cases hv' : v k.1 <;> simp [hv'] at h3 h4
    | cyc k =>
      have h3 := h1 (show (k, true) ∈ (nf T).pos' (.cyc k) by simp [NF.pos'])
      have h4 := h1 (show ((nf T).nxt k, false) ∈ (nf T).pos' (.cyc k) by simp [NF.pos'])
      rw [mem_enc] at h3 h4
      have h5 : ((nf T).nxt k).1 = k.1 := rfl
      simp only [h5] at h4
      rw [← h3] at h4; simp at h4

theorem exists_fails_iff : (∃ s, (nf T).C.Fails (menu T s)) ↔ ∃ v, ∀ i, ¬ Holds T v i := by
  constructor
  · rintro ⟨s, hs⟩; obtain ⟨v, _, hv⟩ := (fails_iff T s).1 hs; exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩; exact ⟨enc v, (fails_iff T _).2 ⟨v, rfl, hv⟩⟩

theorem entrant_floor (b : (Fin n × Fin (4 * (a + 1))) × Bool) : (nf T).C.floor (.X b) :=
  ((nf T).floor_iff _).2 (by simp [NF.u])

theorem floor_best (c : NF.Law (nf T)) : (nf T).w c 0 ≤ 1 := by
  have := ((nf T).off_u c).1.2
  simpa [NF.w] using this

end DNF

namespace Quant

variable {k nz t : ℕ} (Φ : Fin (t + 1) → Finset ((Fin k ⊕ Fin nz) × Bool))

def True' (x : Fin k → Bool) (z : Fin nz → Bool) : Prop :=
  ∃ j, ∀ e ∈ Φ j, Sum.elim x z e.1 = e.2

abbrev V (k nz : ℕ) := (Fin k ⊕ Fin k) ⊕ Fin nz ⊕ Fin k

abbrev I (k t : ℕ) := (Fin k ⊕ Fin k) ⊕ Fin k ⊕ Fin (t + 1)

def noY : Finset (V k nz × Bool) := Finset.univ.image (fun i => (.inr (.inr i), false))

def lit (e : (Fin k ⊕ Fin nz) × Bool) : V k nz × Bool :=
  match e with
  | (.inl i, true) => (.inl (.inl i), true)
  | (.inl i, false) => (.inl (.inr i), true)
  | (.inr j, b) => (.inr (.inl j), b)

def ψ : I k t → Finset (V k nz × Bool)
  | .inl (.inl i) => {(.inr (.inr i), true), (.inl (.inl i), true)}
  | .inl (.inr i) => {(.inr (.inr i), true), (.inl (.inr i), true)}
  | .inr (.inl i) => {(.inl (.inl i), true), (.inl (.inr i), true)} ∪ noY
  | .inr (.inr j) => (Φ j).image lit ∪ noY

noncomputable def eV : V k nz ≃ Fin (Fintype.card (V k nz)) := Fintype.equivFin _
noncomputable def eI : I k t ≃ Fin (k + k + k + t + 1) :=
  Fintype.equivFinOfCardEq (by simp; ring)

noncomputable def T : Fin (k + k + k + t + 1) → Finset (Fin (Fintype.card (V k nz)) × Bool) :=
  fun i => (ψ Φ (eI.symm i)).image (fun e => (eV e.1, e.2))

abbrev Bit (k nz t : ℕ) := (Fin (Fintype.card (V k nz)) × Fin (4 * (k + k + k + t + 1))) × Bool

noncomputable def bit (x : Fin k ⊕ Fin k) : Bit k nz t := ((eV (.inl x), 0), true)

open Classical in

noncomputable def price (b : Bit k nz t) : ℕ := if ∃ x, b = bit x then 1 else k + 1

theorem bit_inj : Function.Injective (bit (k := k) (nz := nz) (t := t)) := by
  intro x y h
  simpa [bit] using h

theorem holds_iff (v : V k nz → Bool) (i : I k t) :
    DNF.Holds (T Φ) (v ∘ eV.symm) (eI i) ↔ ∀ e ∈ ψ Φ i, v e.1 = e.2 := by
  constructor
  · intro h e he
    have := h (eV e.1, e.2) (by simp only [T, Equiv.symm_apply_apply]; exact Finset.mem_image_of_mem _ he)
    simpa using this
  · intro h e he
    simp only [T, Equiv.symm_apply_apply, Finset.mem_image] at he
    obtain ⟨e', he', rfl⟩ := he
    simpa using h e' he'

def asg (p q : Fin k → Bool) (z : Fin nz → Bool) (y : Fin k → Bool) : V k nz → Bool :=
  Sum.elim (Sum.elim p q) (Sum.elim z y)

theorem noY_iff (p q z) (y : Fin k → Bool) : (∀ e ∈ noY (k := k) (nz := nz), asg p q z y e.1 = e.2) ↔ ∀ i, y i = false := by
  simp [noY, asg]

theorem psi_iff (p q : Fin k → Bool) (z : Fin nz → Bool) (y : Fin k → Bool) :
    (∃ i, ∀ e ∈ ψ Φ i, asg p q z y e.1 = e.2) ↔
      (∃ i, y i = true ∧ (p i = true ∨ q i = true)) ∨
      ((∀ i, y i = false) ∧ ((∃ i, p i = true ∧ q i = true) ∨
        ∃ j, ∀ e ∈ Φ j, asg p q z y (lit e).1 = (lit e).2)) := by
  have hu : ∀ (A : Finset (V k nz × Bool)), (∀ e ∈ A ∪ noY, asg p q z y e.1 = e.2) ↔
      (∀ e ∈ A, asg p q z y e.1 = e.2) ∧ ∀ i, y i = false := by
    intro A
    rw [← noY_iff p q z y]
    simp only [Finset.mem_union]
    constructor
    · intro h; exact ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩
    · rintro ⟨h1, h2⟩ e (he | he)
      · exact h1 e he
      · exact h2 e he
  constructor
  · rintro ⟨(i | i) | i | j, h⟩
    · left; exact ⟨i, by simpa [asg] using h (.inr (.inr i), true) (by simp [ψ]), .inl (by simpa [asg] using h (.inl (.inl i), true) (by simp [ψ]))⟩
    · left; exact ⟨i, by simpa [asg] using h (.inr (.inr i), true) (by simp [ψ]), .inr (by simpa [asg] using h (.inl (.inr i), true) (by simp [ψ]))⟩
    · obtain ⟨h1, h2⟩ := (hu _).1 h
      exact .inr ⟨h2, .inl ⟨i, by simpa [asg] using h1 (.inl (.inl i), true) (by simp),
        by simpa [asg] using h1 (.inl (.inr i), true) (by simp)⟩⟩
    · obtain ⟨h1, h2⟩ := (hu _).1 h
      exact .inr ⟨h2, .inr ⟨j, fun e he => h1 _ (Finset.mem_image_of_mem _ he)⟩⟩
  · rintro (⟨i, hy, hp | hq⟩ | ⟨hy, ⟨i, hp, hq⟩ | ⟨j, hj⟩⟩)
    · exact ⟨.inl (.inl i), by simp [ψ, asg, hy, hp]⟩
    · exact ⟨.inl (.inr i), by simp [ψ, asg, hy, hq]⟩
    · exact ⟨.inr (.inl i), (hu _).2 ⟨by simp [asg, hp, hq], hy⟩⟩
    · refine ⟨.inr (.inr j), (hu _).2 ⟨fun e he => ?_, hy⟩⟩
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
      exact hj e' he'

theorem fails_asg (v : V k nz → Bool) :
    (DNF.nf (T Φ)).C.Fails (DNF.menu (T Φ) (DNF.enc (v ∘ eV.symm))) ↔ ¬ ∃ i, ∀ e ∈ ψ Φ i, v e.1 = e.2 := by
  rw [DNF.fails_iff]
  constructor
  · rintro ⟨w, hw, h⟩ ⟨i, hi⟩
    have : v ∘ eV.symm = w := by
      funext x
      have := (Finset.ext_iff.1 hw ((x, 0), (v ∘ eV.symm) x))
      rw [DNF.mem_enc, DNF.mem_enc] at this
      exact this.1 rfl
    subst this
    exact h (eI i) ((holds_iff Φ v i).2 hi)
  · intro h
    refine ⟨_, rfl, fun i hi => h ⟨eI.symm i, (holds_iff Φ v _).1 (by simpa using hi)⟩⟩

theorem bit_mem (v : V k nz → Bool) (x : Fin k ⊕ Fin k) :
    bit x ∈ DNF.enc (a := k + k + k + t) (v ∘ eV.symm) ↔ v (.inl x) = true := by
  rw [DNF.mem_enc]
  show true = v (eV.symm (eV (.inl x))) ↔ _
  rw [Equiv.symm_apply_apply]; exact eq_comm

theorem lit_iff (x : Fin k → Bool) (z : Fin nz → Bool) (y : Fin k → Bool) (e : (Fin k ⊕ Fin nz) × Bool) :
    asg x (fun i => !x i) z y (lit e).1 = (lit e).2 ↔ Sum.elim x z e.1 = e.2 := by
  obtain ⟨i | j, b⟩ := e <;> cases b <;> simp [lit, asg]

theorem commit_iff :
    (∃ Q : Finset (Bit k nz t), ∑ b ∈ Q, price b ≤ k ∧
      ∀ s, Q ⊆ s → ¬ (DNF.nf (T Φ)).C.Fails (DNF.menu (T Φ) s)) ↔
    ∃ x, ∀ z, True' Φ x z := by
  classical
  constructor
  · rintro ⟨Q, hQ, h⟩

    have h1 : ∀ b ∈ Q, ∃ x, b = bit x := by
      intro b hb
      by_contra hc
      have := Finset.single_le_sum (f := price) (fun _ _ => Nat.zero_le _) hb
      have e : price b = k + 1 := by unfold price; exact ite_eq_right hc
      omega
    have hcard : Q.card ≤ k := by
      refine le_trans (le_of_eq ?_) hQ
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl (fun b hb => by simp [price, h1 b hb])

    have h2 : ∀ i : Fin k, bit (.inl i) ∈ Q ∨ bit (.inr i) ∈ Q := by
      intro i
      by_contra hc; push Not at hc
      set v : V k nz → Bool := asg (fun j => decide (j ≠ i)) (fun j => decide (j ≠ i)) (fun _ => false)
        (fun j => decide (j = i)) with hv
      refine h (DNF.enc (v ∘ eV.symm)) (fun b hb => ?_) ((fails_asg Φ v).2 ?_)
      · obtain ⟨x, rfl⟩ := h1 b hb
        rw [bit_mem]
        rcases x with j | j
        · have : j ≠ i := by rintro rfl; exact hc.1 hb
          simp [hv, asg, this]
        · have : j ≠ i := by rintro rfl; exact hc.2 hb
          simp [hv, asg, this]
      · rw [hv, psi_iff]
        rintro (⟨j, hj, h3⟩ | ⟨h3, _⟩)
        · have : j = i := by simpa using hj
          subst this; simp at h3
        · have := h3 i; simp at this

    have h3 : ∀ i : Fin k, ¬ (bit (.inl i) ∈ Q ∧ bit (.inr i) ∈ Q) := by
      rintro i ⟨hp, hq⟩
      choose f hf using fun i : Fin k => show ∃ x : Fin k ⊕ Fin k, (x = .inl i ∨ x = .inr i) ∧ bit x ∈ Q from by
        rcases h2 i with h | h
        · exact ⟨_, .inl rfl, h⟩
        · exact ⟨_, .inr rfl, h⟩
      have finj : Function.Injective f := by
        intro i j hij
        rcases (hf i).1 with a1 | a1 <;> rcases (hf j).1 with a2 | a2 <;> rw [a1, a2] at hij <;> simp at hij <;> exact hij
      have hsub : Finset.univ.image (fun i => bit (f i)) ⊆ Q := by
        intro b hb; obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hb; exact (hf j).2
      have hc : (Finset.univ.image (fun i => bit (nz := nz) (t := t) (f i))).card = k := by
        rw [Finset.card_image_of_injective _ (f := fun i => bit (f i)) (bit_inj.comp finj)]; simp
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact hcard)
      rw [← heq] at hp hq
      obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hp
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 hq
      have hj := bit_inj hj; have hj' := bit_inj hj'
      have e1 : j = i := by rcases (hf j).1 with a1 | a1 <;> rw [a1] at hj <;> first | (simp at hj; done) | (simp at hj; exact hj)
      have e2 : j' = i := by rcases (hf j').1 with a1 | a1 <;> rw [a1] at hj' <;> first | (simp at hj'; done) | (simp at hj'; exact hj')
      subst e1; subst e2; rw [hj] at hj'; simp at hj'
    refine ⟨fun i => decide (bit (.inl i) ∈ Q), fun z => ?_⟩
    set x : Fin k → Bool := fun i => decide (bit (.inl i) ∈ Q) with hx
    set v : V k nz → Bool := asg x (fun i => !x i) z (fun _ => false) with hv
    have h4 : Q ⊆ DNF.enc (v ∘ eV.symm) := by
      intro b hb
      obtain ⟨y, rfl⟩ := h1 b hb
      rw [bit_mem]
      rcases y with i | i
      · simp [hv, asg, hx, hb]
      · have : bit (.inl i) ∉ Q := fun hp => h3 i ⟨hp, hb⟩
        simp [hv, asg, hx, this]
    have h5 := h _ h4
    rw [fails_asg, not_not, hv, psi_iff] at h5
    rcases h5 with ⟨i, hi, _⟩ | ⟨_, ⟨i, hi, hi'⟩ | ⟨j, hj⟩⟩
    · simp at hi
    · rw [hi] at hi'; simp at hi'
    · exact ⟨j, fun e he => (lit_iff x z _ e).1 (hj e he)⟩
  · rintro ⟨x, hx⟩
    let g : Fin k → Fin k ⊕ Fin k := fun i => if x i then .inl i else .inr i
    have ginj : Function.Injective g := by
      intro i j hij
      simp only [g] at hij
      split at hij <;> split at hij <;> simp at hij <;> exact hij
    refine ⟨Finset.univ.image (fun i => bit (g i)), ?_, fun s hs hf => ?_⟩
    · rw [Finset.sum_image (fun i _ j _ h => ginj (bit_inj h))]
      simp [price]
    · obtain ⟨w, rfl, hw⟩ := (DNF.fails_iff (T Φ) s).1 hf
      set v : V k nz → Bool := w ∘ eV with hv
      have hwv : w = v ∘ eV.symm := by funext y; simp [hv]
      rw [hwv] at hf hs
      rw [fails_asg] at hf
      refine hf ?_
      have hvasg : v = asg (fun i => v (.inl (.inl i))) (fun i => v (.inl (.inr i))) (fun j => v (.inr (.inl j)))
          (fun i => v (.inr (.inr i))) := by
        funext y; rcases y with (i | i) | j | i <;> rfl
      have hg : ∀ i, v (.inl (g i)) = true := fun i =>
        (bit_mem v (g i)).1 (hs (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      rw [hvasg, psi_iff]
      have hor : ∀ i, v (.inl (.inl i)) = true ∨ v (.inl (.inr i)) = true := by
        intro i
        have := hg i
        simp only [g] at this
        split at this
        · exact .inl this
        · exact .inr this
      by_cases hy : ∃ i, v (.inr (.inr i)) = true
      · obtain ⟨i, hi⟩ := hy; exact .inl ⟨i, hi, hor i⟩
      · push Not at hy
        have hy' : ∀ i, v (.inr (.inr i)) = false := fun i => by simpa using hy i
        refine .inr ⟨hy', ?_⟩
        by_cases hd : ∃ i, v (.inl (.inl i)) = true ∧ v (.inl (.inr i)) = true
        · exact .inl hd
        · right
          push Not at hd
          have hpx : (fun i => v (.inl (.inl i))) = x := by
            funext i
            have h1 := hg i; simp only [g] at h1
            cases hxi : x i with
            | true => simpa [hxi] using h1
            | false =>
              have h2 : v (.inl (.inr i)) = true := by simpa [hxi] using h1
              cases h3 : v (.inl (.inl i)) with
              | false => rfl
              | true => exact absurd h2 (hd i h3)
          have hqx : (fun i => v (.inl (.inr i))) = fun i => !x i := by
            funext i
            have h1 := hg i; simp only [g] at h1
            have h4 : v (.inl (.inl i)) = x i := congrFun hpx i
            cases hxi : x i with
            | true =>
              rw [hxi] at h4
              have := hd i h4
              simpa using this
            | false => simpa [hxi] using h1
          obtain ⟨j, hj⟩ := hx (fun j => v (.inr (.inl j)))
          refine ⟨j, fun e he => ?_⟩
          rw [hpx, hqx]
          exact (lit_iff x _ _ e).2 (hj e he)

end Quant
end Lex.HardnessReduction
