import Lex.Axioms

namespace Lex.Hardness

structure Cmp (L : Type*) where
  wge : L → L → Prop
  sge : L → L → Prop
  floor : L → Prop
  wge_refl : ∀ a, wge a a
  wge_trans : ∀ a b c, wge a b → wge b c → wge a c
  sge_refl : ∀ a, sge a a
  sge_trans : ∀ a b c, sge a b → sge b c → sge a c

theorem exists_top {L : Type*} (r : L → L → Prop) (irr : ∀ a, ¬ r a a)
    (tr : ∀ a b c, r a b → r b c → r a c) (s : Finset L) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ b ∈ s, ¬ r m b := by
  classical
  revert hs
  refine Finset.induction_on s (by simp) ?_
  intro x s _ ih _
  by_cases h0 : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := ih h0
    by_cases hmx : r m x
    · refine ⟨x, Finset.mem_insert_self x s, ?_⟩
      intro b hb hxb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact irr _ hxb
      · exact hmax b hb (tr _ _ _ hmx hxb)
    · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
      intro b hb hmb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hmx hmb
      · exact hmax b hb hmb
  · have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 h0
    subst hs
    refine ⟨x, by simp, ?_⟩
    intro b hb hxb
    simp at hb
    subst hb
    exact irr _ hxb

namespace Cmp

variable {L : Type*} (C : Cmp L)

def beats (b a : L) : Prop := C.wge b a ∧ ¬ C.wge a b

def sup (b a : L) : Prop := C.sge b a ∧ ¬ C.sge a b

theorem beats_irrefl (a : L) : ¬ C.beats a a := fun h => h.2 h.1

theorem beats_trans {a b c : L} (h1 : C.beats c b) (h2 : C.beats b a) : C.beats c a :=
  ⟨C.wge_trans _ _ _ h1.1 h2.1, fun h => h2.2 (C.wge_trans _ _ _ h h1.1)⟩

theorem sup_irrefl (a : L) : ¬ C.sup a a := fun h => h.2 h.1

theorem sup_trans {a b c : L} (h1 : C.sup c b) (h2 : C.sup b a) : C.sup c a :=
  ⟨C.sge_trans _ _ _ h1.1 h2.1, fun h => h2.2 (C.sge_trans _ _ _ h h1.1)⟩

open Classical in

noncomputable def J (S : Finset L) : Finset L := S.filter (fun a => ∀ b ∈ S, ¬ C.beats b a)

theorem mem_J {S : Finset L} {a : L} : a ∈ C.J S ↔ a ∈ S ∧ ∀ b ∈ S, ¬ C.beats b a := by
  simp [J]

def Suff (S : Finset L) (a : L) : Prop := ∀ b ∈ C.J S, C.sup b a → C.wge a b

def tests (S : Finset L) : List (L → Prop) := [C.Suff S, fun _ => True, fun _ => True, C.floor]

noncomputable def Permitted (S : Finset L) : Set L := MinCascade.undom (C.tests S) (↑(C.J S) : Set L)

def Fails (S : Finset L) : Prop := ∃ a ∈ C.Permitted S, ¬ C.floor a

theorem J_nonempty {S : Finset L} (hS : S.Nonempty) : (C.J S).Nonempty := by
  obtain ⟨m, hm, hmax⟩ := exists_top (fun a b => C.beats b a) C.beats_irrefl
    (fun _ _ _ h1 h2 => C.beats_trans h2 h1) S hS
  exact ⟨m, C.mem_J.2 ⟨hm, hmax⟩⟩

theorem fails_iff {S : Finset L} (hS : S.Nonempty) :
    C.Fails S ↔ ¬ ∃ a ∈ C.J S, C.Suff S a ∧ C.floor a := by
  constructor
  · rintro ⟨a, ha, hfa⟩ ⟨j, hj, hsj, hfj⟩
    refine ha.2 j hj ⟨?_, C.floor, by simp [tests], hfj, hfa⟩
    intro P hP _
    simp only [tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hsj
    · trivial
    · trivial
    · exact hfj
  · intro hno
    obtain ⟨m, hm, hmax⟩ := exists_top (fun a b => C.sup b a) C.sup_irrefl
      (fun _ _ _ h1 h2 => C.sup_trans h2 h1) (C.J S) (C.J_nonempty hS)
    have hsm : C.Suff S m := fun b hb hbm => absurd hbm (hmax b hb)
    have hfm : ¬ C.floor m := fun hf => hno ⟨m, hm, hsm, hf⟩
    refine ⟨m, ⟨hm, ?_⟩, hfm⟩
    rintro b hb ⟨hall, P, hP, hPb, hPm⟩
    simp only [tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hPm hsm
    · exact hPm trivial
    · exact hPm trivial
    · exact hno ⟨b, hb, hall _ (by simp [tests]) hsm, hPb⟩

theorem no_excuse (hEq : ∀ a b, C.wge a b → C.wge b a → (C.floor a ↔ C.floor b)) {S : Finset L} {a b : L}
    (ha : a ∈ S) (hb : b ∈ C.J S) (hab : C.wge a b) (hfa : C.floor a) (hfb : ¬ C.floor b) : False := by
  by_cases hba : C.wge b a
  · exact hfb ((hEq a b hab hba).1 hfa)
  · exact (C.mem_J.1 hb).2 a ha ⟨hab, hba⟩

end Cmp

theorem cycle_consistent (n : ℕ) (p q : ℕ → Prop) (hp : ∀ k, p (k + (n + 1)) ↔ p k)
    (hq : ∀ k, q (k + (n + 1)) ↔ q k) (habs : ∀ k, p k ∨ q k) (hcyc : ∀ k, ¬ (p k ∧ q (k + 1))) :
    (∀ k, p k ∧ ¬ q k) ∨ (∀ k, ¬ p k ∧ q k) := by
  have per : ∀ k j, p (k + (n + 1) * j) ↔ p k := by
    intro k j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
  by_cases h : ∃ k, p k
  · obtain ⟨k0, hk0⟩ := h
    have up : ∀ j, p (k0 + j) := by
      intro j
      induction j with
      | zero => simpa using hk0
      | succ j ih => exact (habs _).resolve_right (fun hq' => hcyc _ ⟨ih, hq'⟩)
    have hall : ∀ k, p k := by
      intro k
      have hle : k0 ≤ k + (n + 1) * k0 :=
        Nat.le_add_left_of_le (Nat.le_mul_of_pos_left k0 (Nat.succ_pos n))
      have := up (k + (n + 1) * k0 - k0)
      rw [Nat.add_sub_of_le hle] at this
      exact (per k k0).1 this
    left
    intro k
    exact ⟨hall k, fun hqk => hcyc (k + n) ⟨hall _, (hq k).2 hqk⟩⟩
  · push Not at h
    right
    intro k
    exact ⟨h k, (habs k).resolve_left (h k)⟩

structure Gadget {L : Type*} (C : Cmp L) (τ β : Type*) where
  U : τ → L
  B : β → L
  X : β → L
  pos : τ → Finset β
  neg : τ → Finset β
  X_inj : Function.Injective X
  B_ne_X : ∀ l l', B l ≠ X l'
  U_ne_X : ∀ t l, U t ≠ X l
  U_ne_B : ∀ t l, U t ≠ B l

  XB : ∀ l, C.beats (X l) (B l)

  BJ : ∀ l c, C.beats c (B l) → c = X l

  UJ1 : ∀ t c, C.beats c (U t) → ∃ l ∈ neg t, c = X l

  UJ2 : ∀ t, ∀ l ∈ neg t, C.beats (X l) (U t)

  UT : ∀ t c, C.sup c (U t) → ∃ l ∈ pos t, c = B l

  OB : ∀ t, ∀ l ∈ pos t, C.sup (B l) (U t)

  OP : ∀ c l, C.floor c → (∀ t, c ≠ U t) → C.sup (B l) c

  eqFloor : ∀ a b, C.wge a b → C.wge b a → (C.floor a ↔ C.floor b)

  F : ∀ c, C.floor c ↔ ∀ l, c ≠ B l

  C0 : ∃ t, neg t = ∅

namespace Gadget

variable {L τ β : Type*} [Fintype L] {C : Cmp L} (G : Gadget C τ β)

open Classical in

noncomputable def menu (s : Finset β) : Finset L :=
  Finset.univ.filter (fun c => (∀ l, c ≠ G.X l) ∨ ∃ l ∈ s, c = G.X l)

def TermTrue (t : τ) (s : Finset β) : Prop := G.pos t ⊆ s ∧ ∀ l ∈ G.neg t, l ∉ s

theorem B_mem (s : Finset β) (l : β) : G.B l ∈ G.menu s := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (G.B_ne_X l)

theorem U_mem (s : Finset β) (t : τ) : G.U t ∈ G.menu s := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (G.U_ne_X t)

theorem X_mem {s : Finset β} {l : β} : G.X l ∈ G.menu s ↔ l ∈ s := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨l', hl', he⟩)
    · exact absurd rfl (h l)
    · rwa [G.X_inj he]
  · intro h; exact Or.inr ⟨l, h, rfl⟩

theorem B_J {s : Finset β} {l : β} (hl : l ∉ s) : G.B l ∈ C.J (G.menu s) := by
  refine C.mem_J.2 ⟨G.B_mem s l, fun c hc hb => ?_⟩
  have := G.BJ l c hb; subst this
  exact hl (G.X_mem.1 hc)

theorem B_not_J {s : Finset β} {l : β} (hl : l ∈ s) : G.B l ∉ C.J (G.menu s) := fun h =>
  (C.mem_J.1 h).2 _ (G.X_mem.2 hl) (G.XB l)

theorem U_J {s : Finset β} {t : τ} : G.U t ∈ C.J (G.menu s) ↔ ∀ l ∈ G.neg t, l ∉ s := by
  constructor
  · intro h l hl hs
    exact (C.mem_J.1 h).2 _ (G.X_mem.2 hs) (G.UJ2 t l hl)
  · intro h
    refine C.mem_J.2 ⟨G.U_mem s t, fun c hc hb => ?_⟩
    obtain ⟨l, hl, rfl⟩ := G.UJ1 t c hb
    exact h l hl (G.X_mem.1 hc)

theorem fails_iff_none (s : Finset β) : C.Fails (G.menu s) ↔ ∀ t, ¬ G.TermTrue t s := by
  obtain ⟨t0, ht0⟩ := G.C0
  rw [C.fails_iff ⟨_, G.U_mem s t0⟩]
  constructor
  · intro hno t ⟨hpos, hneg⟩
    refine hno ⟨G.U t, G.U_J.2 hneg, ?_, (G.F _).2 (G.U_ne_B t)⟩
    intro b hb hsup
    obtain ⟨l, hl, rfl⟩ := G.UT t b hsup
    exact absurd hb (G.B_not_J (hpos hl))
  · rintro hnone ⟨a, ha, hsa, hfa⟩
    have hma : a ∈ G.menu s := (C.mem_J.1 ha).1

    have key : ∀ l, l ∉ s → C.sup (G.B l) a → False := fun l hl hsup =>
      C.no_excuse G.eqFloor hma (G.B_J hl) (hsa _ (G.B_J hl) hsup) hfa
        (fun hf => (G.F _).1 hf l rfl)
    by_cases hU : ∃ t, a = G.U t
    · obtain ⟨t, rfl⟩ := hU
      have hneg := G.U_J.1 ha
      have : ¬ G.pos t ⊆ s := fun hp => hnone t ⟨hp, hneg⟩
      obtain ⟨l, hl, hls⟩ := Finset.not_subset.1 this
      exact key l hls (G.OB t l hl)
    · push Not at hU
      have : ¬ G.pos t0 ⊆ s := fun hp => hnone t0 ⟨hp, by simp [ht0]⟩
      obtain ⟨l, _, hls⟩ := Finset.not_subset.1 this
      exact key l hls (G.OP a l hfa hU)

end Gadget

namespace One

def w : Fin 23 → Fin 3 → ℕ :=
  ![![1, 1102712, 2734004],
    ![1, 1102920, 2668484],
    ![1, 1103128, 2559700],
    ![1, 1103336, 2407652],
    ![1, 1103544, 2212340],
    ![0, 1102921, 2669318],
    ![0, 1102923, 2668482],
    ![0, 1103129, 2560950],
    ![0, 1103131, 2559698],
    ![1, 1102920, 2669318],
    ![1, 1102922, 2668482],
    ![1, 1103128, 2560950],
    ![1, 1103130, 2559698],
    ![1, 1102816, 2701245],
    ![1, 1102920, 2646853],
    ![1, 1103024, 2570829],
    ![1, 1103128, 2473173],
    ![1, 1103024, 2614093],
    ![1, 1103128, 2538069],
    ![1, 1103232, 2440413],
    ![1, 1103232, 2483677],
    ![1, 1103336, 2386021],
    ![1, 1103440, 2309997]]

def l : Fin 23 → Fin 3 → ℕ :=
  ![![3302315, 2210002, 1102713],
    ![3302939, 2209170, 1102921],
    ![3303979, 2207922, 1103129],
    ![3307515, 2204800, 573513],
    ![3307515, 2205006, 551265],
    ![3302314, 2210001, 573512],
    ![3307515, 2205006, 551264],
    ![3307515, 2205006, 551264],
    ![3307515, 2204800, 573512],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505],
    ![3307515, 2205010, 1102505]]

theorem rows_monotone : ∀ a : Fin 23, w a 0 ≤ w a 1 ∧ w a 1 ≤ w a 2 ∧ l a 2 ≤ l a 1 ∧ l a 1 ≤ l a 0 := by
  decide +kernel

def wp (a : Fin 23) (k : Fin 3) : ℕ := ![w a 0, w a 0 + w a 1, w a 0 + w a 1 + w a 2] k

def lp (a : Fin 23) (k : Fin 3) : ℕ := ![l a 0, l a 0 + l a 1, l a 0 + l a 1 + l a 2] k

def wge (a b : Fin 23) : Prop := ∀ k, wp b k ≤ wp a k
def sge (a b : Fin 23) : Prop := ∀ k, lp a k ≤ lp b k
def floor (a : Fin 23) : Prop := 1 ≤ w a 0

instance : DecidableRel wge := fun a b => by unfold wge; infer_instance
instance : DecidableRel sge := fun a b => by unfold sge; infer_instance
instance : DecidablePred floor := fun a => by unfold floor; infer_instance

def C : Cmp (Fin 23) where
  wge := wge
  sge := sge
  floor := floor
  wge_refl _ _ := le_refl _
  wge_trans _ _ _ h1 h2 k := le_trans (h2 k) (h1 k)
  sge_refl _ _ := le_refl _
  sge_trans _ _ _ h1 h2 k := le_trans (h1 k) (h2 k)

def U (t : Fin 5) : Fin 23 := ⟨t.val, by omega⟩
def B (b : Fin 4) : Fin 23 := ⟨5 + b.val, by omega⟩
def X (b : Fin 4) : Fin 23 := ⟨9 + b.val, by omega⟩

def posM : Fin 5 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, false, false, false], ![false, false, false, false],
    ![true, false, false, true], ![false, true, true, false]]

def negM : Fin 5 → Fin 4 → Bool :=
  ![![false, false, false, false], ![true, true, false, false], ![false, false, true, true],
    ![false, false, false, false], ![false, false, false, false]]

def pos (t : Fin 5) : Finset (Fin 4) := Finset.univ.filter (fun b => posM t b = true)
def neg (t : Fin 5) : Finset (Fin 4) := Finset.univ.filter (fun b => negM t b = true)

theorem eq_floor (a b : Fin 23) (h1 : wge a b) (h2 : wge b a) : (floor a ↔ floor b) := by
  have e1 : w b 0 ≤ w a 0 := h1 0
  have e2 : w a 0 ≤ w b 0 := h2 0
  show 1 ≤ w a 0 ↔ 1 ≤ w b 0
  constructor <;> intro h <;> omega

def G : Gadget C (Fin 5) (Fin 4) where
  U := U
  B := B
  X := X
  pos := pos
  neg := neg
  X_inj := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  B_ne_X := by decide +kernel
  U_ne_X := by decide +kernel
  U_ne_B := by decide +kernel
  XB := by show ∀ b, wge (X b) (B b) ∧ ¬ wge (B b) (X b); decide +kernel
  BJ := by show ∀ b c, wge c (B b) ∧ ¬ wge (B b) c → c = X b; decide +kernel
  UJ1 := by show ∀ t c, wge c (U t) ∧ ¬ wge (U t) c → ∃ b ∈ neg t, c = X b; decide +kernel
  UJ2 := by show ∀ t, ∀ b ∈ neg t, wge (X b) (U t) ∧ ¬ wge (U t) (X b); decide +kernel
  UT := by show ∀ t c, sge c (U t) ∧ ¬ sge (U t) c → ∃ b ∈ pos t, c = B b; decide +kernel
  OB := by show ∀ t, ∀ b ∈ pos t, sge (B b) (U t) ∧ ¬ sge (U t) (B b); decide +kernel
  OP := by show ∀ c b, floor c → (∀ t, c ≠ U t) → sge (B b) c ∧ ¬ sge c (B b); decide +kernel
  eqFloor := eq_floor
  F := by show ∀ c, floor c ↔ ∀ b, c ≠ B b; decide +kernel
  C0 := ⟨0, by decide +kernel⟩

theorem fails_iff (s : Finset (Fin 4)) : C.Fails (G.menu s) ↔ s = {1, 3} := by
  rw [G.fails_iff_none]
  show (∀ t, ¬ (pos t ⊆ s ∧ ∀ b ∈ neg t, b ∉ s)) ↔ s = {1, 3}
  revert s
  decide +kernel

end One

structure Cover {L : Type*} (C : Cmp L) (V ε : Type*) where
  X : V → L
  U : ε → L
  B : L
  ends : ε → Finset V
  X_inj : Function.Injective X
  U_ne_X : ∀ e v, U e ≠ X v
  B_ne_X : ∀ v, B ≠ X v
  all : ∀ c, (∃ v, c = X v) ∨ (∃ e, c = U e) ∨ c = B
  XU : ∀ e, ∀ v ∈ ends e, C.beats (X v) (U e)
  UJ : ∀ e c, C.beats c (U e) → ∃ v ∈ ends e, c = X v
  BJ : ∀ c, ¬ C.beats c B
  sU : ∀ c e, ¬ C.sup c (U e)
  sX : ∀ v, C.sup B (X v)
  eqFloor : ∀ a b, C.wge a b → C.wge b a → (C.floor a ↔ C.floor b)
  fU : ∀ e, C.floor (U e)
  fX : ∀ v, C.floor (X v)
  fB : ¬ C.floor B

namespace Cover

variable {L V ε : Type*} [Fintype L] {C : Cmp L} (G : Cover C V ε)

open Classical in
noncomputable def menu (S : Finset V) : Finset L :=
  Finset.univ.filter (fun c => (∀ v, c ≠ G.X v) ∨ ∃ v ∈ S, c = G.X v)

theorem X_mem {S : Finset V} {v : V} : G.X v ∈ G.menu S ↔ v ∈ S := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨v', hv', he⟩)
    · exact absurd rfl (h v)
    · rwa [G.X_inj he]
  · intro h; exact Or.inr ⟨v, h, rfl⟩

theorem B_mem (S : Finset V) : G.B ∈ G.menu S := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl G.B_ne_X

theorem U_mem (S : Finset V) (e : ε) : G.U e ∈ G.menu S := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (G.U_ne_X e)

theorem fails_iff_cover (S : Finset V) : C.Fails (G.menu S) ↔ ∀ e, ∃ v ∈ G.ends e, v ∈ S := by
  rw [C.fails_iff ⟨_, G.B_mem S⟩]
  constructor
  · intro hno e
    by_contra hcov
    push Not at hcov
    refine hno ⟨G.U e, C.mem_J.2 ⟨G.U_mem S e, fun c hc hb => ?_⟩, fun b _ h => absurd h (G.sU b e), G.fU e⟩
    obtain ⟨v, hv, rfl⟩ := G.UJ e c hb
    exact hcov v hv (G.X_mem.1 hc)
  · rintro hcov ⟨a, ha, hsa, hfa⟩
    have hma : a ∈ G.menu S := (C.mem_J.1 ha).1
    rcases G.all a with ⟨v, rfl⟩ | ⟨e, rfl⟩ | rfl
    · have hBJ : G.B ∈ C.J (G.menu S) := C.mem_J.2 ⟨G.B_mem S, fun c _ => G.BJ c⟩
      exact C.no_excuse G.eqFloor hma hBJ (hsa _ hBJ (G.sX v)) hfa G.fB
    · obtain ⟨v, hv, hvS⟩ := hcov e
      exact (C.mem_J.1 ha).2 _ (G.X_mem.2 hvS) (G.XU e v hv)
    · exact G.fB hfa

end Cover

structure CommitCover {L : Type*} (C : Cmp L) (V ε : Type*) where
  X : V → L
  F : ε → L
  U0 : L
  ends : ε → Finset V
  X_inj : Function.Injective X
  F_ne_X : ∀ e v, F e ≠ X v
  U_ne_X : ∀ v, U0 ≠ X v
  all : ∀ c, (∃ v, c = X v) ∨ (∃ e, c = F e) ∨ c = U0
  XF : ∀ e, ∀ v ∈ ends e, C.beats (X v) (F e)
  FJ : ∀ e c, C.beats c (F e) → ∃ v ∈ ends e, c = X v
  UJ : ∀ c, ¬ C.beats c U0
  sU : ∀ c, C.sup c U0 → ∃ e, c = F e
  sFU : ∀ e, C.sup (F e) U0
  sFX : ∀ e v, C.sup (F e) (X v)
  eqFloor : ∀ a b, C.wge a b → C.wge b a → (C.floor a ↔ C.floor b)
  fF : ∀ e, ¬ C.floor (F e)
  fU : C.floor U0

namespace CommitCover

variable {L V ε : Type*} [Fintype L] {C : Cmp L} (G : CommitCover C V ε)

open Classical in
noncomputable def menu (S : Finset V) : Finset L :=
  Finset.univ.filter (fun c => (∀ v, c ≠ G.X v) ∨ ∃ v ∈ S, c = G.X v)

theorem X_mem {S : Finset V} {v : V} : G.X v ∈ G.menu S ↔ v ∈ S := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨v', hv', he⟩)
    · exact absurd rfl (h v)
    · rwa [G.X_inj he]
  · intro h; exact Or.inr ⟨v, h, rfl⟩

theorem U_mem (S : Finset V) : G.U0 ∈ G.menu S := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl G.U_ne_X

theorem F_mem (S : Finset V) (e : ε) : G.F e ∈ G.menu S := by
  simp only [menu, Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl (G.F_ne_X e)

theorem fails_iff (S : Finset V) : C.Fails (G.menu S) ↔ ∃ e, ∀ v ∈ G.ends e, v ∉ S := by
  rw [C.fails_iff ⟨_, G.U_mem S⟩]
  constructor
  · intro hno
    by_contra hcov
    push Not at hcov
    refine hno ⟨G.U0, C.mem_J.2 ⟨G.U_mem S, fun c _ => G.UJ c⟩, ?_, G.fU⟩
    intro b hb hsup
    obtain ⟨e, rfl⟩ := G.sU b hsup
    obtain ⟨v, hv, hvS⟩ := hcov e
    exact ((C.mem_J.1 hb).2 _ (G.X_mem.2 hvS) (G.XF e v hv)).elim
  · rintro ⟨e, he⟩ ⟨a, ha, hsa, hfa⟩
    have hma : a ∈ G.menu S := (C.mem_J.1 ha).1
    have hFJ : G.F e ∈ C.J (G.menu S) := by
      refine C.mem_J.2 ⟨G.F_mem S e, fun c hc hb => ?_⟩
      obtain ⟨v, hv, rfl⟩ := G.FJ e c hb
      exact he v hv (G.X_mem.1 hc)
    rcases G.all a with ⟨v, rfl⟩ | ⟨e', rfl⟩ | rfl
    · exact C.no_excuse G.eqFloor hma hFJ (hsa _ hFJ (G.sFX e v)) hfa (G.fF e)
    · exact G.fF e' hfa
    · exact C.no_excuse G.eqFloor hma hFJ (hsa _ hFJ (G.sFU e)) hfa (G.fF e)

theorem durable_iff (K : Finset V) : (∀ S, K ⊆ S → ¬ C.Fails (G.menu S)) ↔ ∀ e, ∃ v ∈ G.ends e, v ∈ K := by
  constructor
  · intro h e
    by_contra hc
    push Not at hc
    exact h K le_rfl ((G.fails_iff K).2 ⟨e, hc⟩)
  · intro hcov S hKS hf
    obtain ⟨e, he⟩ := (G.fails_iff S).1 hf
    obtain ⟨v, hv, hvK⟩ := hcov e
    exact he v hv (hKS hvK)

end CommitCover

namespace Tri

def ends (e : Fin 3) : Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}] e

def prefD : Fin 7 → Fin 7 → ℕ :=
  ![![1, 11, 32, 64, 105, 156, 217], ![1, 12, 33, 63, 104, 156, 217], ![1, 12, 33, 64, 105, 155, 216],
    ![1, 11, 32, 63, 104, 156, 217], ![1, 12, 33, 63, 104, 155, 216], ![1, 11, 32, 64, 105, 155, 216],
    ![0, 12, 33, 64, 105, 156, 218]]

def lossD : Fin 7 → ℕ := ![2, 2, 2, 0, 0, 0, 1]

def prefC : Fin 7 → Fin 7 → ℕ :=
  ![![1, 11, 32, 64, 105, 156, 217], ![1, 12, 33, 63, 104, 156, 217], ![1, 12, 33, 64, 105, 155, 216],
    ![0, 11, 32, 63, 104, 156, 217], ![0, 12, 33, 63, 104, 155, 216], ![0, 11, 32, 64, 105, 155, 216],
    ![1, 7, 28, 59, 100, 151, 218]]

def lossC : Fin 7 → ℕ := ![2, 2, 2, 0, 0, 0, 1]

def at7 (p : Fin 7 → Fin 7 → ℕ) (a : Fin 7) (j : ℕ) : ℕ := if h : j < 7 then p a ⟨j, h⟩ else 0

theorem rows_ascend : ∀ a : Fin 7, ∀ j < 6,
    at7 prefD a j ≤ at7 prefD a (j + 1) ∧ at7 prefC a j ≤ at7 prefC a (j + 1) ∧
    (j = 0 → at7 prefD a 0 ≤ at7 prefD a 1 - at7 prefD a 0 ∧ at7 prefC a 0 ≤ at7 prefC a 1 - at7 prefC a 0) ∧
    (j < 5 → at7 prefD a (j + 1) - at7 prefD a j ≤ at7 prefD a (j + 2) - at7 prefD a (j + 1) ∧
      at7 prefC a (j + 1) - at7 prefC a j ≤ at7 prefC a (j + 2) - at7 prefC a (j + 1)) := by
  decide +kernel

def mk (p : Fin 7 → Fin 7 → ℕ) (loss : Fin 7 → ℕ) : Cmp (Fin 7) where
  wge a b := ∀ k, p b k ≤ p a k
  sge a b := loss a ≤ loss b
  floor a := 1 ≤ p a 0
  wge_refl _ _ := le_refl _
  wge_trans _ _ _ h1 h2 k := le_trans (h2 k) (h1 k)
  sge_refl _ := le_refl _
  sge_trans _ _ _ h1 h2 := le_trans h1 h2

theorem mk_eq (p : Fin 7 → Fin 7 → ℕ) (loss : Fin 7 → ℕ) (a b : Fin 7) (h1 : (mk p loss).wge a b)
    (h2 : (mk p loss).wge b a) : ((mk p loss).floor a ↔ (mk p loss).floor b) := by
  have e : p a 0 = p b 0 := le_antisymm (h2 0) (h1 0)
  show 1 ≤ p a 0 ↔ 1 ≤ p b 0
  rw [e]

def CD : Cmp (Fin 7) := mk prefD lossD
def CC : Cmp (Fin 7) := mk prefC lossC

def X (v : Fin 3) : Fin 7 := ⟨v.val, by omega⟩
def E (e : Fin 3) : Fin 7 := ⟨3 + e.val, by omega⟩

def GD : Cover CD (Fin 3) (Fin 3) where
  X := X
  U := E
  B := 6
  ends := ends
  X_inj := fun a b h => by simpa [X, Fin.ext_iff] using h
  U_ne_X := by decide +kernel
  B_ne_X := by decide +kernel
  all := by decide +kernel
  XU := by show ∀ e, ∀ v ∈ ends e, (∀ k, prefD (E e) k ≤ prefD (X v) k) ∧ ¬ ∀ k, prefD (X v) k ≤ prefD (E e) k
           decide +kernel
  UJ := by show ∀ e c, (∀ k, prefD (E e) k ≤ prefD c k) ∧ ¬ (∀ k, prefD c k ≤ prefD (E e) k) → ∃ v ∈ ends e, c = X v
           decide +kernel
  BJ := by show ∀ c, ¬ ((∀ k, prefD 6 k ≤ prefD c k) ∧ ¬ ∀ k, prefD c k ≤ prefD 6 k); decide +kernel
  sU := by show ∀ c e, ¬ (lossD c ≤ lossD (E e) ∧ ¬ lossD (E e) ≤ lossD c); decide +kernel
  sX := by show ∀ v, lossD 6 ≤ lossD (X v) ∧ ¬ lossD (X v) ≤ lossD 6; decide +kernel
  eqFloor := mk_eq prefD lossD
  fU := by show ∀ e, 1 ≤ prefD (E e) 0; decide +kernel
  fX := by show ∀ v, 1 ≤ prefD (X v) 0; decide +kernel
  fB := by show ¬ 1 ≤ prefD 6 0; decide

theorem fails_iff (S : Finset (Fin 3)) : CD.Fails (GD.menu S) ↔ 2 ≤ S.card := by
  rw [GD.fails_iff_cover]
  show (∀ e, ∃ v ∈ ends e, v ∈ S) ↔ 2 ≤ S.card
  revert S
  decide +kernel

def GC : CommitCover CC (Fin 3) (Fin 3) where
  X := X
  F := E
  U0 := 6
  ends := ends
  X_inj := fun a b h => by simpa [X, Fin.ext_iff] using h
  F_ne_X := by decide +kernel
  U_ne_X := by decide +kernel
  all := by decide +kernel
  XF := by show ∀ e, ∀ v ∈ ends e, (∀ k, prefC (E e) k ≤ prefC (X v) k) ∧ ¬ ∀ k, prefC (X v) k ≤ prefC (E e) k
           decide +kernel
  FJ := by show ∀ e c, (∀ k, prefC (E e) k ≤ prefC c k) ∧ ¬ (∀ k, prefC c k ≤ prefC (E e) k) → ∃ v ∈ ends e, c = X v
           decide +kernel
  UJ := by show ∀ c, ¬ ((∀ k, prefC 6 k ≤ prefC c k) ∧ ¬ ∀ k, prefC c k ≤ prefC 6 k); decide +kernel
  sU := by show ∀ c, lossC c ≤ lossC 6 ∧ ¬ lossC 6 ≤ lossC c → ∃ e, c = E e; decide +kernel
  sFU := by show ∀ e, lossC (E e) ≤ lossC 6 ∧ ¬ lossC 6 ≤ lossC (E e); decide +kernel
  sFX := by show ∀ e v, lossC (E e) ≤ lossC (X v) ∧ ¬ lossC (X v) ≤ lossC (E e); decide +kernel
  eqFloor := mk_eq prefC lossC
  fF := by show ∀ e, ¬ 1 ≤ prefC (E e) 0; decide +kernel
  fU := by show 1 ≤ prefC 6 0; decide

theorem durable_iff (K : Finset (Fin 3)) : (∀ S, K ⊆ S → ¬ CC.Fails (GC.menu S)) ↔ 2 ≤ K.card := by
  rw [GC.durable_iff]
  show (∀ e, ∃ v ∈ ends e, v ∈ K) ↔ 2 ≤ K.card
  revert K
  decide +kernel

end Tri

end Lex.Hardness
