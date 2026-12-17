import Mathlib

namespace Lex.Capacity

inductive Res (R P : Type) where
  | done : R → Res R P
  | pend : P → Res R P
  | fail : Res R P
  deriving DecidableEq

structure Arena (R P A : Type) where
  start : R → P
  menu : P → List A
  out : P → A → List (Res R P)

variable {R P A : Type}

def Sub {X : Type} (K K' : X → Bool) : Prop := ∀ x, K x = true → K' x = true

theorem Sub.refl {X : Type} (K : X → Bool) : Sub K K := fun _ h => h

theorem Sub.trans {X : Type} {K K' K'' : X → Bool} (h : Sub K K') (h' : Sub K' K'') : Sub K K'' :=
  fun x hx => h' x (h x hx)

def okRes (K : R → Bool) (W : P → Bool) : Res R P → Bool
  | .done r => K r
  | .pend p => W p
  | .fail => false

def good (G : Arena R P A) (K : R → Bool) (W : P → Bool) (n : P) (a : A) : Bool :=
  (G.out n a).all (okRes K W)

def B (G : Arena R P A) (disc : Bool) (K : R → Bool) : ℕ → P → Bool
  | 0, _ => false
  | i + 1, n =>
    if disc then (!(G.menu n).isEmpty) && (G.menu n).all (good G K (B G disc K i) n)
    else (G.menu n).any (good G K (B G disc K i) n)

theorem B_dir (G : Arena R P A) (K : R → Bool) (i : ℕ) (n : P) :
    B G false K (i + 1) n = (G.menu n).any (good G K (B G false K i) n) := rfl

theorem B_disc (G : Arena R P A) (K : R → Bool) (i : ℕ) (n : P) :
    B G true K (i + 1) n = ((!(G.menu n).isEmpty) && (G.menu n).all (good G K (B G true K i) n)) := rfl

theorem okRes_mono {K K' : R → Bool} {W W' : P → Bool} (hK : Sub K K') (hW : Sub W W') :
    ∀ o : Res R P, okRes K W o = true → okRes K' W' o = true
  | .done r, h => hK r h
  | .pend p, h => hW p h
  | .fail, h => by simp [okRes] at h

theorem good_mono (G : Arena R P A) {K K' : R → Bool} {W W' : P → Bool} (hK : Sub K K') (hW : Sub W W')
    {n : P} {a : A} (h : good G K W n a = true) : good G K' W' n a = true := by
  simp only [good, List.all_eq_true] at h ⊢
  exact fun o ho => okRes_mono hK hW o (h o ho)

theorem B_step (G : Arena R P A) (disc : Bool) {K K' : R → Bool} {W W' : P → Bool} (hK : Sub K K')
    (hW : Sub W W') (n : P)
    (h : (if disc then (!(G.menu n).isEmpty) && (G.menu n).all (good G K W n)
      else (G.menu n).any (good G K W n)) = true) :
    (if disc then (!(G.menu n).isEmpty) && (G.menu n).all (good G K' W' n)
      else (G.menu n).any (good G K' W' n)) = true := by
  cases disc
  · simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h ⊢
    obtain ⟨a, ha, hg⟩ := h
    exact ⟨a, ha, good_mono G hK hW hg⟩
  · simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨h.1, fun a ha => good_mono G hK hW (h.2 a ha)⟩

theorem B_monoK (G : Arena R P A) (disc : Bool) {K K' : R → Bool} (hK : Sub K K') :
    ∀ i, Sub (B G disc K i) (B G disc K' i)
  | 0 => fun _ h => by simp [B] at h
  | i + 1 => fun n h => B_step G disc hK (B_monoK G disc hK i) n h

theorem B_succ (G : Arena R P A) (disc : Bool) (K : R → Bool) : ∀ i, Sub (B G disc K i) (B G disc K (i + 1))
  | 0 => fun _ h => by simp [B] at h
  | i + 1 => fun n h => B_step G disc (Sub.refl K) (B_succ G disc K i) n h

theorem B_mono_i (G : Arena R P A) (disc : Bool) (K : R → Bool) {i j : ℕ} (hij : i ≤ j) :
    Sub (B G disc K i) (B G disc K j) := by
  induction hij with
  | refl => exact Sub.refl _
  | step _ ih => exact Sub.trans ih (B_succ G disc K _)

theorem B_disc_sub (G : Arena R P A) (K : R → Bool) : ∀ i, Sub (B G true K i) (B G false K i)
  | 0 => fun _ h => by simp [B] at h
  | i + 1 => fun n h => by
    rw [B_disc] at h
    rw [B_dir]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    obtain ⟨hne, hall⟩ := h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.any_eq_true.mpr ⟨a, ha, good_mono G (Sub.refl K) (B_disc_sub G K i) (hall a ha)⟩

def Phi (G : Arena R P A) (disc : Bool) (D : ℕ) (K : R → Bool) : R → Bool := fun r => B G disc K D (G.start r)

theorem Phi_mono (G : Arena R P A) (disc : Bool) (D : ℕ) {K K' : R → Bool} (h : Sub K K') :
    Sub (Phi G disc D K) (Phi G disc D K') := fun r hr => B_monoK G disc h D (G.start r) hr

def Kj (G : Arena R P A) (disc : Bool) (D : ℕ) : ℕ → R → Bool
  | 0 => fun _ => true
  | j + 1 => Phi G disc D (Kj G disc D j)

theorem Kj_succ (G : Arena R P A) (disc : Bool) (D j : ℕ) : Kj G disc D (j + 1) = Phi G disc D (Kj G disc D j) :=
  rfl

theorem Kj_succ_sub (G : Arena R P A) (disc : Bool) (D : ℕ) : ∀ j, Sub (Kj G disc D (j + 1)) (Kj G disc D j)
  | 0 => fun _ _ => rfl
  | j + 1 => Phi_mono G disc D (Kj_succ_sub G disc D j)

theorem Kj_anti (G : Arena R P A) (disc : Bool) (D : ℕ) {i j : ℕ} (hij : i ≤ j) :
    Sub (Kj G disc D j) (Kj G disc D i) := by
  induction hij with
  | refl => exact Sub.refl _
  | step _ ih => exact Sub.trans (Kj_succ_sub G disc D _) ih

theorem Kj_stable (G : Arena R P A) (disc : Bool) (D : ℕ) {j : ℕ} (h : Kj G disc D (j + 1) = Kj G disc D j) :
    ∀ k, Kj G disc D (j + k) = Kj G disc D j
  | 0 => rfl
  | k + 1 => by
    show Phi G disc D (Kj G disc D (j + k)) = _
    rw [Kj_stable G disc D h k, ← Kj_succ, h]

theorem Kj_stable_ge (G : Arena R P A) (disc : Bool) (D : ℕ) {j : ℕ} (h : Kj G disc D (j + 1) = Kj G disc D j)
    {m : ℕ} (hm : j ≤ m) : Kj G disc D m = Kj G disc D j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact Kj_stable G disc D h k

section Finite

variable [Fintype R]

noncomputable def cnt (G : Arena R P A) (disc : Bool) (D j : ℕ) : ℕ :=
  (Finset.univ.filter fun r => Kj G disc D j r = true).card

theorem cnt_lt (G : Arena R P A) (disc : Bool) (D j : ℕ) (h : Kj G disc D (j + 1) ≠ Kj G disc D j) :
    cnt G disc D (j + 1) < cnt G disc D j := by
  unfold cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun r hr => ?_, fun he => h ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact Kj_succ_sub G disc D j r hr
  · funext r
    have := congrArg (fun s : Finset R => r ∈ s) he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases h1 : Kj G disc D (j + 1) r <;> cases h2 : Kj G disc D j r <;> simp_all

theorem exists_stable (G : Arena R P A) (disc : Bool) (D : ℕ) :
    ∃ j ≤ Fintype.card R, Kj G disc D (j + 1) = Kj G disc D j := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have key : ∀ j ≤ Fintype.card R + 1, cnt G disc D j + j ≤ Fintype.card R := by
    intro j
    induction j with
    | zero => intro _; simp only [cnt, add_zero]; exact (Finset.card_filter_le _ _).trans Finset.card_univ.le
    | succ j ih =>
      intro hj
      have := cnt_lt G disc D j (hc j (by omega))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

def Kstar (G : Arena R P A) (disc : Bool) (D : ℕ) : R → Bool := Kj G disc D (Fintype.card R)

theorem Kj_eventually (G : Arena R P A) (disc : Bool) (D : ℕ) {m : ℕ} (hm : Fintype.card R ≤ m) :
    Kj G disc D m = Kstar G disc D := by
  obtain ⟨j, hj, hs⟩ := exists_stable G disc D
  rw [Kstar, Kj_stable_ge G disc D hs (le_trans hj hm), Kj_stable_ge G disc D hs hj]

theorem Kstar_fixed (G : Arena R P A) (disc : Bool) (D : ℕ) : Phi G disc D (Kstar G disc D) = Kstar G disc D := by
  rw [Kstar, ← Kj_succ]; exact Kj_eventually G disc D (Nat.le_succ _)

theorem mem_Kstar_iff (G : Arena R P A) (disc : Bool) (D : ℕ) (r : R) :
    Kstar G disc D r = true ↔ ∀ j, Kj G disc D j r = true := by
  constructor
  · intro h j
    rcases le_total j (Fintype.card R) with hj | hj
    · exact Kj_anti G disc D hj r h
    · rw [Kj_eventually G disc D hj]; exact h
  · intro h; exact h _

theorem Kstar_greatest (G : Arena R P A) (disc : Bool) (D : ℕ) {K : R → Bool} (hK : Sub K (Phi G disc D K)) :
    Sub K (Kstar G disc D) := by
  have : ∀ j, Sub K (Kj G disc D j) := by
    intro j
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih => exact Sub.trans hK (Phi_mono G disc D ih)
  exact this _

theorem mem_Kstar_iff_post (G : Arena R P A) (disc : Bool) (D : ℕ) (r : R) :
    Kstar G disc D r = true ↔ ∃ K : R → Bool, Sub K (Phi G disc D K) ∧ K r = true := by
  constructor
  · intro h
    refine ⟨Kstar G disc D, ?_, h⟩
    rw [Kstar_fixed]; exact Sub.refl _
  · rintro ⟨K, hK, hr⟩; exact Kstar_greatest G disc D hK r hr

theorem Kstar_disc_sub (G : Arena R P A) (D : ℕ) : Sub (Kstar G true D) (Kstar G false D) := by
  apply Kstar_greatest
  intro r hr
  have h := hr
  rw [← Kstar_fixed G true D] at h
  exact B_disc_sub G _ D _ h

theorem Kstar_mono_D (G : Arena R P A) (disc : Bool) {D D' : ℕ} (h : D ≤ D') :
    Sub (Kstar G disc D) (Kstar G disc D') := by
  apply Kstar_greatest
  intro r hr
  have h1 := hr
  rw [← Kstar_fixed G disc D] at h1
  exact B_mono_i G disc _ h _ h1

end Finite

theorem no_completion (G : Arena R P A) (disc : Bool) (hnd : ∀ n a r, Res.done r ∉ G.out n a)
    (hne : ∀ n a, G.out n a ≠ []) (K : R → Bool) : ∀ i n, B G disc K i n = false
  | 0, _ => rfl
  | i + 1, n => by
    have hg : ∀ a, good G K (B G disc K i) n a = false := by
      intro a
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (hne n a)
      simp only [good, List.all_eq_false]
      refine ⟨o, ho, ?_⟩
      cases o with
      | done r => exact absurd ho (hnd n a r)
      | pend p => simp [okRes, no_completion G disc hnd hne K i p]
      | fail => simp [okRes]
    cases disc
    · rw [B_dir]; simp [List.any_eq_false, hg]
    · rw [B_disc]
      cases hm : G.menu n with
      | nil => simp
      | cons a l => simp [hg a]

theorem Kstar_no_completion [Fintype R] (G : Arena R P A) (disc : Bool) (D : ℕ)
    (hnd : ∀ n a r, Res.done r ∉ G.out n a) (hne : ∀ n a, G.out n a ≠ []) (r : R) :
    Kstar G disc D r = false := by
  cases h : Kstar G disc D r
  · rfl
  · have := (mem_Kstar_iff G disc D r).1 h 1
    simp [Kj, Phi, no_completion G disc hnd hne] at this

theorem self_loop (G : Arena R P A) (disc : Bool) (K : R → Bool) {n : P}
    (hloop : ∀ a ∈ G.menu n, Res.pend n ∈ G.out n a) : ∀ i, B G disc K i n = false
  | 0 => rfl
  | i + 1 => by
    have hg : ∀ a ∈ G.menu n, good G K (B G disc K i) n a = false := by
      intro a ha
      simp only [good, List.all_eq_false]
      exact ⟨_, hloop a ha, by simp [okRes, self_loop G disc K hloop i]⟩
    cases disc
    · rw [B_dir]
      simp only [List.any_eq_false]
      intro a ha h
      rw [hg a ha] at h
      exact Bool.false_ne_true h
    · rw [B_disc]
      cases hm : G.menu n with
      | nil => simp
      | cons a l =>
        have h1 : a ∈ G.menu n := by rw [hm]; simp
        simp [hg a h1]

def retain (G : Arena R P A) (K : R → Bool) (n : P) (t : ℕ) : List A :=
  (G.menu n).filter (good G K (B G false K t) n)

def BM (G : Arena R P A) (M : P → ℕ → List A) (K : R → Bool) : ℕ → P → Bool
  | 0, _ => false
  | i + 1, n => (!(M n i).isEmpty) && (M n i).all (good G K (BM G M K i) n)

theorem retain_works (G : Arena R P A) (K : R → Bool) : ∀ i n, B G false K i n = true → BM G (retain G K) K i n = true
  | 0, _, h => by simp [B] at h
  | i + 1, n, h => by
    rw [B_dir, List.any_eq_true] at h
    obtain ⟨a, ha, hg⟩ := h
    simp only [BM, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    refine ⟨?_, fun b hb => ?_⟩
    · intro he
      have : a ∈ retain G K n i := List.mem_filter.2 ⟨ha, hg⟩
      rw [he] at this; simp at this
    · have hb' := (List.mem_filter.1 hb).2
      exact good_mono G (Sub.refl K) (fun m hm => retain_works G K i m hm) hb'

theorem BM_sub_B (G : Arena R P A) {M : P → ℕ → List A} (hM : ∀ n t a, a ∈ M n t → a ∈ G.menu n) (K : R → Bool) :
    ∀ i, Sub (BM G M K i) (B G false K i)
  | 0 => fun _ h => by simp [BM] at h
  | i + 1 => fun n h => by
    simp only [BM, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    obtain ⟨hne, hall⟩ := h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    rw [B_dir, List.any_eq_true]
    exact ⟨a, hM n i a ha, good_mono G (Sub.refl K) (BM_sub_B G hM K i) (hall a ha)⟩

section Finite2

variable [Fintype R]

theorem retain_serves (G : Arena R P A) (D : ℕ) (r : R) (hr : Kstar G false D r = true) :
    BM G (retain G (Kstar G false D)) (Kstar G false D) D (G.start r) = true := by
  have h := hr
  rw [← Kstar_fixed G false D] at h
  exact retain_works G _ D _ h

theorem retain_maximal (G : Arena R P A) (D : ℕ) {M : P → ℕ → List A} (hM : ∀ n t a, a ∈ M n t → a ∈ G.menu n)
    {K' : R → Bool} (hK' : ∀ r, K' r = true → BM G M K' D (G.start r) = true) {i : ℕ} {n : P}
    (hn : BM G M K' (i + 1) n = true) {a : A} (ha : a ∈ M n i) : a ∈ retain G (Kstar G false D) n i := by
  have hKs : Sub K' (Kstar G false D) :=
    Kstar_greatest G false D (fun r hr => BM_sub_B G hM K' D _ (hK' r hr))
  simp only [BM, Bool.and_eq_true, List.all_eq_true] at hn
  refine List.mem_filter.2 ⟨hM n i a ha, ?_⟩
  exact good_mono G hKs (Sub.trans (BM_sub_B G hM K' i) (B_monoK G false hKs i)) (hn.2 a ha)

theorem rule_iff (G : Arena R P A) (D : ℕ) (r : R) :
    (∃ (M : P → ℕ → List A) (K' : R → Bool), (∀ n t a, a ∈ M n t → a ∈ G.menu n) ∧
      (∀ s, K' s = true → BM G M K' D (G.start s) = true) ∧ K' r = true) ↔ Kstar G false D r = true := by
  constructor
  · rintro ⟨M, K', hM, hK', hr⟩
    exact Kstar_greatest G false D (fun s hs => BM_sub_B G hM K' D _ (hK' s hs)) r hr
  · intro hr
    refine ⟨retain G (Kstar G false D), Kstar G false D, fun n t a ha => (List.mem_filter.1 ha).1,
      fun s hs => retain_serves G D s hs, hr⟩

end Finite2

section Cert

variable [DecidableEq R]

def ofList (L : List R) : R → Bool := fun r => decide (r ∈ L)

def stepOK (G : Arena R P A) (disc : Bool) (D : ℕ) (allR : List R) (L L' : List R) : Bool :=
  allR.all fun r => Phi G disc D (ofList L) r == decide (r ∈ L')

def chainOK (G : Arena R P A) (disc : Bool) (D : ℕ) (allR : List R) : List R → List (List R) → Bool
  | L, [] => stepOK G disc D allR L L
  | L, L' :: rest => stepOK G disc D allR L L' && chainOK G disc D allR L' rest

theorem step_spec (G : Arena R P A) (disc : Bool) (D : ℕ) {allR : List R} (hall : ∀ r, r ∈ allR) {L L' : List R}
    (h : stepOK G disc D allR L L' = true) : Phi G disc D (ofList L) = ofList L' := by
  funext r
  have := List.all_eq_true.1 h r (hall r)
  simpa [ofList] using this

theorem Kj_step (G : Arena R P A) (disc : Bool) (D : ℕ) {allR : List R} (hall : ∀ r, r ∈ allR) {j : ℕ}
    {L L' : List R} (hj : Kj G disc D j = ofList L) (h : stepOK G disc D allR L L' = true) :
    Kj G disc D (j + 1) = ofList L' := by
  rw [Kj_succ, hj, step_spec G disc D hall h]

theorem Kj_zero (G : Arena R P A) (disc : Bool) (D : ℕ) {allR : List R} (hall : ∀ r, r ∈ allR) :
    Kj G disc D 0 = ofList allR := by
  funext r; simp [Kj, ofList, hall r]

theorem Kstar_of_chain [Fintype R] (G : Arena R P A) (disc : Bool) (D : ℕ) {allR : List R}
    (hall : ∀ r, r ∈ allR) : ∀ (Ls : List (List R)) (L : List R) (j : ℕ), Kj G disc D j = ofList L →
      chainOK G disc D allR L Ls = true → Kstar G disc D = ofList (Ls.getLastD L)
  | [], L, j, hj, h => by
    have hs : Kj G disc D (j + 1) = Kj G disc D j := by rw [Kj_step G disc D hall hj h, hj]
    rw [List.getLastD_nil, ← hj, Kstar]
    rcases le_total j (Fintype.card R) with hle | hle
    · exact Kj_stable_ge G disc D hs hle
    · exact (Kj_eventually G disc D hle).symm
  | L' :: rest, L, j, hj, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    rw [List.getLastD_cons]
    exact Kstar_of_chain G disc D hall rest L' (j + 1) (Kj_step G disc D hall hj h.1) h.2

theorem Kstar_cert [Fintype R] (G : Arena R P A) (disc : Bool) (D : ℕ) {allR : List R} (hall : ∀ r, r ∈ allR)
    (Ls : List (List R)) (h : chainOK G disc D allR allR Ls = true) : Kstar G disc D = ofList (Ls.getLastD allR) :=
  Kstar_of_chain G disc D hall Ls allR 0 (Kj_zero G disc D hall) h

end Cert

inductive Off | A | B | C | X | Y | Z
  deriving DecidableEq

inductive Edge | AX | AY | AZ | BX | CY | BY | BZ | CX | CZ
  deriving DecidableEq

open Edge

def Edge.l : Edge → Off
  | AX | AY | AZ => Off.A
  | BX | BY | BZ => Off.B
  | CY | CX | CZ => Off.C

def Edge.r : Edge → Off
  | AX | BX | CX => Off.X
  | AY | CY | BY => Off.Y
  | AZ | BZ | CZ => Off.Z

inductive Dis | e | b | c | z | cz
  deriving DecidableEq

def Dis.mem : Dis → Off → Bool
  | .b, Off.B => true
  | .c, Off.C => true
  | .z, Off.Z => true
  | .cz, Off.C => true
  | .cz, Off.Z => true
  | _, _ => false

def Dis.add : Dis → Off → Option Dis
  | .e, Off.B => some .b
  | .e, Off.C => some .c
  | .e, Off.Z => some .z
  | .c, Off.Z => some .cz
  | .z, Off.C => some .cz
  | _, _ => none

def allE : List Edge := [AX, AY, AZ, BX, CY, BY, BZ, CX, CZ]

instance : Fintype Edge :=
  ⟨⟨(allE : Multiset Edge), Multiset.coe_nodup.2 (by decide)⟩, fun x => by cases x <;> simp [allE]⟩

def inNet (bY bZ cX cZ : Bool) : Edge → Bool
  | BY => bY
  | BZ => bZ
  | CX => cX
  | CZ => cZ
  | _ => true

def busy (h : Option Edge) (o : Off) : Bool :=
  match h with
  | none => false
  | some x => decide (x.l = o) || decide (x.r = o)

def active (net : Edge → Bool) (h : Option Edge) (S : Dis) (x : Edge) : Bool :=
  net x && !busy h x.l && !busy h x.r && !S.mem x.l && !S.mem x.r

def outs (h : Option Edge) (S : Dis) (x : Edge) : List (Res (Option Edge) (Option Edge × Dis)) :=
  .done (some x) ::
    ((match S.add x.l with | some S' => [.pend (h, S')] | none => []) ++
     (match S.add x.r with | some S' => [.pend (h, S')] | none => []))

def Net (bY bZ cX cZ : Bool) : Arena (Option Edge) (Option Edge × Dis) Edge where
  start r := (r, .e)
  menu n := allE.filter (active (inNet bY bZ cX cZ) n.1 n.2)
  out n x := outs n.1 n.2 x

def allR : List (Option Edge) := none :: allE.map some

theorem hallR : ∀ r, r ∈ allR := by
  intro r; cases r with
  | none => simp [allR]
  | some x => cases x <;> simp [allR, allE]

abbrev Base := Net false false false false

theorem base_dir_two : Kj Base false 3 2 none = true := by
  have h1 := Kj_step Base false 3 hallR (Kj_zero Base false 3 hallR)
    (L' := [none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]) (by decide)
  rw [Kj_step Base false 3 hallR h1 (L' := [none, some AZ, some CY]) (by decide)]
  decide

theorem base_dir_three : Kj Base false 3 3 none = false := by
  have h1 := Kj_step Base false 3 hallR (Kj_zero Base false 3 hallR)
    (L' := [none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]) (by decide)
  have h2 := Kj_step Base false 3 hallR h1 (L' := [none, some AZ, some CY]) (by decide)
  rw [Kj_step Base false 3 hallR h2 (L' := []) (by decide)]
  decide

theorem base_disc_one_two : Kj Base true 3 1 none = true ∧ Kj Base true 3 2 none = false := by
  have h1 := Kj_step Base true 3 hallR (Kj_zero Base true 3 hallR)
    (L' := [none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]) (by decide)
  refine ⟨by rw [h1]; decide, ?_⟩
  rw [Kj_step Base true 3 hallR h1 (L' := [some AZ]) (by decide)]
  decide

def Known (Fs : List Dis) : Arena (Option Edge) (Option Edge × Option Dis) (Option Edge) where
  start r := (r, none)
  menu n := match n.2 with
    | none => [none]
    | some F => (allE.filter (active (inNet false false false false) n.1 F)).map some
  out n a := match n.2, a with
    | none, _ => Fs.map fun F => .pend (n.1, some F)
    | some _, some x => [.done (some x)]
    | some _, none => [.fail]

def allOut : List Dis := [.e, .b, .c, .z, .cz]

theorem known_two : Kj (Known allOut) false 2 2 none = true := by
  have h1 := Kj_step (Known allOut) false 2 hallR (Kj_zero (Known allOut) false 2 hallR)
    (L' := [none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]) (by decide)
  rw [Kj_step (Known allOut) false 2 hallR h1 (L' := [none, some AZ, some CY]) (by decide)]
  decide

theorem known_three : Kj (Known allOut) false 2 3 none = false := by
  have h1 := Kj_step (Known allOut) false 2 hallR (Kj_zero (Known allOut) false 2 hallR)
    (L' := [none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]) (by decide)
  have h2 := Kj_step (Known allOut) false 2 hallR h1 (L' := [none, some AZ, some CY]) (by decide)
  rw [Kj_step (Known allOut) false 2 hallR h2 (L' := []) (by decide)]
  decide

theorem fixed_B : Kstar (Known [.b]) false 2 none = true := by
  rw [Kstar_cert (Known [.b]) false 2 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem fixed_CZ : Kstar (Known [.cz]) false 2 none = true := by
  rw [Kstar_cert (Known [.cz]) false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ],
     [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

def planBY0 : Option Edge × Dis → List Edge
  | (none, .e) => [AX]
  | (some BY, .e) => [AX]
  | (some CY, .e) => [AX]
  | (some AX, .e) => [BY]
  | (some AX, .b) => [CY]
  | _ => []

def planBY (n : Option Edge × Dis) (_ : ℕ) : List Edge := planBY0 n

def KBY : Option Edge → Bool := ofList [none, some AX, some BY, some CY]

theorem BY_plan :
    (∀ s, KBY s = true → BM (Net true false false false) planBY KBY 2 ((Net true false false false).start s) = true)
    ∧ (∀ n t a, a ∈ planBY n t → a ∈ (Net true false false false).menu n) := by
  refine ⟨?_, ?_⟩
  · intro s
    cases s with
    | none => decide
    | some x => cases x <;> decide
  · rintro ⟨h, S⟩ t a ha
    have key : ∀ x ∈ planBY0 (h, S), x ∈ (Net true false false false).menu (h, S) := by
      cases h with
      | none => cases S <;> decide
      | some x => cases x <;> cases S <;> decide
    exact key a ha

theorem BY_dir_two : Kstar (Net true false false false) false 2 none = true :=
  (rule_iff _ 2 none).1 ⟨planBY, KBY, BY_plan.2, BY_plan.1, by decide⟩

def KBY3L : List (Option Edge) := [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ]
def KBY3 : Option Edge → Bool := ofList KBY3L

theorem retain_BY_three :
    Kstar (Net true false false false) false 3 = KBY3 ∧
    retain (Net true false false false) KBY3 (none, .e) 2 = [AX, AZ, CY, BY] :=
  ⟨Kstar_cert _ false 3 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], KBY3L] (by decide), by decide⟩

theorem t_base_2_dir : Kstar (Net false false false false) false 2 none = false := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AZ, some CY], [], []] (by decide)]; decide

theorem t_base_2_disc : Kstar (Net false false false false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_base_3_dir : Kstar (Net false false false false) false 3 none = false := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AZ, some CY], [], []] (by decide)]; decide

theorem t_base_3_disc : Kstar (Net false false false false) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AZ], [], []] (by decide)]; decide

theorem t_BY_2_dir : Kstar (Net true false false false) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_2_disc : Kstar (Net true false false false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ], [some AX, some BY], [], []] (by decide)]; decide

theorem t_BY_3_dir : Kstar (Net true false false false) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_3_disc : Kstar (Net true false false false) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AX, some AZ, some CY, some BY], [some AX, some BY], [], []] (by decide)]; decide

theorem t_BZ_2_dir : Kstar (Net false true false false) false 2 none = false := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AZ, some CY], [], []] (by decide)]; decide

theorem t_BZ_2_disc : Kstar (Net false true false false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BZ_3_dir : Kstar (Net false true false false) false 3 none = false := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AZ, some CY], [], []] (by decide)]; decide

theorem t_BZ_3_disc : Kstar (Net false true false false) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AZ], [], []] (by decide)]; decide

theorem t_CX_2_dir : Kstar (Net false false true false) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_CX_2_disc : Kstar (Net false false true false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AY, some AZ, some CY, some BZ, some CX, some CZ], [some CX], [], []] (by decide)]; decide

theorem t_CX_3_dir : Kstar (Net false false true false) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_CX_3_disc : Kstar (Net false false true false) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AY, some AZ, some BX, some CX], [some AY, some CX], [], []] (by decide)]; decide

theorem t_CZ_2_dir : Kstar (Net false false false true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_CZ_2_disc : Kstar (Net false false false true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AY, some AZ, some CY, some BZ, some CX, some CZ], [some CX], [], []] (by decide)]; decide

theorem t_CZ_3_dir : Kstar (Net false false false true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_CZ_3_disc : Kstar (Net false false false true) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AY, some AZ, some BX, some CX], [some CX], [], []] (by decide)]; decide

theorem t_BY_BZ_2_dir : Kstar (Net true true false false) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_2_disc : Kstar (Net true true false false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BY_BZ_3_dir : Kstar (Net true true false false) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ], [none, some AX, some AZ, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_3_disc : Kstar (Net true true false false) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AX, some AZ, some CY, some BY], [some BY], [], []] (by decide)]; decide

theorem t_BY_CX_2_dir : Kstar (Net true false true false) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CX_2_disc : Kstar (Net true false true false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AX, some AY, some AZ, some CY, some BZ, some CX, some CZ], [some BZ], [], []] (by decide)]; decide

theorem t_BY_CX_3_dir : Kstar (Net true false true false) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CX_3_disc : Kstar (Net true false true false) true 3 none = true := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CZ_2_dir : Kstar (Net true false false true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CZ_2_disc : Kstar (Net true false false true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AY, some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BY_CZ_3_dir : Kstar (Net true false false true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CZ_3_disc : Kstar (Net true false false true) true 3 none = true := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CX_2_dir : Kstar (Net false true true false) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CX_2_disc : Kstar (Net false true true false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BZ_CX_3_dir : Kstar (Net false true true false) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CX_3_disc : Kstar (Net false true true false) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AY, some AZ, some BX, some CX], [], []] (by decide)]; decide

theorem t_BZ_CZ_2_dir : Kstar (Net false true false true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CZ_2_disc : Kstar (Net false true false true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BZ_CZ_3_dir : Kstar (Net false true false true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CZ_3_disc : Kstar (Net false true false true) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AY, some AZ, some BX, some CX], [], []] (by decide)]; decide

theorem t_CX_CZ_2_dir : Kstar (Net false false true true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_CX_CZ_2_disc : Kstar (Net false false true true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_CX_CZ_3_dir : Kstar (Net false false true true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_CX_CZ_3_disc : Kstar (Net false false true true) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AY, some AZ, some BX, some CX], [some CX], [], []] (by decide)]; decide

theorem t_BY_BZ_CX_2_dir : Kstar (Net true true true false) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CX_2_disc : Kstar (Net true true true false) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BY_BZ_CX_3_dir : Kstar (Net true true true false) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CX_3_disc : Kstar (Net true true true false) true 3 none = true := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CZ_2_dir : Kstar (Net true true false true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CZ_2_disc : Kstar (Net true true false true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BY_BZ_CZ_3_dir : Kstar (Net true true false true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CZ_3_disc : Kstar (Net true true false true) true 3 none = true := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CX_CZ_2_dir : Kstar (Net true false true true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CX_CZ_2_disc : Kstar (Net true false true true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BY_CX_CZ_3_dir : Kstar (Net true false true true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_CX_CZ_3_disc : Kstar (Net true false true true) true 3 none = true := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CX_CZ_2_dir : Kstar (Net false true true true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CX_CZ_2_disc : Kstar (Net false true true true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BZ_CX_CZ_3_dir : Kstar (Net false true true true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ], [none, some AY, some AZ, some BX, some CY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BZ_CX_CZ_3_disc : Kstar (Net false true true true) true 3 none = false := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ], [some AY, some AZ, some BX, some CX], [], []] (by decide)]; decide

theorem t_BY_BZ_CX_CZ_2_dir : Kstar (Net true true true true) false 2 none = true := by
  rw [Kstar_cert _ false 2 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CX_CZ_2_disc : Kstar (Net true true true true) true 2 none = false := by
  rw [Kstar_cert _ true 2 hallR
    [[some AZ, some CY, some BZ, some CX, some CZ], [], []] (by decide)]; decide

theorem t_BY_BZ_CX_CZ_3_dir : Kstar (Net true true true true) false 3 none = true := by
  rw [Kstar_cert _ false 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

theorem t_BY_BZ_CX_CZ_3_disc : Kstar (Net true true true true) true 3 none = true := by
  rw [Kstar_cert _ true 3 hallR
    [[none, some AX, some AY, some AZ, some BX, some CY, some BY, some BZ, some CX, some CZ]] (by decide)]; decide

end Lex.Capacity
