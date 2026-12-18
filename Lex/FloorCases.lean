import Lex.DurabilityFounding
import Lex.Population

noncomputable section

namespace Lex
namespace FloorCases

open InstitutionChoice

section Tied

variable {α : Type*}

def tied (F : α → Prop) : List (α → Prop) := [fun _ => True, fun _ => True, fun _ => True, F]

theorem domL_tied_iff (F : α → Prop) (a b : α) : DomL (tied F) a b ↔ F b ∧ ¬ F a := by
  unfold DomL tied
  constructor
  · rintro ⟨-, P, hP, hb, ha⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact absurd trivial ha
    · exact absurd trivial ha
    · exact absurd trivial ha
    · exact ⟨hb, ha⟩
  · rintro ⟨hb, ha⟩
    refine ⟨fun P hP hPa => ?_, F, by simp, hb, ha⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · exact absurd hPa ha

theorem undom_tied_of_pass (F : α → Prop) (S : Set α) (h : ∃ b ∈ S, F b) :
    undomL (tied F) S = {a | a ∈ S ∧ F a} := by
  obtain ⟨b, hb, hFb⟩ := h
  ext a
  simp only [undomL, Set.mem_ofPred_eq, domL_tied_iff]
  constructor
  · rintro ⟨ha, hno⟩
    exact ⟨ha, by_contra fun hFa => hno b hb ⟨hFb, hFa⟩⟩
  · rintro ⟨ha, hFa⟩
    exact ⟨ha, fun c _ hc => hc.2 hFa⟩

theorem undom_tied_of_none (F : α → Prop) (S : Set α) (h : ∀ b ∈ S, ¬ F b) : undomL (tied F) S = S := by
  ext a
  simp only [undomL, Set.mem_ofPred_eq, domL_tied_iff]
  exact ⟨fun h' => h'.1, fun ha => ⟨ha, fun c hc hdc => h c hc hdc.1⟩⟩

end Tied

section Unions

def guar16 (gC gJ t : ℝ) : ℝ := if t = 0 then gJ else if t = 1 then gC else min gC gJ

theorem art16_end_alone {gC gJ : ℝ} (S : Set ℝ) :
    (gC < gJ → (0 : ℝ) ∈ S → undomL (tied fun t => gJ ≤ guar16 gC gJ t) S = {0}) ∧
      (gJ < gC → (1 : ℝ) ∈ S → undomL (tied fun t => gC ≤ guar16 gC gJ t) S = {1}) := by
  constructor
  · intro hlt h0
    rw [undom_tied_of_pass _ S ⟨0, h0, by simp [guar16]⟩]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, ht⟩
      by_contra h
      unfold guar16 at ht
      rw [ite_eq_right h] at ht
      split_ifs at ht
      · linarith
      · have := min_le_left gC gJ; linarith
    · rintro rfl; exact ⟨h0, by simp [guar16]⟩
  · intro hlt h1
    rw [undom_tied_of_pass _ S ⟨1, h1, by simp [guar16]⟩]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, ht⟩
      by_contra h
      unfold guar16 at ht
      rw [ite_eq_right h] at ht
      split_ifs at ht
      · linarith
      · have := min_le_right gC gJ; linarith
    · rintro rfl; exact ⟨h1, by simp [guar16]⟩

theorem art16_lead_join {x y L g : ℝ} (hL : 0 < L) (hg : 0 < g) :
    min x y < min (x - L) (y + g) ↔ y < x - L := by
  constructor
  · intro h
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy] at h; have := min_le_left (x - L) (y + g); linarith
    · rw [min_eq_right hxy] at h; exact lt_of_lt_of_le h (min_le_left _ _)
  · intro h
    rw [min_eq_right (by linarith : y ≤ x)]
    exact lt_min h (by linarith)

theorem art16_lead_consent {x y L g : ℝ} (hL : 0 < L) (hg : 0 < g) :
    min (x - L) (y + g) < min x y ↔ x - L < y := by
  constructor
  · intro h
    rcases min_lt_iff.1 h with h' | h'
    · exact lt_of_lt_of_le h' (min_le_right _ _)
    · have := min_le_right x y; linarith
  · intro h
    have h1 : min (x - L) (y + g) ≤ x - L := min_le_left _ _
    exact lt_of_le_of_lt h1 (lt_min (by linarith) h)

def obj2 (t : ℝ) : ℝ := 29 / 10 + t / 10
def oth2 (t : ℝ) : ℝ := 201 / 100 - t / 100

theorem art16_second_all_survive {t t' : ℝ}
    (h1 : oth2 t ≤ oth2 t') (h3 : oth2 t + oth2 t + obj2 t ≤ oth2 t' + oth2 t' + obj2 t') : t' = t := by
  unfold oth2 obj2 at *
  linarith

theorem art16_second_sorted {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : oth2 t ≤ obj2 t := by
  unfold oth2 obj2; linarith [ht.1, ht.2]

theorem art16_second_join_alone :
    min (3 : ℝ) 2 = 2 ∧ min (29 / 10 : ℝ) (201 / 100) = 201 / 100 ∧
      undomL (tied fun t => (201 / 100 : ℝ) ≤ guar16 2 (201 / 100) t) (Set.Icc 0 1) = {0} := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact (art16_end_alone (Set.Icc (0 : ℝ) 1)).1 (by norm_num) ⟨le_rfl, by norm_num⟩

theorem art16_record_kept :
    undomL (tied fun t => (2 : ℝ) ≤ guar16 2 1 t) (Set.Icc 0 (3 / 4)) = Set.Icc 0 (3 / 4) := by
  apply undom_tied_of_none
  intro t ht h
  unfold guar16 at h
  have ht1 : t ≠ 1 := by intro e; rw [e, Set.mem_Icc] at ht; norm_num at ht
  rw [ite_eq_right ht1] at h
  split_ifs at h
  · norm_num at h
  · norm_num at h

end Unions

section Pregnancy

theorem equal_losses_reverse {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 3 + φ 0 ≤ φ 2 + φ 1 := by
  have := Population.protect_after_onset hφ (a := 3) (b := 1) (c := 1) (d := 1) (by norm_num) le_rfl (by norm_num)
  norm_num at this
  linarith

theorem equal_losses_capped : min (3 : ℝ) 1 + min 0 1 < min 2 1 + min 1 1 := by norm_num

theorem reverse_band {a b c d : ℝ} (hd : 0 < d) (hdc : d < c) (hlow : b - d < a - c) :
    (a - c) + b < a + (b - d) ∧
      min a (b - d) + min (b - d) (min (a - c) b) < min (a - c) (min (a - c) b) + min b (min (a - c) b) ∧
      min a (b - d) < min (a - c) b := by
  have hm : b - d < min (a - c) b := lt_min hlow (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [min_eq_right (min_le_left _ _), min_eq_right (min_le_right _ _), min_eq_left hm.le]
    have : min a (b - d) ≤ b - d := min_le_right _ _
    linarith
  · exact lt_of_le_of_lt (min_le_right _ _) hm

theorem lot_capped {q : ℝ} (hq : 0 < q) :
    min (2 + q) 1 + (1 - q) * min 1 1 + q * min 0 1 = 2 - q ∧ 2 - q < min (2 : ℝ) 1 + min 1 1 := by
  have e1 : min (2 + q) 1 = 1 := min_eq_right (by linarith)
  have e2 : min (1 : ℝ) 1 = 1 := min_self 1
  have e3 : min (0 : ℝ) 1 = 0 := min_eq_left zero_le_one
  have e4 : min (2 : ℝ) 1 = 1 := min_eq_right (by norm_num)
  rw [e1, e2, e3, e4]
  constructor <;> linarith

theorem lot_capped_mean {q : ℝ} (hq : 0 < q) :
    min (2 + q) 1 + min (1 - q) 1 = 2 - q := by
  rw [min_eq_right (by linarith : (1 : ℝ) ≤ 2 + q), min_eq_left (by linarith : 1 - q ≤ 1)]
  ring

end Pregnancy

section Band

theorem bystanders_floor_iff (t : ℝ) : (∀ n : ℕ, t ≤ 1 / ((n : ℝ) + 1)) ↔ t ≤ 0 := by
  constructor
  · intro h
    by_contra ht
    push Not at ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    linarith [h n]
  · intro ht n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem ending_floor_iff (t : ℝ) : (t ≤ 1 ∧ t ≤ 1 ∧ ∀ n : ℕ, t ≤ 1 / ((n : ℝ) + 1)) ↔ t ≤ 0 := by
  rw [bystanders_floor_iff]
  constructor
  · exact fun h => h.2.2
  · intro h; exact ⟨by linarith, by linarith, h⟩

theorem continuing_floor_iff (t : ℝ) : (t ≤ 0 ∧ t ≤ 3 ∧ ∀ n : ℕ, t ≤ 1 / ((n : ℝ) + 1)) ↔ t ≤ 0 := by
  rw [bystanders_floor_iff]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by linarith, h⟩

theorem bystanders_tie (t : ℝ) :
    (t ≤ 1 ∧ t ≤ 1 ∧ ∀ n : ℕ, t ≤ 1 / ((n : ℝ) + 1)) ↔ (t ≤ 0 ∧ t ≤ 3 ∧ ∀ n : ℕ, t ≤ 1 / ((n : ℝ) + 1)) := by
  rw [ending_floor_iff, continuing_floor_iff]

theorem truncation_separates (N : ℕ) :
    (0 : ℝ) < 1 / ((N : ℝ) + 1) ∧ 1 / ((N : ℝ) + 1) ≤ 1 ∧
      ∀ n : ℕ, n ≤ N → 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
  refine ⟨by positivity, ?_, fun n hn => ?_⟩
  · rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  · apply one_div_le_one_div_of_le (by positivity)
    have : (n : ℝ) ≤ N := by exact_mod_cast hn
    linarith

theorem margin_separates {ι : Type*} (w : ι → ℝ) {a b c d ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hband : a - c < b - d) (hw : ∀ i, a - c + ε ≤ w i) :
    (min (min a (b - d)) (a - c + ε) ≤ a ∧ min (min a (b - d)) (a - c + ε) ≤ b - d ∧
        ∀ i, min (min a (b - d)) (a - c + ε) ≤ w i) ∧ a - c < min (min a (b - d)) (a - c + ε) := by
  refine ⟨⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    fun i => (min_le_right _ _).trans (hw i)⟩, lt_min (lt_min (by linarith) hband) (by linarith)⟩

theorem third_beats_ending {φ : ℝ → ℝ} (hφ : Monotone φ) :
    φ 1 + φ 1 ≤ φ 1 + φ (3 / 2) ∧ (1 : ℝ) + 1 < 1 + 3 / 2 ∧ min (1 : ℝ) (3 / 2) = min 1 1 := by
  refine ⟨by linarith [hφ (by norm_num : (1 : ℝ) ≤ 3 / 2)], by norm_num, by norm_num⟩

theorem suffering_decides {α : Type*} (S F : α → Prop) {a b : α} (hS : S b ∧ ¬ S a) (hF : F a → F b) :
    DomL [S, fun _ => True, fun _ => True, F] a b := by
  refine ⟨fun P hP hPa => ?_, S, by simp, hS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact hS.1
  · trivial
  · trivial
  · exact hF hPa

end Band

section OneFloor

def w2 : Bool → Fin 2 → ℝ
  | true => ![1, 2]
  | false => ![0, 0]

theorem twofutures_agree :
    (∀ l t, (t ≤ w2 l 0 ∧ t ≤ w2 l 1) → t ≤ 1) ∧ (1 ≤ w2 true 0 ∧ 1 ≤ w2 true 1) ∧
      (∀ l, w2 l 0 ≤ 1) ∧ (∀ l, w2 l 1 ≤ 2) ∧
      ∀ l, ((1 ≤ w2 l 0 ∧ 1 ≤ w2 l 1) ↔ (1 ≤ w2 l 0 ∧ 2 ≤ w2 l 1)) := by
  refine ⟨?_, by norm_num [w2], ?_, ?_, ?_⟩
  · rintro l t ⟨h0, h1⟩
    cases l <;> simp [w2] at h0 h1 <;> linarith
  · intro l; cases l <;> norm_num [w2]
  · intro l; cases l <;> norm_num [w2]
  · intro l; cases l <;> norm_num [w2]

end OneFloor

section Table

open DurabilityFounding

def qT : Fin 4 × Fin 3 → Fin 2 → Finset (Fin 2) := fun x m =>
  if m = 0 then ![{0, 1}, {0}, {1}, {1}] x.1 else ![{0}, {1}, {1}] x.2

def pV (x : Fin 4 × Fin 3) : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter fun mt => mt.2 ∈ qT x mt.1

def pB (x : Fin 4 × Fin 3) : Finset (Option (Fin 2 × Fin 2)) :=
  ((Finset.univ.filter fun mt : Fin 2 × Fin 2 => mt.2 ≠ 1 ∧ mt.2 ∈ qT x mt.1).map Function.Embedding.some) ∪
    (if 1 ∈ qT x 0 ∧ 1 ∈ qT x 1 then {none} else ∅)

theorem passV_eq : passV qT = pV := by
  funext x; ext ⟨m, t⟩; rw [mem_passV]; simp [pV]

theorem passB_eq : passB qT 1 = pB := by
  funext x; ext o
  rcases o with _ | ⟨m, t⟩
  · rw [none_mem_passB]
    simp only [FE, pB, Fin.forall_fin_two]
    split_ifs with hc
    · simp [hc]
    · constructor
      · intro h; exact absurd h hc
      · intro h; simp at h
  · rw [mem_passB_some]
    unfold pB
    split_ifs <;> simp

theorem perm_univ_iff {β κ : Type*} [Fintype κ] (pass : β → Finset κ) (x : β) :
    Perm Set.univ pass x ↔ ∀ y, ¬ pass x ⊂ pass y := by
  simp [Perm]

theorem table_passV_perm (x : Fin 4 × Fin 3) :
    Perm Set.univ (passV qT) x ↔ x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) := by
  rw [passV_eq, perm_univ_iff]
  revert x
  decide

theorem table_passB_BB : Perm Set.univ (passB qT 1) (1, 0) := by
  rw [passB_eq, perm_univ_iff]
  decide

theorem table_BB_lapses_now : 1 ∉ qT (1, 0) 0 ∧ ¬ Perm Set.univ (passV qT) (1, 0) := by
  refine ⟨by decide, fun h => ?_⟩
  rcases (table_passV_perm _).1 h with h | h | h <;> simp at h

theorem table_YB_outdone :
    0 ∈ qT (2, 0) 1 ∧ (∀ x : Fin 4 × Fin 3, (1 ∈ qT x 0 ∧ 1 ∈ qT x 1) → 0 ∉ qT x 1) ∧
      passV qT (2, 0) ⊂ passV qT (0, 0) ∧ passB qT 1 (2, 0) ⊂ passB qT 1 (0, 0) := by
  rw [passV_eq, passB_eq]
  decide

end Table

section Precision

structure Plan2 where
  y₁ : ℝ
  x₁ : ℝ
  b₁ : ℝ
  y₂ : ℝ
  z₂ : ℝ
  b₂ : ℝ
  hy₁ : 0 ≤ y₁
  hx₁ : 0 ≤ x₁
  hb₁ : 0 ≤ b₁
  hy₂ : 0 ≤ y₂
  hz₂ : 0 ≤ z₂
  hb₂ : 0 ≤ b₂
  s₁ : y₁ + x₁ + b₁ = 1
  s₂ : y₂ + z₂ + b₂ = 1

theorem arms_eq :
    (Durability.p1 .Y, Durability.p2 .Y, Durability.p3 .Y, Durability.loss .Y) = (1, 5, 11, 3) ∧
      (Durability.p1 (.X (3 / 2, 1)), Durability.p2 (.X (3 / 2, 1)), Durability.p3 (.X (3 / 2, 1)),
        Durability.loss (.X (3 / 2, 1))) = (1, 4, 25 / 2, 3 / 2) ∧
      (Durability.p1 (.X (3 / 4, 0)), Durability.p2 (.X (3 / 4, 0)), Durability.p3 (.X (3 / 4, 0)),
        Durability.loss (.X (3 / 4, 0))) = (1, 4, 51 / 4, 9 / 4) ∧
      (Durability.p1 .B, Durability.p2 .B, Durability.p3 .B, Durability.loss .B) = (0, 1, 13, 2) := by
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp only [Durability.p1, Durability.p2, Durability.p3, Durability.loss] <;>
    norm_num

variable (p : ℝ)

def P1 (π : Plan2) : ℝ := (1 - p) * (π.y₁ + π.x₁) + p * (π.y₂ + π.z₂)
def P2 (π : Plan2) : ℝ := (1 - p) * (5 * π.y₁ + 4 * π.x₁ + π.b₁) + p * (5 * π.y₂ + 4 * π.z₂ + π.b₂)
def P3 (π : Plan2) : ℝ :=
  (1 - p) * (11 * π.y₁ + 25 / 2 * π.x₁ + 13 * π.b₁) + p * (11 * π.y₂ + 51 / 4 * π.z₂ + 13 * π.b₂)

def ML (π : Plan2) : ℝ := (1 - p) * (3 * π.y₁ + 3 / 2 * π.x₁ + 2 * π.b₁) + p * (3 * π.y₂ + 9 / 4 * π.z₂ + 2 * π.b₂)

def Wk (π π' : Plan2) : Prop := P1 p π' ≤ P1 p π ∧ P2 p π' ≤ P2 p π ∧ P3 p π' ≤ P3 p π

def Bt (π π' : Plan2) : Prop := Wk p π π' ∧ ¬ Wk p π' π

def JF : Set Plan2 := {π | ∀ π', ¬ Bt p π' π}

def SF (π : Plan2) : Prop := ∀ π' ∈ JF p, ¬ (ML p π' < ML p π ∧ ¬ Wk p π π')

def FL (π : Plan2) : Prop := π.b₁ = 0 ∧ π.b₂ = 0

def PF : Set Plan2 := undomL [SF p, fun _ => True, fun _ => True, FL] (JF p)

def XZ : Plan2 := ⟨0, 1, 0, 0, 1, 0, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by norm_num⟩
def BB : Plan2 := ⟨0, 0, 1, 0, 0, 1, le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, by norm_num, by norm_num⟩

variable {p}

theorem domL4_iff {α : Type*} (S F : α → Prop) (a b : α) :
    DomL [S, fun _ => True, fun _ => True, F] a b ↔
      (S a → S b) ∧ (F a → F b) ∧ ((S b ∧ ¬ S a) ∨ (F b ∧ ¬ F a)) := by
  unfold DomL
  constructor
  · rintro ⟨hall, Q, hQ, hQb, hQa⟩
    refine ⟨hall _ (by simp), hall F (by simp), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hQb, hQa⟩
    · exact absurd trivial hQa
    · exact absurd trivial hQa
    · exact Or.inr ⟨hQb, hQa⟩
  · rintro ⟨hs, hf, hx⟩
    refine ⟨fun Q hQ => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · exact hs
      · exact fun _ => trivial
      · exact fun _ => trivial
      · exact hf
    · rcases hx with hx | hx
      · exact ⟨S, by simp, hx⟩
      · exact ⟨F, by simp, hx⟩

theorem xz_mem (hp0 : 0 < p) (hp1 : p < 1) : XZ ∈ JF p := by
  simp only [JF, Set.mem_ofPred_eq]
  intro π hb
  obtain ⟨⟨h1, h2, h3⟩, hn⟩ := hb
  apply hn
  have q : 0 < 1 - p := by linarith
  obtain ⟨y₁, x₁, b₁, y₂, z₂, b₂, hy₁, hx₁, hb₁, hy₂, hz₂, hb₂, s₁, s₂⟩ := π
  simp only [Wk, P1, P2, P3, XZ] at h1 h2 h3 ⊢
  have e1 : x₁ = 1 - y₁ - b₁ := by linarith
  have e2 : z₂ = 1 - y₂ - b₂ := by linarith
  subst e1 e2
  have k1 : b₁ = 0 := le_antisymm (by nlinarith [mul_nonneg q.le hb₁, mul_nonneg hp0.le hb₂]) hb₁
  have k2 : b₂ = 0 := le_antisymm (by nlinarith [mul_nonneg q.le hb₁, mul_nonneg hp0.le hb₂]) hb₂
  subst k1 k2
  have k3 : y₁ = 0 := le_antisymm (by nlinarith [mul_nonneg q.le hy₁, mul_nonneg hp0.le hy₂]) hy₁
  have k4 : y₂ = 0 := le_antisymm (by nlinarith [mul_nonneg q.le hy₁, mul_nonneg hp0.le hy₂]) hy₂
  subst k3 k4
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem bb_mem (hp0 : 0 < p) (hp1 : p < 1) : BB ∈ JF p := by
  simp only [JF, Set.mem_ofPred_eq]
  intro π hb
  obtain ⟨⟨h1, h2, h3⟩, hn⟩ := hb
  apply hn
  have q : 0 < 1 - p := by linarith
  obtain ⟨y₁, x₁, b₁, y₂, z₂, b₂, hy₁, hx₁, hb₁, hy₂, hz₂, hb₂, s₁, s₂⟩ := π
  simp only [Wk, P1, P2, P3, BB] at h1 h2 h3 ⊢
  have e1 : b₁ = 1 - y₁ - x₁ := by linarith
  have e2 : b₂ = 1 - y₂ - z₂ := by linarith
  subst e1 e2
  have hints := And.intro (mul_nonneg q.le hy₁) (And.intro (mul_nonneg q.le hx₁)
    (And.intro (mul_nonneg hp0.le hy₂) (mul_nonneg hp0.le hz₂)))
  obtain ⟨m1, m2, m3, m4⟩ := hints
  have a1 : y₁ = 0 := le_antisymm (by nlinarith) hy₁
  have a2 : x₁ = 0 := le_antisymm (by nlinarith) hx₁
  have a3 : y₂ = 0 := le_antisymm (by nlinarith) hy₂
  have a4 : z₂ = 0 := le_antisymm (by nlinarith) hz₂
  subst a1 a2 a3 a4
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem shift_out (hp0 : 0 < p) (hp1 : p < 1) {π : Plan2} (hπ : π ∈ JF p) : π.x₁ = 0 ∨ π.b₂ = 0 := by
  have hπ' : ∀ π', ¬ Bt p π' π := hπ
  by_contra hc
  push Not at hc
  obtain ⟨hx, hb⟩ := hc
  have q : 0 < 1 - p := by linarith
  have qne : (1 - p) ≠ 0 := q.ne'
  have pne : p ≠ 0 := hp0.ne'
  have hxp : 0 < π.x₁ := lt_of_le_of_ne π.hx₁ (Ne.symm hx)
  have hbp : 0 < π.b₂ := lt_of_le_of_ne π.hb₂ (Ne.symm hb)
  obtain ⟨u, hu0, hu1, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ (1 - p) * π.x₁ ∧ u ≤ p * π.b₂ :=
    ⟨min ((1 - p) * π.x₁) (p * π.b₂), lt_min (mul_pos q hxp) (mul_pos hp0 hbp), min_le_left _ _,
      min_le_right _ _⟩
  have d1 : u / (1 - p) ≤ π.x₁ := by rw [div_le_iff₀ q]; linarith
  have d2 : u / p ≤ π.b₂ := by rw [div_le_iff₀ hp0]; linarith
  have d1' : 0 ≤ u / (1 - p) := div_nonneg hu0.le q.le
  have d2' : 0 ≤ u / p := div_nonneg hu0.le hp0.le
  have k1 : (1 - p) * (u / (1 - p)) = u := by rw [← mul_div_assoc, mul_div_cancel_left₀ u qne]
  have k2 : p * (u / p) = u := by rw [← mul_div_assoc, mul_div_cancel_left₀ u pne]
  let π' : Plan2 :=
    ⟨π.y₁, π.x₁ - u / (1 - p), π.b₁ + u / (1 - p), π.y₂, π.z₂ + u / p, π.b₂ - u / p, π.hy₁,
      by linarith, by linarith [π.hb₁], π.hy₂, by linarith [π.hz₂], by linarith,
      by linarith [π.s₁], by linarith [π.s₂]⟩
  have e1 : P1 p π' = P1 p π := by
    simp only [P1, π']; linear_combination (-1 : ℝ) * k1 + k2
  have e2 : P2 p π' = P2 p π := by
    simp only [P2, π']; linear_combination (-3 : ℝ) * k1 + 3 * k2
  have e3 : P3 p π' = P3 p π + u / 4 := by
    simp only [P3, π']; linear_combination (1 / 2 : ℝ) * k1 - (1 / 4 : ℝ) * k2
  apply hπ' π'
  refine ⟨⟨by rw [e1], by rw [e2], by rw [e3]; linarith⟩, fun h => ?_⟩
  obtain ⟨-, -, h3⟩ := h
  rw [e3] at h3
  linarith

theorem loss_bound (hp0 : 0 < p) (hp1 : p < 1) {π : Plan2} (hπ : π ∈ JF p) :
    min 2 (3 / 2 + 3 * p / 4) ≤ ML p π := by
  have q : 0 < 1 - p := by linarith
  have hs := shift_out hp0 hp1 hπ
  obtain ⟨y₁, x₁, b₁, y₂, z₂, b₂, hy₁, hx₁, hb₁, hy₂, hz₂, hb₂, s₁, s₂⟩ := π
  simp only at hs
  rcases hs with h | h
  · subst h
    have e : b₁ = 1 - y₁ := by linarith
    have e' : b₂ = 1 - y₂ - z₂ := by linarith
    subst e e'
    refine (min_le_left _ _).trans ?_
    simp only [ML]
    nlinarith [mul_nonneg q.le hy₁, mul_nonneg hp0.le hy₂, mul_nonneg hp0.le hz₂]
  · subst h
    have e : x₁ = 1 - y₁ - b₁ := by linarith
    have e' : z₂ = 1 - y₂ := by linarith
    subst e e'
    refine (min_le_right _ _).trans ?_
    simp only [ML]
    nlinarith [mul_nonneg q.le hy₁, mul_nonneg q.le hb₁, mul_nonneg hp0.le hy₂]

theorem ml_XZ : ML p XZ = 3 / 2 + 3 * p / 4 := by simp only [ML, XZ]; ring
theorem ml_BB : ML p BB = 2 := by simp only [ML, BB]; ring

theorem continuum_iff (hp0 : 0 < p) (hp1 : p < 1) : (∀ π ∈ PF p, FL π) ↔ p ≤ 2 / 3 := by
  have q : 0 < 1 - p := by linarith
  constructor
  · intro hall
    by_contra hp
    push Not at hp
    have hS : SF p BB := by
      rintro π' hπ' ⟨hlt, -⟩
      have := loss_bound hp0 hp1 hπ'
      rw [min_eq_left (by linarith)] at this
      rw [ml_BB] at hlt
      linarith
    have hBB : BB ∈ PF p := by
      refine ⟨bb_mem hp0 hp1, fun π' hπ' hd => ?_⟩
      rw [domL4_iff] at hd
      obtain ⟨hs, -, hx⟩ := hd
      have hS' := hs hS
      rcases hx with ⟨-, hn⟩ | ⟨hF', -⟩
      · exact hn hS
      · obtain ⟨y₁, x₁, b₁, y₂, z₂, b₂, hy₁, hx₁, hb₁, hy₂, hz₂, hb₂, s₁, s₂⟩ := π'
        obtain ⟨e1, e2⟩ := hF'
        simp only at e1 e2
        subst e1 e2
        have e3 : x₁ = 1 - y₁ := by linarith
        have e4 : z₂ = 1 - y₂ := by linarith
        subst e3 e4
        apply hS' BB (bb_mem hp0 hp1)
        refine ⟨?_, fun hw => ?_⟩
        · rw [ml_BB]; simp only [ML]
          nlinarith [mul_nonneg q.le hy₁, mul_nonneg hp0.le hy₂]
        · obtain ⟨-, -, h3⟩ := hw
          simp only [P3, BB] at h3
          nlinarith [mul_nonneg q.le hy₁, mul_nonneg hp0.le hy₂]
    obtain ⟨h1, -⟩ := hall BB hBB
    simp [BB] at h1
  · intro hp π hπ
    by_contra hF
    have hS : SF p XZ := by
      rintro π' hπ' ⟨hlt, -⟩
      have := loss_bound hp0 hp1 hπ'
      rw [min_eq_right (by linarith)] at this
      rw [ml_XZ] at hlt
      linarith
    have hFX : FL XZ := ⟨rfl, rfl⟩
    obtain ⟨-, hno⟩ := hπ
    exact hno XZ (xz_mem hp0 hp1) ((domL4_iff _ _ _ _).2 ⟨fun _ => hS, fun _ => hFX, Or.inr ⟨hFX, hF⟩⟩)

end Precision

section Null

open MeasureTheory

def dip (x : ℝ) : ℝ := if x = 0 then 0 else 1

theorem null_point : dip 0 < 1 ∧ ∀ h : ℝ → ℝ, (∀ x, h x ≤ 1) → volume {x : ℝ | dip x < h x} = 0 := by
  refine ⟨by simp [dip], fun h hh => ?_⟩
  have h0 : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  refine measure_mono_null ?_ h0
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  rw [Set.mem_singleton_iff]
  by_contra h0
  rw [dip, ite_eq_right h0] at hx
  exact absurd (hh x) (not_le.2 hx)

end Null

section Quantifier

inductive HL | H | L
  deriving DecidableEq

def testsHL : List (HL → Prop) := [fun _ => True, fun _ => True, fun l => l = .L, fun l => l = .H]

theorem quantifier_broad_fails :
    (∀ φ : ℝ → ℝ, Monotone φ → φ 0 + φ 1 ≤ φ 1 + φ 1) ∧ (0 : ℝ) + 1 < 1 + 1 ∧
      (∀ a ∈ undomL testsHL {HL.H}, a = HL.H) ∧
      ¬ (∀ a ∈ ({HL.H, HL.L} : Set HL), a ≠ HL.H → ∃ b ∈ ({HL.H, HL.L} : Set HL), b = HL.H ∧ DomL testsHL a b) := by
  refine ⟨fun φ hφ => by linarith [hφ (zero_le_one : (0 : ℝ) ≤ 1)], by norm_num, fun a ha => ?_, fun h => ?_⟩
  · obtain ⟨h1, -⟩ := ha
    exact h1
  · obtain ⟨b, -, rfl, hd⟩ := h HL.L (by simp) (by decide)
    obtain ⟨hall, -⟩ := hd
    have := hall (fun l => l = .L) (by simp [testsHL]) rfl
    exact absurd this (by decide)

end Quantifier

end FloorCases
end Lex
