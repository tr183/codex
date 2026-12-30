import Lex.OrderOnForce
import Lex.GoodsAndPain

namespace Lex.FiveCases

open Finset Contract FiniteLots GoodsAndPain OrderOnForce AttackersLoss
open ForceFormula (shot)

structure Numbers where
  e : ℝ
  v : ℝ
  f : ℝ
  A : ℝ
  o : ℝ
  cf : ℝ
  cA : ℝ
  he : 0 < e
  hv : 0 < v
  hev : e + v < 1
  hf : 0 < f
  hf' : f ≤ 1
  hA : 0 < A
  hA' : A ≤ 1
  ho : 0 ≤ o
  hcf : 0 ≤ cf
  hcf' : cf ≤ 1
  hcA : 0 ≤ cA
  hcA' : cA ≤ 1

def hit (many : Bool) (b : Fin 5) : Prop := b = 0 ∨ (many = true ∧ (b = 2 ∨ b = 3))

instance (many : Bool) : DecidablePred (hit many) := fun b => by unfold hit; infer_instance

variable (N : Numbers) (many full two : Bool)

noncomputable def force (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if l = true ∧ hit many b ∧ (full = true ∨ s ≠ 2) then N.f else 0

noncomputable def attack (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if l = false ∧ b = 1 ∧ s ≠ 0 then N.A else 0

theorem force_mem (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ force N many full l s b ∧ force N many full l s b ≤ 1 := by
  unfold force; split_ifs; exacts [⟨N.hf.le, N.hf'⟩, ⟨le_rfl, zero_le_one⟩]

theorem attack_mem (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ attack N l s b ∧ attack N l s b ≤ 1 := by
  unfold attack; split_ifs; exacts [⟨N.hA.le, N.hA'⟩, ⟨le_rfl, zero_le_one⟩]

theorem not_both (l : Bool) (s : Fin 3) (b : Fin 5) : force N many full l s b = 0 ∨ attack N l s b = 0 := by
  cases l
  · exact Or.inl (by simp [force])
  · exact Or.inr (by simp [attack])

theorem outside (l : Bool) (s : Fin 3) : force N many full l s 4 = 0 ∧ attack N l s 4 = 0 := by
  constructor
  · simp [force, hit]
  · simp [attack]

noncomputable abbrev table : Table Bool 1 where
  pr := ![N.e, N.v, 1 - N.e - N.v]
  pr_pos := fun s => by fin_cases s; exacts [N.he, N.hv, show 0 < 1 - N.e - N.v by linarith [N.hev]]
  g := fun l s b => (if b = 4 then N.o else 1) - (1 - N.cf) * force N many full l s b - (1 - N.cA) * attack N l s b
  g_nonneg := fun l s b => by
    by_cases hb : b = 4
    · subst hb; rw [(outside N many full l s).1, (outside N many full l s).2]; simpa using N.ho
    · rw [ite_eq_right hb]
      have h1 := force_mem N many full l s b
      have h2 := attack_mem N l s b
      rcases not_both N many full l s b with h | h
      · rw [h]; nlinarith [mul_nonneg N.hcA h2.1, N.hcA']
      · rw [h]; nlinarith [mul_nonneg N.hcf h1.1, N.hcf']
  p := fun l s b => N.cf * force N many full l s b + N.cA * attack N l s b
  p_nonneg := fun l s b => add_nonneg (mul_nonneg N.hcf (force_mem N many full l s b).1) (mul_nonneg N.hcA (attack_mem N l s b).1)
  fr := fun l b => l = true ∨ (b ≠ 1 ∧ (two = true → b ≠ 4))

theorem level (l : Bool) (s : Fin 3) (b : Fin 5) : (mk (table N many full two)).welfare l s b = (if b = 4 then N.o else 1) - force N many full l s b - attack N l s b := by
  show _ - _ = _
  ring

theorem pain (l : Bool) (s : Fin 3) (b : Fin 5) : negS (mk (table N many full two)) l s b = 0 - N.cf * force N many full l s b - N.cA * attack N l s b := by
  show -_ = _
  ring

theorem is_count : ∃ K : NeededForce (mk (table N many false two)), (∀ l s b, K.attacks l s b ↔ s = 2 ∧ hit many b) ∧
    K.full = (mk (table N many true two)).welfare ∧ K.fullSuffering = (mk (table N many true two)).suffering := by
  classical
  have h0 : ∀ (l : Bool) (s : Fin 3) (b : Fin 5), 0 ≤ if l = true ∧ hit many b ∧ s = 2 then N.f else 0 := fun l s b => by split_ifs; exacts [N.hf.le, le_rfl]
  refine ⟨⟨fun _ s b => s = 2 ∧ hit many b, fun l s b => if l = true ∧ hit many b ∧ s = 2 then N.f else 0, fun l s b => N.cf * if l = true ∧ hit many b ∧ s = 2 then N.f else 0,
    fun l s b => mul_nonneg N.hcf (h0 l s b), fun l s b => mul_le_of_le_one_left (h0 l s b) N.hcf', fun l s b h => by
    rw [ite_eq_right fun h' => h ⟨h'.2.2, h'.2.1⟩]⟩, fun _ _ _ => Iff.rfl, ?_, ?_⟩
  · funext l s b
    show (mk (table N many false two)).welfare l s b - _ = _
    rw [level, level]
    by_cases h1 : l = true <;> by_cases h2 : hit many b <;> by_cases h3 : s = 2 <;> simp [force, h1, h2, h3]
    ring
  · funext l s b
    show N.cf * force N many false l s b + N.cA * attack N l s b + _ = N.cf * force N many true l s b + N.cA * attack N l s b
    by_cases h1 : l = true <;> by_cases h2 : hit many b <;> by_cases h3 : s = 2 <;> simp [force, h1, h2, h3]
    ring

noncomputable def heads : ℝ := (if many = true then 3 else 1) * (if full = true then 1 else N.e + N.v)

theorem heads_pos : 0 < heads N many full := by
  unfold heads
  refine mul_pos (by split_ifs <;> norm_num) (by split_ifs; exacts [one_pos, add_pos N.he N.hv])

theorem lots_welfare : OnLots (mk (table N many full two)) ((mk (table N many full two)).welfare true) ((mk (table N many full two)).welfare false) univ ![1 - N.e, heads N many full] ![1, 1 - N.f] ![1 - N.A, 1] := by
  refine ⟨fun _ => 1, fun _ φ => (3 + N.e - heads N many full) * φ 1 + φ N.o, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.cons_val]
    cases many <;> cases full <;> simp [force, attack, hit, heads] <;> ring

theorem lots_pain : OnLots (mk (table N many full two)) (negS (mk (table N many full two)) true) (negS (mk (table N many full two)) false) univ ![1 - N.e, heads N many full] ![0, 0 - N.cf * N.f] ![0 - N.cA * N.A, 0] := by
  refine ⟨fun _ => 1, fun _ φ => (4 + N.e - heads N many full) * φ 0, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ⟨?_, ?_⟩⟩⟩
  all_goals
    rw [valueP_eq]
    simp only [pain]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_five, Fin.sum_univ_two, Matrix.cons_val]
    cases many <;> cases full <;> simp [force, attack, hit, heads] <;> ring

variable {compt : Fin 3 → Fin 5 → Prop} {t : ℝ}

theorem case : Case (mk (table N many full two)) compt true false (1 - N.e) (heads N many full) 1 1 N.f N.A (N.cf * N.f) (N.cA * N.A) where
  hP := Set.mem_univ _
  hB := Set.mem_univ _
  p_pos := by linarith [N.hev, N.hv]
  q_pos := heads_pos N many full
  fs_nonneg := mul_nonneg N.hcf N.hf.le
  As_nonneg := mul_nonneg N.hcA N.hA.le
  wel := lots_welfare N many full two
  suf := lots_pain N many full two
  free := freedomTest_of_free _ fun _ _ => Or.inl rfl
  rights := iff_of_true (rights _ _) (rights _ _)

theorem freedom_iff : FreedomTest (mk (table N many full false)) compt false ↔ (1 - N.e) * N.A < heads N many full * N.f := by
  have hl : ExactLift (mk (table N many full false)) false (1 : Fin 5) () true :=
    lift _ (Or.inl rfl) (fun c hc => iff_of_true (Or.inl rfl) (Or.inr ⟨hc, fun h => absurd h (by decide)⟩)) _
  constructor
  · intro h
    by_contra hn
    exact freedom_fails (b₀ := (1 : Fin 5)) (z := ()) (fun h => by simp at h) hl (Set.mem_univ _) (lots_welfare N many full false) (not_lt.1 hn) h
  · intro h
    refine freedom_passes fun b₀ z hz L _ hL => ?_
    change Bool at L
    change Fin 5 at b₀
    have hb : b₀ = 1 := by
      by_contra hb; exact hz (Or.inr ⟨hb, fun h => absurd h (by decide)⟩)
    subst hb
    cases L
    · exact absurd hL.frees (by rintro (h | h); exacts [absurd h (by decide), h.1 rfl])
    · refine ⟨fun s => ?_, _, _, _, _, _, _, lots_welfare N many full false, h⟩
      rw [level, level]
      have := attack_mem N false s 1
      have e1 : force N many full true s 1 = 0 := by simp [force, hit]
      have e2 : force N many full false s 1 = 0 := by simp [force]
      have e3 : attack N true s 1 = 0 := by simp [attack]
      rw [e1, e2, e3]
      linarith

theorem freedom_two : FreedomTest (mk (table N many full true)) compt false := by
  refine freedom_silent fun b₀ z hz L _ hL => ?_
  change Bool at L
  change Fin 5 at b₀
  have h1 : ¬ (mk (table N many full true)).free false (1 : Fin 5) () := by rintro (h | h); exacts [absurd h (by decide), h.1 rfl]
  have h4 : ¬ (mk (table N many full true)).free false (4 : Fin 5) () := by rintro (h | h); exacts [absurd h (by decide), h.2 rfl rfl]
  cases L
  · exact hz hL.frees
  · by_cases hb : b₀ = 1
    · exact permission_no_lift (C := mk (table N many full true)) (c₀ := (4 : Fin 5)) (by rw [hb]; decide) h4 (Or.inl rfl) hL
    · exact permission_no_lift (C := mk (table N many full true)) (c₀ := (1 : Fin 5)) (Ne.symm hb) h1 (Or.inl rfl) hL

theorem floor_true : Floor (mk (table N many full two)) t true ↔ t ≤ 1 - N.f ∧ t ≤ N.o := by
  have hf := N.hf
  constructor
  · intro h
    have h1 := h (0 : Fin 3) (0 : Fin 5)
    have h2 := h (0 : Fin 3) (4 : Fin 5)
    rw [level] at h1 h2
    simp [force, attack, hit] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ s b
    rw [level]
    have e : attack N true s b = 0 := by simp [attack]
    rw [e]
    by_cases hb : b = 4
    · rw [hb, ite_eq_left rfl, (outside N many full true s).1]; linarith
    · rw [ite_eq_right hb]
      unfold force
      split_ifs <;> linarith

theorem floor_false : Floor (mk (table N many full two)) t false ↔ t ≤ 1 - N.A ∧ t ≤ N.o := by
  have hA := N.hA
  constructor
  · intro h
    have h1 := h (1 : Fin 3) (1 : Fin 5)
    have h2 := h (0 : Fin 3) (4 : Fin 5)
    rw [level] at h1 h2
    simp [force, attack] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ s b
    rw [level]
    have e : force N many full false s b = 0 := by simp [force]
    rw [e]
    by_cases hb : b = 4
    · rw [hb, ite_eq_left rfl, (outside N many full false s).2]; linarith
    · rw [ite_eq_right hb]
      unfold attack
      split_ifs <;> linarith

noncomputable def decided (compt : Fin 3 → Fin 5 → Prop) (t : ℝ) : Set Bool := kept (mk (table N many full two)) compt t true false

variable {N many full two}

theorem for_all (h : Lighter (heads N many full) N.f (1 - N.e) N.A) : decided N many full two compt t = {true} :=
  (case N many full two).level_for N.hf.le N.hA.le h

theorem against_all (h : Lighter (1 - N.e) N.A (heads N many full) N.f) : decided N many full two compt t = {false} :=
  (case N many full two).level_against N.hf.le N.hA.le h

theorem split (hc : N.cf = N.cA) (h : N.A < N.f) (h' : heads N many full * N.f < (1 - N.e) * N.A) :
    Alone (decided N many full false compt t) true false (1 - N.f < t ∧ t ≤ 1 - N.A ∧ t ≤ N.o) := by
  have k := case (compt := compt) N many full false
  rw [hc] at k
  have r := (k.level_split (t := t) N.hf.le N.hA.le N.hcA (Or.inl ⟨h, h'⟩)).1 fun hF => absurd ((freedom_iff N many full).1 hF) (not_lt.2 h'.le)
  rw [floor_true, floor_false] at r
  have e : ((t ≤ 1 - N.A ∧ t ≤ N.o) ∧ ¬ (t ≤ 1 - N.f ∧ t ≤ N.o)) ↔ (1 - N.f < t ∧ t ≤ 1 - N.A ∧ t ≤ N.o) := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨not_le.1 fun h => h3 ⟨h, h2⟩, h1, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (not_le.2 h1)⟩
  rw [e] at r
  exact r

theorem split_crowd (hc : N.cf = N.cA) (h : N.f < N.A) (h' : (1 - N.e) * N.A < heads N many full * N.f) :
    ((1 - N.A < t ∧ t ≤ 1 - N.f ∧ t ≤ N.o) → decided N many full false compt t = {true}) ∧ (¬ (1 - N.A < t ∧ t ≤ 1 - N.f ∧ t ≤ N.o) → decided N many full false compt t = {true, false}) := by
  have k := case (compt := compt) N many full false
  rw [hc] at k
  have r := (k.level_split (t := t) N.hf.le N.hA.le N.hcA (Or.inr ⟨h, h'⟩)).2 ((freedom_iff N many full).2 h')
  rw [floor_true, floor_false] at r
  refine ⟨fun ⟨h1, h2, h3⟩ => r.2.1 ⟨h2, h3⟩ fun h4 => absurd h4.1 (not_le.2 h1), fun hn => r.1 ⟨fun h1 => ⟨?_, h1.2⟩, fun h1 => ⟨by linarith [h1.1], h1.2⟩⟩⟩
  by_contra h2
  exact hn ⟨not_le.1 h2, h1⟩

noncomputable abbrev against (A e v o c : ℝ) (hA : 0 < A) (hA' : A ≤ 1) (he : 0 < e) (hv : 0 < v) (hev : e + v < 1) (ho : 0 ≤ o) (hc : 0 ≤ c) (hc' : c ≤ 1) : Numbers where
  e := e
  v := v
  f := shot
  A := A
  o := o
  cf := c
  cA := c
  he := he
  hv := hv
  hev := hev
  hf := by norm_num
  hf' := by norm_num
  hA := hA
  hA' := hA'
  ho := ho
  hcf := hc
  hcf' := hc'
  hcA := hc
  hcA' := hc'

section Cases

variable {o c : ℝ} (ho : 0 ≤ o) (hc : 0 ≤ c) (hc' : c ≤ 1)

noncomputable abbrev at20 (A : ℝ) (hA : 0 < A) (hA' : A ≤ 1) (ho : 0 ≤ o) (hc : 0 ≤ c) (hc' : c ≤ 1) : Numbers :=
  against A (1 / 20) (1 / 20) o c hA hA' (by norm_num) (by norm_num) (by norm_num) ho hc hc'

theorem heads_counted (N : Numbers) : heads N false false = N.e + N.v := by simp [heads]
theorem heads_full (N : Numbers) : heads N false true = 1 := by simp [heads]
theorem heads_crowd (N : Numbers) : heads N true false = 3 * (N.e + N.v) := by simp [heads]
theorem heads_crowd_full (N : Numbers) : heads N true true = 3 := by simp [heads]

theorem rape : Alone (decided (at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc') false false false compt t) true false (1 - shot < t ∧ t ≤ 1 - 561 / 17791 ∧ t ≤ o) :=
  split rfl (by norm_num) (by rw [heads_counted]; norm_num)

theorem captivity : decided (at20 (30 / 100) (by norm_num) (by norm_num) ho hc hc') false false two compt t = {true} :=
  for_all (by unfold Lighter; rw [heads_counted]; norm_num)

theorem hour : Alone (decided (at20 (16 / 300) (by norm_num) (by norm_num) ho hc hc') false false false compt t) true false (1 - shot < t ∧ t ≤ 1 - 16 / 300 ∧ t ≤ o) :=
  split rfl (by norm_num) (by rw [heads_counted]; norm_num)

theorem knife : Alone (decided (at20 (35 / 1000) (by norm_num) (by norm_num) ho hc hc') false false false compt t) true false (1 - shot < t ∧ t ≤ 1 - 35 / 1000 ∧ t ≤ o) :=
  split rfl (by norm_num) (by rw [heads_counted]; norm_num)

theorem beating : decided (at20 (1 / 500) (by norm_num) (by norm_num) ho hc hc') false false two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_counted]; norm_num)

theorem slap : decided (at20 (1 / 10000) (by norm_num) (by norm_num) ho hc hc') false false two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_counted]; norm_num)

theorem rape_full : decided (at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc') false true two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_full]; norm_num)

theorem captivity_full : decided (at20 (30 / 100) (by norm_num) (by norm_num) ho hc hc') false true two compt t = {true} :=
  for_all (by unfold Lighter; rw [heads_full]; norm_num)

theorem hour_full : decided (at20 (16 / 300) (by norm_num) (by norm_num) ho hc hc') false true two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_full]; norm_num)

theorem knife_full : decided (at20 (35 / 1000) (by norm_num) (by norm_num) ho hc hc') false true two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_full]; norm_num)

theorem beating_full : decided (at20 (1 / 500) (by norm_num) (by norm_num) ho hc hc') false true two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_full]; norm_num)

theorem slap_full : decided (at20 (1 / 10000) (by norm_num) (by norm_num) ho hc hc') false true two compt t = {false} :=
  against_all (by unfold Lighter; rw [heads_full]; norm_num)

theorem graver_full (h : N.A ≤ N.f) : decided N false true two compt t = {false} :=
  against_all (by
    have := mul_pos N.he N.hA
    unfold Lighter
    rw [heads_full, one_mul]
    exact ⟨h, by linarith, Or.inr (by linarith)⟩)

theorem beating_rare {e v : ℝ} (he : 0 < e) (hv : 0 < v) (hev : e + v ≤ 1 / 125) :
    Alone (decided (against (1 / 500) e v o c (by norm_num) (by norm_num) he hv (by linarith) ho hc hc') false false false compt t) true false (1 - shot < t ∧ t ≤ 1 - 1 / 500 ∧ t ≤ o) :=
  split rfl (by norm_num) (by rw [heads_counted]; show (e + v) * shot < (1 - e) * (1 / 500); norm_num at *; linarith)

theorem slap_any {e v : ℝ} (he : 0 < e) (hv : 0 < v) (hev : e + v < 1) (h : 1 / 2000 ≤ e + v) :
    decided (against (1 / 10000) e v o c (by norm_num) (by norm_num) he hv hev ho hc hc') false false two compt t = {false} :=
  against_all (by
    unfold Lighter
    rw [heads_counted]
    show 1 / 10000 ≤ shot ∧ (1 - e) * (1 / 10000) ≤ (e + v) * shot ∧ _
    refine ⟨by norm_num, ?_, Or.inl ?_⟩
    · norm_num at *; linarith
    · show (1 / 10000 : ℝ) < shot; norm_num)

theorem rape_shares {e v : ℝ} (he : 0 < e) (hv : 0 < v) (hev : e + v < 1) :
    ((e + v) * shot < (1 - e) * (561 / 17791) → Alone (decided (against (561 / 17791) e v o c (by norm_num) (by norm_num) he hv hev ho hc hc') false false false compt t) true false (1 - shot < t ∧ t ≤ 1 - 561 / 17791 ∧ t ≤ o)) ∧
      ((1 - e) * (561 / 17791) ≤ (e + v) * shot → decided (against (561 / 17791) e v o c (by norm_num) (by norm_num) he hv hev ho hc hc') false false false compt t = {false}) :=
  ⟨fun h => split rfl (by norm_num) (by rw [heads_counted]; exact h),
    fun h => against_all (by unfold Lighter; rw [heads_counted]; exact ⟨by norm_num, h, Or.inl (by norm_num)⟩)⟩

theorem rape_outsider (h : o ≤ 1 - shot) : decided (at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc') false false false compt t = {true} :=
  (rape ho hc hc').2 fun h' => absurd (h'.2.2.trans h) (not_le.2 h'.1)

theorem rape_tests_full (hc0 : 0 < c) : OrderOfDecision (mk (table (at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc') false true false)) id {true, false} compt t = {false} := by
  set N := at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc'
  have l : Lighter (1 - N.e) N.A (heads N false true) N.f := by unfold Lighter; rw [heads_full]; norm_num
  have k := case (compt := compt) N false true false
  refine (k.tests_on_full_count (fun h => l.not_symm ?_) ((freedom_iff N false true).2 (by rw [heads_full]; norm_num)) (l.part hc0)).2 ?_
  · have h1 := (k.prefers_for N.hf.le N.hA.le).1 h
    exact absurd h1.1 (by norm_num)
  · rw [floor_true, floor_false]
    rintro ⟨h1, h2⟩
    refine h2 ⟨h1.1.trans ?_, h1.2⟩
    norm_num

end Cases

noncomputable abbrev booked (cf cA o : ℝ) (h0 : 0 ≤ cf) (h1 : cf ≤ 1) (h2 : 0 ≤ cA) (h3 : cA ≤ 1) (ho : 0 ≤ o) : Numbers where
  e := 1 / 20
  v := 1 / 20
  f := shot
  A := 561 / 17791
  o := o
  cf := cf
  cA := cA
  he := by norm_num
  hv := by norm_num
  hev := by norm_num
  hf := by norm_num
  hf' := by norm_num
  hA := by norm_num
  hA' := by norm_num
  ho := ho
  hcf := h0
  hcf' := h1
  hcA := h2
  hcA' := h3

theorem rape_booked {cf cA o : ℝ} (h0 : 0 < cf) (h1 : cf ≤ 1) (h2 : 0 ≤ cA) (h3 : cA ≤ 1) (ho : 0 ≤ o) :
    (cA ≤ 3 / 4 * cf → decided (booked cf cA o h0.le h1 h2 h3 ho) false false false compt t = {true, false}) ∧
      (4 / 5 * cf ≤ cA → Alone (decided (booked cf cA o h0.le h1 h2 h3 ho) false false false compt t) true false (1 - shot < t ∧ t ≤ 1 - 561 / 17791 ∧ t ≤ o)) := by
  set N := booked cf cA o h0.le h1 h2 h3 ho
  have k := case (compt := compt) N false false false
  have p1 : ¬ (mk (table N false false false)).Prefers true false := fun h => absurd ((k.prefers_for N.hf.le N.hA.le).1 h).1 (by norm_num)
  have p2 : ¬ (mk (table N false false false)).Prefers false true := fun h => absurd ((k.prefers_against N.hf.le N.hA.le).1 h).2 (by rw [heads_counted]; norm_num)
  have r := k.ban_fails_freedom (t := t) p1 p2 fun hF => absurd ((freedom_iff N false false).1 hF) (by rw [heads_counted]; norm_num)
  have e : Lighter (1 - N.e) (N.cA * N.A) (heads N false false) (N.cf * N.f) ↔ cA * (561 / 17791) ≤ cf * shot ∧ (1 - 1 / 20) * (cA * (561 / 17791)) ≤ (1 / 20 + 1 / 20) * (cf * shot) ∧
      (cA * (561 / 17791) < cf * shot ∨ (1 - 1 / 20) * (cA * (561 / 17791)) < (1 / 20 + 1 / 20) * (cf * shot)) := by
    unfold Lighter; rw [heads_counted]
  rw [e] at r
  refine ⟨fun h => r.2 ⟨?_, ?_, Or.inl ?_⟩, fun h => ?_⟩
  · norm_num; linarith
  · norm_num; linarith
  · norm_num; linarith
  · have r' := r.1 fun h' => absurd h'.2.1 (not_le.2 (by norm_num; linarith))
    rw [floor_true, floor_false] at r'
    refine ⟨fun h => r'.1 ⟨h.2, fun h' => absurd h'.1 (not_le.2 h.1)⟩, fun h => r'.2 fun h' => h ⟨not_le.1 fun h4 => h'.2 ⟨h4, h'.1.2⟩, h'.1⟩⟩

theorem rape_two_bound {o c : ℝ} (ho : 0 ≤ o) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ((1 - shot < t ∧ t ≤ 1 - 561 / 17791 ∧ t ≤ o) → decided (at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc') false false true compt t = {false}) ∧
      (¬ (1 - shot < t ∧ t ≤ 1 - 561 / 17791 ∧ t ≤ o) → decided (at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc') false false true compt t = {true, false}) := by
  set N := at20 (561 / 17791) (by norm_num) (by norm_num) ho hc hc'
  have k := case (compt := compt) N false false true
  have r := (k.level_split (t := t) N.hf.le N.hA.le hc (Or.inl ⟨by norm_num, by rw [heads_counted]; norm_num⟩)).2 (freedom_two N false false)
  rw [floor_true, floor_false] at r
  refine ⟨fun h => r.2.2 h.2 fun h' => absurd h'.1 (not_le.2 h.1), fun h => r.1 ⟨fun h' => ⟨h'.1.trans (by norm_num), h'.2⟩, fun h' => ⟨?_, h'.2⟩⟩⟩
  by_contra h4
  exact h ⟨not_le.1 h4, h'⟩

section Crowd

theorem crowd (h : N.f ≤ N.A) (h' : 3 * (N.e + N.v) < 1 - N.e) : decided N true false two compt t = {true} :=
  for_all (by
    have h1 := N.hf
    have h2 : 3 * (N.e + N.v) * N.f < (1 - N.e) * N.f := mul_lt_mul_of_pos_right h' h1
    have h3 : (1 - N.e) * N.f ≤ (1 - N.e) * N.A := mul_le_mul_of_nonneg_left h (by linarith [N.hev, N.hv])
    unfold Lighter
    rw [heads_crowd]
    exact ⟨h, h2.le.trans h3, Or.inr (h2.trans_le h3)⟩)

theorem crowd_deaths_full (h : N.f = N.A) : decided N true true two compt t = {false} :=
  against_all (by
    have h1 := N.hA
    have h2 := mul_pos N.he h1
    unfold Lighter
    rw [heads_crowd_full, h]
    exact ⟨le_rfl, by linarith, Or.inr (by linarith)⟩)

theorem crowd_split_full (hc : N.cf = N.cA) (h : N.f < N.A) (h' : (1 - N.e) * N.A < 3 * N.f) :
    ((1 - N.A < t ∧ t ≤ 1 - N.f ∧ t ≤ N.o) → decided N true true false compt t = {true}) ∧ (¬ (1 - N.A < t ∧ t ≤ 1 - N.f ∧ t ≤ N.o) → decided N true true false compt t = {true, false}) :=
  split_crowd hc h (by rw [heads_crowd_full]; exact h')

variable {W : World} {C : Contract W} {P B : C.Law} {comp : C.State → W.Being → Prop} {y n e v m f A fs As : ℝ}

theorem crowd_limit (k : Case C comp P B (1 - e + m) (n * (e + v)) y y f A fs As) (hf : 0 ≤ f) (h : f ≤ A) :
    C.Prefers P B ↔ n * (e + v) * f ≤ (1 - e + m) * A := by
  rw [k.prefers_for hf (hf.trans h), and_iff_right h]

theorem crowd_limit_full (k : Case C comp P B (1 - e + m) n y y f A fs As) (hf : 0 ≤ f) (h : f ≤ A) :
    C.Prefers P B ↔ n * f ≤ (1 - e + m) * A := by
  rw [k.prefers_for hf (hf.trans h), and_iff_right h]

theorem five_deaths_full (k : Case C comp P B (1 - 1 / 20) 5 y y 1 1 fs As) : kept C comp t P B = {B} :=
  k.level_against zero_le_one zero_le_one (by unfold Lighter; norm_num)

theorem five_deaths (k : Case C comp P B (1 - 1 / 20) (5 * (1 / 20 + 1 / 20)) y y 1 1 fs As) : kept C comp t P B = {P} :=
  k.level_for zero_le_one zero_le_one (by unfold Lighter; norm_num)

theorem five_shots_full (k : Case C comp P B (1 - 1 / 20) 5 y y shot 1 fs As) : ¬ C.Prefers P B ∧ ¬ C.Prefers B P := by
  rw [k.prefers_for (by norm_num) zero_le_one, k.prefers_against (by norm_num) zero_le_one]
  norm_num

theorem five_shots (k : Case C comp P B (1 - 1 / 20) (5 * (1 / 20 + 1 / 20)) y y shot 1 fs As) : kept C comp t P B = {P} :=
  k.level_for (by norm_num) zero_le_one (by unfold Lighter; norm_num)

theorem deterrence_full : (1 - 1 / 20 + 6.2) * (561 / 17791) < 1 * shot ∧ 1 * shot < (1 - 1 / 20 + 6.3) * (561 / 17791) := by
  norm_num

end Crowd

end Lex.FiveCases
