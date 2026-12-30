import Lex.BareEveryLaw
import Lex.BareKinds

namespace Lex.BareWholeClass

open Finset Filter Contract BareAnyTwo BareLifeFacts BareAcrossModels BareEveryLaw BareKinds
open BareLifeBans (massOf massOf_nonneg)

variable {W : World} {C : Contract W} {α : Type*}

structure ClassFacts (C : Contract W) (G : Finset W.Being) (u v : C.State → W.Being → ℝ) (act : C.State → W.Being → α)
    (victim left : C.State → W.Being → Prop) (lo h D k b : α → ℝ) : Prop where

  harm : ∀ i, 0 < h i

  averted : ∀ i, 0 ≤ D i
  falseUses : ∀ i, 0 ≤ b i

  victims : ∀ s x, victim s x → x ∈ G ∧ v s x ≤ lo (act s x) ∧ v s x + h (act s x) ≤ u s x

  losers : ∀ s x, u s x < v s x → left s x ∧ x ∈ G ∧ lo (act s x) ≤ u s x ∧ v s x ≤ u s x + D (act s x) ∧
    lo (act s x) + h (act s x) ≤ u s x + D (act s x)

  uses : ∀ i, (1 + b i) * massOf C G (fun s x => left s x ∧ act s x = i) ≤ k i * massOf C G (fun s x => victim s x ∧ act s x = i)

  stake : ∀ i, k i * D i ≤ (1 + b i) * h i

section OneComparison

variable {G : Finset W.Being} {u v : C.State → W.Being → ℝ} {act : C.State → W.Being → α} {victim left : C.State → W.Being → Prop}
  {lo h D k b : α → ℝ}

open Classical in

theorem mass_pos {P : C.State → W.Being → Prop} {s : C.State} {x : W.Being} (hx : x ∈ G) (h : P s x) : 0 < massOf C G P := by
  unfold BareLifeBans.massOf
  have nn : ∀ s x, 0 ≤ C.prob s * C.chance x * (if P s x then (1 : ℝ) else 0) := fun s x =>
    mul_nonneg (C.weight_pos s x).le (by split_ifs <;> norm_num)
  exact Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun x _ => nn s x) ⟨s, C.mem_states s,
    Finset.sum_pos' (fun x _ => nn s x) ⟨x, hx, by rw [ite_eq_left h, mul_one]; exact C.weight_pos s x⟩⟩

open Classical in

theorem paid_act (hD : ∀ i, 0 ≤ D i) (hL : ∀ s x, u s x < v s x → left s x) (i : α) :
    BareLifeFacts.paid C G u v (fun s x => if act s x = i then D (act s x) else 0) ≤
      massOf C G (fun s x => left s x ∧ act s x = i) * D i := by
  rw [← sum_const G (fun s x => left s x ∧ act s x = i) (D i)]
  unfold BareLifeFacts.paid
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (C.weight_pos s x).le
  beta_reduce
  by_cases hi : act s x = i
  · by_cases hl : u s x < v s x
    · rw [ite_eq_left hl, ite_eq_left hi, ite_eq_left ⟨hL s x hl, hi⟩, hi]
    · rw [ite_eq_right hl]; split_ifs <;> [exact hD i; exact le_rfl]
  · rw [ite_eq_right hi, ite_self, ite_eq_right fun h => hi h.2]

open Classical in

theorem spared_act (i : α) : sparedSum C G victim (fun s x => if act s x = i then h (act s x) else 0) =
    massOf C G (fun s x => victim s x ∧ act s x = i) * h i := by
  rw [← sum_const G (fun s x => victim s x ∧ act s x = i) (h i)]
  unfold sparedSum
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => ?_
  congr 1
  beta_reduce
  by_cases hi : act s x = i
  · by_cases hv : victim s x
    · rw [ite_eq_left hv, ite_eq_left hi, ite_eq_left ⟨hv, hi⟩, hi]
    · rw [ite_eq_right hv, ite_eq_right fun h => hv h.1]
  · rw [ite_eq_right hi, ite_self, ite_eq_right fun h => hi h.2]

theorem ClassFacts.act_total (F : ClassFacts C G u v act victim left lo h D k b) (i : α) :
    massOf C G (fun s x => left s x ∧ act s x = i) * D i ≤ massOf C G (fun s x => victim s x ∧ act s x = i) * h i := by
  have hb := F.falseUses i
  have e1 := mul_le_mul_of_nonneg_right (F.uses i) (F.averted i)
  have e2 := mul_le_mul_of_nonneg_right (F.stake i) (massOf_nonneg (C := C) G fun s x => victim s x ∧ act s x = i)
  refine le_of_mul_le_mul_left (a := 1 + b i) ?_ (by linarith)
  nlinarith

theorem ClassFacts.act_total_lt (F : ClassFacts C G u v act victim left lo h D k b) {s : C.State} {x : W.Being} (hv : victim s x)
    (hlt : k (act s x) * D (act s x) < (1 + b (act s x)) * h (act s x)) :
    massOf C G (fun s' x' => left s' x' ∧ act s' x' = act s x) * D (act s x) <
      massOf C G (fun s' x' => victim s' x' ∧ act s' x' = act s x) * h (act s x) := by
  have hm : 0 < massOf C G (fun s' x' => victim s' x' ∧ act s' x' = act s x) := mass_pos (F.victims s x hv).1 ⟨hv, rfl⟩
  have hb := F.falseUses (act s x)
  have e1 := mul_le_mul_of_nonneg_right (F.uses (act s x)) (F.averted (act s x))
  have e2 := mul_lt_mul_of_pos_right hlt hm
  refine lt_of_mul_lt_mul_left (a := 1 + b (act s x)) ?_ (by linarith)
  nlinarith

theorem ClassFacts.kinds [DecidableEq α] (F : ClassFacts C G u v act victim left lo h D k b) :
    KindFacts C G u v act lo (fun i => lo i + h i) victim (fun s x => h (act s x)) (fun s x => D (act s x)) where
  line i := by linarith [F.harm i]
  amount s x _ := (F.harm _).le
  spared s x hv := ⟨(F.victims s x hv).2.1, (F.victims s x hv).2.2, by linarith [(F.victims s x hv).2.1]⟩
  pays s x hl := (F.losers s x hl).2
  total i := by
    have h1 := (paid_act (C := C) (G := G) (act := act) F.averted (fun s x hl => (F.losers s x hl).1) i).trans (F.act_total i)
    rw [← spared_act (C := C) (G := G) (act := act) (h := h)] at h1
    convert h1

theorem ClassFacts.prefers (F : ClassFacts C G u v act victim left lo h D k b) : PrefersP C u v := by
  classical exact F.kinds.prefers

theorem ClassFacts.superior (F : ClassFacts C G u v act victim left lo h D k b)
    (one : ∃ s x, victim s x ∧ k (act s x) * D (act s x) < (1 + b (act s x)) * h (act s x)) : SuperiorP C u v := by
  classical
  obtain ⟨s, x, hv, hlt⟩ := one
  refine F.kinds.superior (Or.inl ⟨act s x, ?_⟩)
  have h1 := (paid_act (C := C) (G := G) (act := act) F.averted (fun s x hl => (F.losers s x hl).1) (act s x)).trans_lt
    (F.act_total_lt hv hlt)
  rw [← spared_act (C := C) (G := G) (act := act) (h := h)] at h1
  convert h1

end OneComparison

def ClassLevels (α : Type*) (C : Contract W) (u v : C.State → W.Being → ℝ) : Prop :=
  ∃ (G : Finset W.Being) (act : C.State → W.Being → α) (victim left : C.State → W.Being → Prop) (lo h D k b : α → ℝ),
    ClassFacts C G u v act victim left lo h D k b ∧
      ∃ s x, victim s x ∧ k (act s x) * D (act s x) < (1 + b (act s x)) * h (act s x)

theorem ClassLevels.superior {u v : C.State → W.Being → ℝ} (F : ClassLevels α C u v) : SuperiorP C u v := by
  obtain ⟨G, act, victim, left, lo, h, D, k, b, F, one⟩ := F
  exact F.superior one

theorem class_banned {lB lP : C.Law} (F : ClassLevels α C (C.welfare lB) (C.welfare lP)) :
    C.Superior lB lP ∧ (lB ∈ C.feasible → ¬ C.Justified lP) :=
  have h : C.Superior lB lP := F.superior
  ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem class_banned_averaged {cap : W.Being → Prop} {lB lP : C.Law}
    (F : ClassLevels α C (C.apgProfile cap (C.welfare lB)) (C.apgProfile cap (C.welfare lP))) :
    C.SuperiorAPG cap lB lP ∧ (lB ∈ C.feasible → ¬ C.JustifiedAPG cap lP) :=
  have h : C.SuperiorAPG cap lB lP := F.superior
  ⟨h, fun hf hj => hj.2 lB hf h⟩

section EveryLaw

variable {acts : C.Law → Set α}

theorem no_part_permitted (h : ∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' = ∅ ∧
      ClassLevels α C (C.welfare l') (C.welfare l)) :
    (∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' = ∅ ∧ C.Superior l' l) ∧
      NoneKept C (fun l => (acts l).Nonempty) ∧ RuleIdle C (fun l => (acts l).Nonempty) :=
  ⟨fun l hl hp => let ⟨l', hl', h0, F⟩ := h l hl hp; ⟨l', hl', h0, F.superior⟩,
    none_of_beaten fun l hl hp => let ⟨l', hl', _, F⟩ := h l hl hp; ⟨l', hl', F.superior⟩,
    rule_idle_of_beaten fun l hl hp => let ⟨l', hl', h0, F⟩ := h l hl hp
      ⟨l', hl', by rw [h0]; exact Set.not_nonempty_empty, F.superior⟩⟩

theorem no_part_permitted_averaged {cap : W.Being → Prop} (h : ∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' = ∅ ∧
      ClassLevels α C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l))) :
    (∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' = ∅ ∧ C.SuperiorAPG cap l' l) ∧
      NoneKeptAveraged C cap (fun l => (acts l).Nonempty) ∧ RuleIdleAveraged C cap (fun l => (acts l).Nonempty) :=
  ⟨fun l hl hp => let ⟨l', hl', h0, F⟩ := h l hl hp; ⟨l', hl', h0, F.superior⟩,
    none_of_beaten_averaged fun l hl hp => let ⟨l', hl', _, F⟩ := h l hl hp; ⟨l', hl', F.superior⟩,
    rule_idle_of_beaten_averaged fun l hl hp => let ⟨l', hl', h0, F⟩ := h l hl hp
      ⟨l', hl', by rw [h0]; exact Set.not_nonempty_empty, F.superior⟩⟩

end EveryLaw

section OneByOne

variable {acts : C.Law → Finset α}

theorem descend {R : C.Law → C.Law → Prop} (trans : ∀ {l₁ l₂ l₃}, R l₁ l₂ → R l₂ l₃ → R l₁ l₃)
    (h : ∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' ⊂ acts l ∧ R l' l) :
    ∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l₀ ∈ C.feasible, acts l₀ = ∅ ∧ R l₀ l := by
  have key : ∀ n, ∀ l ∈ C.feasible, (acts l).card = n → (acts l).Nonempty → ∃ l₀ ∈ C.feasible, acts l₀ = ∅ ∧ R l₀ l := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hl hn hp
      obtain ⟨l', hl', hs, hR⟩ := h l hl hp
      rcases (acts l').eq_empty_or_nonempty with h0 | h0
      · exact ⟨l', hl', h0, hR⟩
      · obtain ⟨l₀, h1, h2, h3⟩ := ih _ (hn ▸ Finset.card_lt_card hs) l' hl' rfl h0
        exact ⟨l₀, h1, h2, trans h3 hR⟩
  exact fun l hl => key _ l hl rfl

theorem class_one_by_one (h : ∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' ⊂ acts l ∧
      ActFacts C l' l (· < ·)) :
    (∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l₀ ∈ C.feasible, acts l₀ = ∅ ∧ C.Superior l₀ l) ∧
      NoneKept C (fun l => (acts l).Nonempty) ∧ RuleIdle C (fun l => (acts l).Nonempty) := by
  have key := descend (C := C) (acts := acts) (R := fun l l' => C.Superior l l') (fun h1 h2 => superior_trans h1 h2)
    fun l hl hp => let ⟨l', hl', hs, F⟩ := h l hl hp; ⟨l', hl', hs, F.superior⟩
  exact ⟨key, none_of_beaten fun l hl hp => let ⟨l₀, h1, _, h3⟩ := key l hl hp; ⟨l₀, h1, h3⟩,
    rule_idle_of_beaten fun l hl hp => let ⟨l₀, h1, h2, h3⟩ := key l hl hp
      ⟨l₀, h1, by rw [h2]; exact Finset.not_nonempty_empty, h3⟩⟩

theorem class_one_by_one_averaged {cap : W.Being → Prop} (h : ∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l' ∈ C.feasible, acts l' ⊂ acts l ∧
      ActLevels C (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l)) (· < ·)) :
    (∀ l ∈ C.feasible, (acts l).Nonempty → ∃ l₀ ∈ C.feasible, acts l₀ = ∅ ∧ C.SuperiorAPG cap l₀ l) ∧
      NoneKeptAveraged C cap (fun l => (acts l).Nonempty) ∧ RuleIdleAveraged C cap (fun l => (acts l).Nonempty) := by
  have key := descend (C := C) (acts := acts) (R := fun l l' => C.SuperiorAPG cap l l')
    (fun h1 h2 => CoreOD.superiorP_trans h1 h2) fun l hl hp => let ⟨l', hl', hs, F⟩ := h l hl hp; ⟨l', hl', hs, F.superior⟩
  exact ⟨key, none_of_beaten_averaged fun l hl hp => let ⟨l₀, h1, _, h3⟩ := key l hl hp; ⟨l₀, h1, h3⟩,
    rule_idle_of_beaten_averaged fun l hl hp => let ⟨l₀, h1, h2, h3⟩ := key l hl hp
      ⟨l₀, h1, by rw [h2]; exact Finset.not_nonempty_empty, h3⟩⟩

end OneByOne

section Models

open RulesAbove

theorem class_across_models {S : Set PairModel}
    (each : ∀ M ∈ S, ∃ (G : Finset M.W.Being) (act : M.C.State → M.W.Being → α) (victim left : M.C.State → M.W.Being → Prop)
      (lo h D k b : α → ℝ), ClassFacts M.C G (M.C.welfare M.lB) (M.C.welfare M.lP) act victim left lo h D k b)
    (one : ∃ M ∈ S, ClassLevels α M.C (M.C.welfare M.lB) (M.C.welfare M.lP)) :
    PairModel.PermRejected S ∧ ¬ PairModel.BanRejected S ∧ ∀ M ∈ S, M.C.Prefers M.lB M.lP ∧ ¬ M.DeepSplit := by
  have hp : ∀ M ∈ S, M.C.Prefers M.lB M.lP := fun M hM => by
    obtain ⟨G, act, victim, left, lo, h, D, k, b, F⟩ := each M hM
    exact F.prefers
  obtain ⟨M, hM, F⟩ := one
  have hr : PairModel.PermRejected S := ⟨hp, M, hM, (class_banned F).1.2⟩
  exact ⟨hr, PairModel.ban_only hr, fun M hM => ⟨hp M hM, fun ⟨_, _, _, _, _, hnet⟩ => PairModel.not_prefers_of_net hnet (hp M hM)⟩⟩

theorem no_part_permitted_across_models {ι : Type*} {W : ι → World} {C : ∀ i, Contract (W i)} {acts : ∀ i, (C i).Law → Set α}
    (h : ∀ i, ∀ l ∈ (C i).feasible, (acts i l).Nonempty → ∃ l' ∈ (C i).feasible, acts i l' = ∅ ∧
      ClassLevels α (C i) ((C i).welfare l') ((C i).welfare l)) :
    ∀ i, (∀ l ∈ (C i).feasible, (acts i l).Nonempty → ∃ l' ∈ (C i).feasible, acts i l' = ∅ ∧ (C i).Superior l' l) ∧
      NoneKept (C i) (fun l => (acts i l).Nonempty) ∧ RuleIdle (C i) (fun l => (acts i l).Nonempty) :=
  fun i => no_part_permitted (h i)

theorem class_one_by_one_across_models {ι : Type*} {W : ι → World} {C : ∀ i, Contract (W i)} {acts : ∀ i, (C i).Law → Finset α}
    (h : ∀ i, ∀ l ∈ (C i).feasible, (acts i l).Nonempty → ∃ l' ∈ (C i).feasible, acts i l' ⊂ acts i l ∧
      ActFacts (C i) l' l (· < ·)) :
    ∀ i, (∀ l ∈ (C i).feasible, (acts i l).Nonempty → ∃ l' ∈ (C i).feasible, acts i l' = ∅ ∧ (C i).Superior l' l) ∧
      NoneKept (C i) (fun l => (acts i l).Nonempty) ∧ RuleIdle (C i) (fun l => (acts i l).Nonempty) :=
  fun i => class_one_by_one (h i)

end Models

section Numbers

open SmallTable CoreOD

def acting (l : Bool × Bool) (s : Fin 3) (x : Fin 5) : ℝ :=
  if s = 2 then (if x = 3 then (if l.2 then -10 else 20) else if x = 4 then (if l.2 then 20 else -5) else 20)
  else if x = 1 then (if l.1 then 0 else 5) else if s = 0 ∧ x = 2 then (if l.1 then 9 else 3) else 20

def permitted (l : Bool × Bool) : Finset Bool := Finset.univ.filter fun a => if a then l.1 = true else l.2 = true

theorem mass_any {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} (P : Fin 3 → Fin 5 → Prop) [∀ s b, Decidable (P s b)] :
    massOf (mk w) Finset.univ P = ∑ s : Fin 3, ∑ b : Fin 5, if P s b then (1 : ℝ) else 0 := by
  unfold BareLifeBans.massOf
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : (mk w).prob s * (mk w).chance b = 1 := by show (1 : ℝ) * 1 = 1; norm_num
  rw [h1, one_mul]
  by_cases hc : P s b
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem both_facts : ClassLevels Bool (mk acting) ((mk acting).welfare (false, false)) ((mk acting).welfare (true, true)) := by
  classical
  refine ⟨Finset.univ, fun (s : Fin 3) _ => ![true, true, false] s, fun (s : Fin 3) (x : Fin 5) => (s ≠ 2 ∧ x = 1) ∨ (s = 2 ∧ x = 3),
    fun (s : Fin 3) (x : Fin 5) => (s = 0 ∧ x = 2) ∨ (s = 2 ∧ x = 4), fun a => if a then 0 else -10, fun a => if a then 5 else 30,
    fun a => if a then 6 else 25, fun _ => 1, fun a => if a then 1 else 0, ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun s x h => ?_,
    fun s x h => ?_, fun a => ?_, fun a => ?_⟩, (0 : Fin 3), (1 : Fin 5), by decide, by norm_num⟩
  · cases a <;> norm_num
  · cases a <;> norm_num
  · cases a <;> norm_num
  · refine ⟨Finset.mem_univ _, ?_⟩
    show acting (true, true) s x ≤ (if (![true, true, false] : Fin 3 → Bool) s then 0 else -10) ∧
      acting (true, true) s x + (if (![true, true, false] : Fin 3 → Bool) s then 5 else 30) ≤ acting (false, false) s x
    revert h
    fin_cases s <;> fin_cases x <;> norm_num [acting]
  · have h : acting (false, false) s x < acting (true, true) s x := h
    show ((s = 0 ∧ x = 2) ∨ (s = 2 ∧ x = 4)) ∧ x ∈ Finset.univ ∧ (if (![true, true, false] : Fin 3 → Bool) s then 0 else -10) ≤ acting (false, false) s x ∧
      acting (true, true) s x ≤ acting (false, false) s x + (if (![true, true, false] : Fin 3 → Bool) s then 6 else 25) ∧
      (if (![true, true, false] : Fin 3 → Bool) s then 0 else -10) + (if (![true, true, false] : Fin 3 → Bool) s then 5 else 30) ≤
        acting (false, false) s x + (if (![true, true, false] : Fin 3 → Bool) s then 6 else 25)
    revert h
    fin_cases s <;> fin_cases x <;> norm_num [acting]
  · rw [mass_any, mass_any]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    cases a <;> norm_num [Fin.ext_iff]
  · cases a <;> norm_num

example : (mk acting).Superior (false, false) (true, true) := (class_banned both_facts).1

theorem strike_torture (q : Bool) : ActFacts (mk acting) (false, q) (true, q) (· < ·) := by
  classical
  refine ⟨Finset.univ, fun (s : Fin 3) (x : Fin 5) => s ≠ 2 ∧ x = 1, fun (s : Fin 3) (x : Fin 5) => s = 0 ∧ x = 2, 0, 5, 6, 1, 1,
    by norm_num, by norm_num, by norm_num, fun s x h => ⟨Finset.mem_univ _, ?_⟩, fun s x h => ?_, ⟨(0 : Fin 3), (1 : Fin 5), by decide⟩,
    ?_, by norm_num⟩
  · show acting (true, q) s x ≤ 0 ∧ acting (true, q) s x + 5 ≤ acting (false, q) s x
    revert h
    fin_cases s <;> fin_cases x <;> norm_num [acting]
  · have h : acting (false, q) s x < acting (true, q) s x := h
    show (s = 0 ∧ x = 2) ∧ x ∈ Finset.univ ∧ 0 ≤ acting (false, q) s x ∧ acting (true, q) s x ≤ acting (false, q) s x + 6 ∧
      0 + 5 ≤ acting (false, q) s x + 6
    revert h
    fin_cases s <;> fin_cases x <;> norm_num [acting]
  · rw [mass_any, mass_any]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num [Fin.ext_iff]

theorem strike_killing (p : Bool) : ActFacts (mk acting) (p, false) (p, true) (· < ·) := by
  classical
  refine ⟨Finset.univ, fun (s : Fin 3) (x : Fin 5) => s = 2 ∧ x = 3, fun (s : Fin 3) (x : Fin 5) => s = 2 ∧ x = 4, -10, 30, 25, 1, 0,
    by norm_num, by norm_num, by norm_num, fun s x h => ⟨Finset.mem_univ _, ?_⟩, fun s x h => ?_, ⟨(2 : Fin 3), (3 : Fin 5), by decide⟩,
    ?_, by norm_num⟩
  · show acting (p, true) s x ≤ -10 ∧ acting (p, true) s x + 30 ≤ acting (p, false) s x
    revert h
    fin_cases s <;> fin_cases x <;> norm_num [acting]
  · have h : acting (p, false) s x < acting (p, true) s x := h
    show (s = 2 ∧ x = 4) ∧ x ∈ Finset.univ ∧ -10 ≤ acting (p, false) s x ∧ acting (p, true) s x ≤ acting (p, false) s x + 25 ∧
      -10 + 30 ≤ acting (p, false) s x + 25
    revert h
    fin_cases s <;> fin_cases x <;> norm_num [acting]
  · rw [mass_any, mass_any]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num [Fin.ext_iff]

theorem strike_one (l : Bool × Bool) (hp : (permitted l).Nonempty) :
    ∃ l' : Bool × Bool, permitted l' ⊂ permitted l ∧ ActFacts (mk acting) l' l (· < ·) := by
  obtain ⟨p, q⟩ := l
  cases p
  · cases q
    · exact absurd hp (by decide)
    · exact ⟨(false, false), by decide, strike_killing false⟩
  · exact ⟨(false, q), by revert q; decide, strike_torture q⟩

example : NoneKept (mk acting) (fun l => (permitted l).Nonempty) ∧ RuleIdle (mk acting) (fun l => (permitted l).Nonempty) :=
  (class_one_by_one (C := mk acting) (acts := permitted) fun l _ hp =>
    let ⟨l', h1, h2⟩ := strike_one l hp; ⟨l', Set.mem_univ _, h1, h2⟩).2

example (cap : Fin 5 → Prop) : NoneKeptAveraged (mk acting) cap (fun l => (permitted l).Nonempty) :=
  (class_one_by_one_averaged (C := mk acting) (acts := permitted) fun l _ hp => by
    obtain ⟨l', h1, h2⟩ := strike_one l hp
    refine ⟨l', Set.mem_univ _, h1, ?_⟩
    rw [apgProfile_of_sep (table_sep acting), apgProfile_of_sep (table_sep acting)]
    exact actFacts_iff.1 h2).2.1

def two (l : Bool) : Fin 3 → Fin 5 → ℝ := acting (!l, !l)

example : NoneKept (mk two) (fun l => (permitted (!l, !l) : Set Bool).Nonempty) :=
  (no_part_permitted (C := mk two) (α := Bool) (acts := fun l => (permitted (!l, !l) : Set Bool)) fun l _ hp => by
    change Bool at l
    cases l
    · refine ⟨true, Set.mem_univ _, by simp [permitted], ?_⟩
      obtain ⟨G, act, victim, left, lo, h, D, k, b, ⟨h1, h2, h3, h4, h5, h6, h7⟩, one⟩ := both_facts
      exact ⟨G, act, victim, left, lo, h, D, k, b, ⟨h1, h2, h3, h4, h5, h6, h7⟩, one⟩
    · exact absurd hp (by simp [permitted])).2.1

example : RulesAbove.PairModel.PermRejected {⟨_, mk acting, (true, true), (false, false)⟩} :=
  (class_across_models (α := Bool) (S := {⟨_, mk acting, (true, true), (false, false)⟩}) (fun M hM => by
    subst hM
    obtain ⟨G, act, victim, left, lo, h, D, k, b, F, -⟩ := both_facts
    exact ⟨G, act, victim, left, lo, h, D, k, b, F⟩) ⟨_, rfl, both_facts⟩).1

example (cap : Fin 5 → Prop) : (mk acting).SuperiorAPG cap (false, false) (true, true) :=
  (class_banned_averaged (α := Bool) (by
    rw [apgProfile_of_sep (table_sep acting), apgProfile_of_sep (table_sep acting)]
    exact both_facts)).1

end Numbers

end Lex.BareWholeClass
