import Lex.BareOrderDoubt
import Lex.BareDoubt

namespace Lex.BareDoubtBans

open Finset Filter Contract MinCascade BareOrderDoubt BareDoubt
open Lex.BareOrderDoubt.Model

theorem clean_record (n : ℕ) {α : ℝ} (hα : α < 1) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ α ≤ (1 - ε) ^ n := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set ε : ℝ := min 1 ((1 - α) / (n + 1)) with he
  have h0 : 0 < ε := lt_min one_pos (div_pos (by linarith) hn)
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε * (n + 1) ≤ 1 - α := (le_div_iff₀ hn).1 (min_le_right _ _)
  refine ⟨ε, h0, h1, ?_⟩
  have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) n
  rw [← sub_eq_add_neg] at h3
  nlinarith

noncomputable def pEps (ε : ℝ) (θ : Bool) (s : Fin 3) : ℝ :=
  if θ then (if s = 0 then ε else if s = 1 then 1 - ε else 0) else if s = 1 then 1 else 0

theorem any_chance {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (F R : Bool → Prop) (hF : ∀ l, F l) (hR : ∀ l, R l) (t : ℝ) :
    orderX (cG le_rfl) {true, false} (pEps ε) F R t {true, false} = {true} := by
  have hp : ∀ θ ∈ ({true, false} : Finset Bool), ∀ s, 0 ≤ pEps ε θ s := fun θ _ s => by
    unfold pEps; split_ifs <;> linarith
  have hs : 0 < pEps ε true 0 := by simpa [pEps] using h0
  refine goods_alone (C := cG le_rfl) (k := 8) hp (fun s b => ?_) ⟨true, by simp, (0 : Fin 3), hs, (0 : Fin 5), ?_⟩
    (fun s b h => ?_) ⟨true, by simp, (0 : Fin 3), hs, (0 : Fin 5), ?_, ?_⟩ (hF _) fun _ => hR _
  · show dG 0 true s b ≤ dG 0 false s b
    have e : dG 0 true s b = 0 := by simp [dG]
    rw [e]; unfold dG; split_ifs <;> norm_num
  · show dG 0 true 0 0 < dG 0 false 0 0
    norm_num [dG]
  · change gG true s b - dG 0 true s b < gG false s b - dG 0 false s b at h
    show 8 ≤ gG true s b - dG 0 true s b
    by_cases h2 : b = 0
    · subst h2; by_cases h3 : s = 0 <;> norm_num [gG, dG, h3] at h
    · by_cases h3 : b = 1 <;> norm_num [gG, dG, h2, h3]
  · show gG false 0 0 - dG 0 false 0 0 < 8
    norm_num [gG, dG]
  · show gG false 0 0 - dG 0 false 0 0 < gG true 0 0 - dG 0 true 0 0
    norm_num [gG, dG]

noncomputable def gM (_ : Bool) (_ : Fin 3) (_ : Fin 5) : ℝ := 6

noncomputable def dM (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 1 then 5 / 2 else 0) else if b = 0 ∨ b = 2 ∨ b = 3 then 1 else 0

noncomputable abbrev cM : Contract Lex.Checks.TwoOffices.world :=
  tab gM dM (fun l s b => by unfold gM; norm_num) fun l s b => by unfold dM; split_ifs <;> norm_num

noncomputable def pM (_ : Unit) (_ : Fin 3) : ℝ := 1 / 3

theorem more_spared_can_fall (F R : Bool → Prop) (hF : F false) (hR : R false) :
    (5 / 2 : ℝ) < 1 + 1 + 1 ∧ true ∉ orderX cM {()} pM F R 5 {true, false} := by
  refine ⟨by norm_num, fun h => h.2 false (Or.inr rfl)
    ⟨fun P hP _ => ?_, FloorX cM {()} pM 5, by simp, ?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · intro m hm h
      rcases hm with rfl | hm
      · obtain ⟨T, hT⟩ := h.1.exists
        have := hT () (mem_singleton_self _) _ (chooser_min (-1))
        rw [val_tab, val_tab] at this
        simp [negS, dM, pM] at this
        norm_num at this
      · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h (not_supX_self _)
    · exact hF
    · exact hR
    · intro θ _ s _ b
      show 5 ≤ gM false s b - dM false s b
      simp only [gM, dM, Bool.false_eq_true, ite_false]; split_ifs <;> norm_num
  · intro θ _ s _ b
    show 5 ≤ gM false s b - dM false s b
    simp only [gM, dM, Bool.false_eq_true, ite_false]; split_ifs <;> norm_num
  · intro h
    have := h () (mem_singleton_self _) (0 : Fin 3) (by norm_num [pM]) (1 : Fin 5)
    change (5 : ℝ) ≤ gM true 0 1 - dM true 0 1 at this
    norm_num [gM, dM] at this

section General

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {F R : C.Law → Prop} {t : ℝ}

theorem ban_dropped {S : Set C.Law} {ban old : C.Law} (ho : old ∈ S) (hF : F old) (hF' : ¬ F ban)
    (hs : ¬ SufferX C A p S ban) (hR : R old) (hf : FloorX C A p t old) : ban ∉ orderX C A p F R t S := fun h => by
  refine h.2 old ho ⟨fun P hP h1 => ?_, F, by simp, hF, hF'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [absurd h1 hs, hF, hR, hf]

theorem old_kept {S : Set C.Law} {old : C.Law} (ho : old ∈ S) (hF : F old) (hR : R old) (hf : FloorX C A p t old)
    (h : ∀ m ∈ S, SufferX C A p S m → ¬ F m) : old ∈ orderX C A p F R t S := by
  refine ⟨ho, fun m hm hd => ?_⟩
  obtain ⟨h1, P, hP, h2, h3⟩ := hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [h m hm h2 (h1 F (by simp) hF), h3 hF, h3 hR, h3 hf]

theorem painless_ban_kept {ban old : C.Law} (hs : ∀ s b, C.suffering ban s b = C.suffering old s b) (hF : F ban)
    (hR : R old → R ban) (hf : FloorX C A p t old → FloorX C A p t ban) : ban ∈ orderX C A p F R t {ban, old} := by
  have h0 : negS C old = negS C ban := by funext s b; exact congrArg Neg.neg (hs s b).symm
  refine ⟨Or.inl rfl, fun m hm hd => ?_⟩
  rcases hm with rfl | hm
  · obtain ⟨-, P, -, h3, h4⟩ := hd; exact h4 h3
  · rw [Set.mem_singleton_iff.1 hm] at hd
    obtain ⟨-, P, hP, h3, h4⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · refine h4 fun m hm h => ?_
      rcases hm with rfl | hm
      · exact absurd h (not_supX_self _)
      · rw [Set.mem_singleton_iff.1 hm, h0] at h; exact absurd h (not_supX_self _)
    exacts [h4 hF, h4 (hR h3), h4 (hf h3)]

theorem ban_kept_total {ban old : C.Law} (hF : F ban) (hR : R old → R ban) (hf : FloorX C A p t old → FloorX C A p t ban)
    (hs : ∃ θ ∈ A, ∀ᶠ T in atTop, val C (p θ) T id (negS C old) < val C (p θ) T id (negS C ban)) :
    ban ∈ orderX C A p F R t {ban, old} := by
  have hn : ¬ SupX C A p (negS C old) (negS C ban) := fun h => by
    obtain ⟨θ, hθ, h1⟩ := hs
    obtain ⟨T, h2, h3⟩ := (h1.and h.1).exists
    exact absurd (h3 θ hθ id chooser_id) (not_le.2 h2)
  refine ⟨Or.inl rfl, fun m hm hd => ?_⟩
  rcases hm with rfl | hm
  · obtain ⟨-, P, -, h3, h4⟩ := hd; exact h4 h3
  · rw [Set.mem_singleton_iff.1 hm] at hd
    obtain ⟨-, P, hP, h3, h4⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · refine h4 fun m hm h => ?_
      rcases hm with rfl | hm
      · exact absurd h (not_supX_self _)
      · rw [Set.mem_singleton_iff.1 hm] at h; exact absurd h hn
    exacts [h4 hF, h4 (hR h3), h4 (hf h3)]

theorem nobody_deeper_fails {mild deep : C.Law} {s₀ : C.State} {b₀ : W.Being}
    (h : ∀ s b, C.suffering deep s b ≤ C.suffering mild s₀ b₀) (k : ℝ) :
    ¬ ((∀ s b, C.suffering mild s b ≤ k) ∧ ∃ s b, k < C.suffering deep s b) := by
  rintro ⟨h1, s, b, h2⟩
  linarith [h s b, h1 s₀ b₀]

end General

theorem averaged_rejects : (10 : ℝ) - 10 < 6 - 1 ∧
    (∀ t, (1 : ℝ) * (min 10 t - min (10 - 1 / 100 * 10) t) ≤ 1 * (min 6 t - min (6 - 1) t)) ∧
      (1 : ℝ) * (min 10 10 - min (10 - 1 / 100 * 10) 10) < 1 * (min 6 10 - min (6 - 1) 10) := by
  refine ⟨by norm_num, (two_losers_iff one_pos one_pos (by norm_num) one_pos).2 ⟨by norm_num, ?_⟩, by norm_num⟩
  rw [min_eq_left (by norm_num)]; norm_num

theorem averaged_last_day_fails : (∀ t, (1 : ℝ) * (min 4 t - min (4 - 1) t) ≤ 1 * (min 5 t - min (5 - 4) t)) ∧
    ¬ ∀ t, (1 : ℝ) * (min 4 t - min (4 - 1 / 10 * 1) t) ≤ 1 * (min 5 t - min (5 - 1 / 10 * 4) t) := by
  constructor
  · refine (two_losers_iff one_pos one_pos one_pos (by norm_num)).2 ⟨by norm_num, ?_⟩
    rw [min_eq_right (by norm_num)]; norm_num
  · intro h
    have := h 4
    norm_num at this

theorem averaged_ok {v u y f x h q : ℝ} (hv : 0 < v) (hu : 0 < u) (hf : 0 < f) (hh : 0 < h) (hq : 0 < q) (hq1 : q ≤ 1)
    (hxy : x ≤ y) (hr : ∀ t, v * (min y t - min (y - f) t) ≤ u * (min x t - min (x - h) t)) (t : ℝ) :
    v * (min y t - min (y - q * f) t) ≤ u * (min x t - min (x - q * h) t) := by
  obtain ⟨h1, h2⟩ := (two_losers_iff hv hu hf hh).1 hr
  have h3 : v * f ≤ u * h := h2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hu.le)
  refine (two_losers_iff hv hu (mul_pos hq hf) (mul_pos hq hh)).2 ⟨?_, ?_⟩ t
  · nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hxy)]
  · rw [min_eq_left (by linarith)]
    nlinarith

end Lex.BareDoubtBans
