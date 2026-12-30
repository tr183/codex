import Lex.BareDoubtBans

namespace Lex.BareBanReplaced

open Finset Filter Contract MinCascade BareOrderDoubt BareDoubt BareDoubtBans
open Lex.BareOrderDoubt.Model
open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

section General

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {F R : C.Law → Prop} {t : ℝ}
  {S : Set C.Law}

theorem ban_dropped_by {ban third : C.Law} (h3 : third ∈ S) (hs : SufferX C A p S ban → SufferX C A p S third)
    (hF : F ban → F third) (hR : R ban → R third) (hf : FloorX C A p t third) (hf' : ¬ FloorX C A p t ban) :
    ban ∉ orderX C A p F R t S := fun h => by
  refine h.2 third h3 ⟨fun P hP h1 => ?_, _, by simp, hf, hf'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [hs h1, hF h1, hR h1, hf]

theorem old_stays {old : C.Law} (ho : old ∈ S) (hF : F old) (h : ∀ m ∈ S, F m → m = old) : old ∈ orderX C A p F R t S := by
  refine ⟨ho, fun m hm hd => ?_⟩
  obtain rfl := h m hm (hd.1 F (by simp) hF)
  obtain ⟨-, P, -, h2, h3⟩ := hd
  exact h3 h2

theorem reasons {ban : C.Law} (hb : ban ∈ S) (h : ban ∉ orderX C A p F R t S) :
    ∃ m ∈ S, (F m ∧ ¬ F ban) ∨ (SufferX C A p S m ∧ ¬ SufferX C A p S ban) ∨ (R m ∧ ¬ R ban) ∨
      (FloorX C A p t m ∧ ¬ FloorX C A p t ban) := by
  by_contra hn
  push Not at hn
  refine h ⟨hb, fun m hm hd => ?_⟩
  obtain ⟨-, P, hP, h2, h3⟩ := hd
  obtain ⟨n1, n2, n3, n4⟩ := hn m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [h3 (n2 h2), h3 (n1 h2), h3 (n3 h2), h3 (n4 h2)]

theorem old_back {ban old : C.Law} (hb : ban ∈ S) (ho : old ∈ orderX C A p F R t S) (h : ban ∉ orderX C A p F R t S)
    (hsu : ¬ SufferX C A p S old) (hR : R old → R ban) (hf : FloorX C A p t old → FloorX C A p t ban) :
    ¬ SufferX C A p S ban ∨ ∃ m ∈ S, (R m ∧ ¬ R ban) ∨ (FloorX C A p t m ∧ ¬ FloorX C A p t ban) := by
  by_contra hn
  push Not at hn
  obtain ⟨hs, hn⟩ := hn
  refine h ⟨hb, fun m hm hd => ?_⟩
  obtain ⟨h1, P, hP, h2, h3⟩ := hd
  have hsm : SufferX C A p S m := h1 _ (by simp) hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h3 hs
  · refine ho.2 m hm ⟨fun Q hQ hq => ?_, SufferX C A p S, by simp, hsm, hsu⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    exacts [hsm, h2, h1 _ (by simp) (hR hq), h1 _ (by simp) (hf hq)]
  · exact h3 ((hn m hm).1 h2)
  · exact h3 ((hn m hm).2 h2)

end General

noncomputable def g3 (l : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then 3 else if b = 1 then (if l = 0 then 9 else if l = 1 then 6 else 9 / 2) else if b = 2 then
    (if l = 2 then 1 else 0) else 9

noncomputable def d3 (l : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∧ l = 0 then 2 else 0

theorem g3_nonneg (l b) : 0 ≤ g3 l b := by unfold g3; split_ifs <;> norm_num

theorem d3_nonneg (l b) : 0 ≤ d3 l b := by unfold d3; split_ifs <;> norm_num

noncomputable abbrev c3 : Contract world :=
  Assemble.assemble (Fin 3) Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l _ b => g3 l b - d3 l b
      suffering := fun l _ b => d3 l b
      share := fun l _ b => g3 l b
      good := fun _ x _ => x
      env := fun l _ _ _ => ∑ c : Fin 5, g3 l c
      use := fun l _ _ _ => ∑ c : Fin 5, g3 l c
      regen := fun _ x => 2 * x
      suffering_nonneg := fun _ _ _ => d3_nonneg _ _
      suffering_sentient := fun _ _ _ h => absurd trivial h
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      good_mono_env := fun _ _ _ _ _ => le_rfl
      use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => g3_nonneg _ _
      env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => g3_nonneg _ _
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := fun _ _ _ => g3_nonneg _ _
      budget := fun _ _ _ _ s _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => g3_nonneg _ _ }

noncomputable def p3 (_ : Unit) (s : Fin 3) : ℝ := if s = 0 then 1 else 0

theorem p3_nonneg : ∀ θ ∈ ({()} : Finset Unit), ∀ s, 0 ≤ p3 θ s := fun _ _ s => by unfold p3; split_ifs <;> norm_num

theorem val_c3 (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) :
    val c3 (p3 ()) T φ v = φ (v 0 0) + φ (v 0 1) + φ (v 0 2) + φ (v 0 3) + φ (v 0 4) := by
  unfold BareOrderDoubt.val
  rw [Checks.TwoOffices.upto_eq T]
  have h : ∀ (s : Fin 3) (b : Fin 5), p3 () s * c3.chance b * φ (v s b) = p3 () s * φ (v s b) := fun s b => by
    show p3 () s * (1 : ℝ) * φ _ = _
    rw [mul_one]
  refine (sum_congr rfl fun s _ => sum_congr rfl fun b _ => h s b).trans ?_
  show ∑ s : Fin 3, ∑ b : Fin 5, p3 () s * φ (v s b) = _
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]
  simp [p3]

theorem val_w3 (l : Fin 3) (T : ℕ) (φ : ℝ → ℝ) : val c3 (p3 ()) T φ (c3.welfare l) =
    if l = 0 then φ 1 + φ 9 + φ 0 + φ 9 + φ 9 else if l = 1 then φ 3 + φ 6 + φ 0 + φ 9 + φ 9
      else φ 3 + φ (9 / 2) + φ 1 + φ 9 + φ 9 := by
  refine (val_c3 T φ _).trans ?_
  fin_cases l <;> simp [g3, d3] <;> norm_num

theorem val_s3 (l : Fin 3) (T : ℕ) (φ : ℝ → ℝ) : val c3 (p3 ()) T φ (negS c3 l) =
    (if l = 0 then φ (-2) else φ 0) + φ 0 + φ 0 + φ 0 + φ 0 := by
  refine (val_c3 T φ _).trans ?_
  fin_cases l <;> simp [d3, negS]

theorem no_beats {l l' : Fin 3} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ T, val c3 (p3 ()) T φ (c3.welfare l) < val c3 (p3 ()) T φ (c3.welfare l')) :
    ¬ AdmittedPriors.Beats c3 {()} p3 l l' := fun hB => by
  obtain ⟨T, hT⟩ := hB.1.exists
  exact absurd (hT () (mem_singleton_self _) φ hφ) (not_le.2 (h T))

theorem check2 (F R : Fin 3 → Prop) (hF0 : F 0) (hF1 : ¬ F 1) (hF2 : ¬ F 2) (hR : ∀ l, R l) :
    (∀ l l' : Fin 3, ¬ AdmittedPriors.Beats c3 {()} p3 l l') ∧ (∀ s b, c3.suffering 2 s b = c3.suffering 1 s b) ∧
      1 ∉ orderX c3 {()} p3 F R 1 Set.univ ∧ 0 ∈ orderX c3 {()} p3 F R 1 Set.univ ∧
        2 ∈ orderX c3 {()} p3 F R 1 Set.univ := by
  have hn : ∀ l : Fin 3, ¬ SupX c3 {()} p3 (negS c3 l) (negS c3 2) := fun l h => by
    obtain ⟨θ, -, φ, hφ, h1⟩ := h.2
    obtain ⟨T, hT⟩ := h1.exists
    have e : ∀ l, val c3 (p3 θ) T φ (negS c3 l) = (if l = 0 then φ (-2) else φ 0) + φ 0 + φ 0 + φ 0 + φ 0 :=
      fun l => val_s3 l T φ
    rw [e, e] at hT
    have h2 : φ (-2) ≤ φ 0 := hφ.1 (by norm_num)
    rcases eq_or_ne l 0 with h3 | h3
    · simp [h3] at hT; linarith
    · simp [h3] at hT
  have hs2 : SufferX c3 {()} p3 Set.univ 2 := fun l _ h => absurd h (hn l)
  have hf2 : FloorX c3 {()} p3 1 2 := fun θ _ s _ b => by
    show (1 : ℝ) ≤ g3 2 b - d3 2 b
    fin_cases b <;> norm_num [g3, d3]
  have low : ∀ l : Fin 3, l ≠ 2 → ¬ FloorX c3 {()} p3 1 l := fun l hl h => by
    have := h () (mem_singleton_self _) (0 : Fin 3) (by simp [p3]) (2 : Fin 5)
    change (1 : ℝ) ≤ g3 l 2 - d3 l 2 at this
    simp [g3, d3, hl] at this
    norm_num at this
  refine ⟨fun l l' => ?_, fun s b => ?_, ?_, ?_, ?_⟩
  · have key : ∀ (φ : ℝ → ℝ) (_ : Chooser φ) (_ : ∀ T, val c3 (p3 ()) T φ (c3.welfare l) <
        val c3 (p3 ()) T φ (c3.welfare l')), ¬ AdmittedPriors.Beats c3 {()} p3 l l' := fun φ hφ h => no_beats hφ h
    by_cases h : l = l'
    · subst h
      intro hB
      obtain ⟨θ, -, φ, -, h1⟩ := hB.2
      obtain ⟨T, hT⟩ := h1.exists
      exact lt_irrefl _ hT
    · fin_cases l <;> fin_cases l' <;> first | exact absurd rfl h | skip
      · exact key _ (chooser_min 3) fun T => by rw [val_w3, val_w3]; norm_num
      · exact key _ (chooser_min 3) fun T => by rw [val_w3, val_w3]; norm_num
      · exact key _ chooser_id fun T => by rw [val_w3, val_w3]; norm_num
      · exact key _ (chooser_min 1) fun T => by rw [val_w3, val_w3]; norm_num
      · exact key _ chooser_id fun T => by rw [val_w3, val_w3]; norm_num
      · exact key _ chooser_id fun T => by rw [val_w3, val_w3]; norm_num
  · show d3 2 b = d3 1 b
    simp [d3]
  · exact ban_dropped_by (Set.mem_univ 2) (fun _ => hs2) (fun h => absurd h hF1) (fun _ => hR 2) hf2 (low 1 (by decide))
  · refine old_stays (Set.mem_univ 0) hF0 fun m _ h => ?_
    fin_cases m
    exacts [rfl, absurd h hF1, absurd h hF2]
  · refine ⟨Set.mem_univ 2, fun m _ hd => ?_⟩
    have h1 : m = 2 := by
      by_contra hne
      exact low m hne (hd.1 _ (by simp) hf2)
    obtain ⟨-, P, -, h3, h4⟩ := hd
    exact h4 (h1 ▸ h3)

noncomputable def gQ (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if l then (if b = 3 ∨ b = 4 then 4 else 6) else 5

noncomputable def dQ (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 2 then 2 else 0) else if b = 0 ∨ b = 1 then 1 else 0

noncomputable abbrev cQ : Contract world :=
  tab gQ dQ (fun l s b => by unfold gQ; split_ifs <;> norm_num) fun l s b => by unfold dQ; split_ifs <;> norm_num

theorem equal_can_fall (F R : Bool → Prop) (hF : ∀ l, F l) (hR : ∀ l, R l) :
    (∀ T, val cQ (pE true) T id (negS cQ true) = val cQ (pE true) T id (negS cQ false)) ∧
      (∀ T, val cQ (pE true) T id (cQ.welfare false) < val cQ (pE true) T id (cQ.welfare true)) ∧
        (∀ l, FloorX cQ {true} pE 4 l) ∧ true ∉ orderX cQ {true} pE F R 4 {true, false} := by
  have hs : ∀ (φ : ℝ → ℝ) (T : ℕ) (l : Bool), val cQ (pE true) T φ (negS cQ l) =
      if l then φ 0 + φ 0 + φ (-2) + φ 0 + φ 0 else φ (-1) + φ (-1) + φ 0 + φ 0 + φ 0 := fun φ T l => by
    refine (val_tab (pE true) T φ _).trans ?_
    cases l <;> simp [pE, dQ, negS]
  have hw : ∀ (φ : ℝ → ℝ) (T : ℕ) (l : Bool), val cQ (pE true) T φ (cQ.welfare l) =
      if l then φ 6 + φ 6 + φ 4 + φ 4 + φ 4 else φ 4 + φ 4 + φ 5 + φ 5 + φ 5 := fun φ T l => by
    refine (val_tab (pE true) T φ _).trans ?_
    cases l <;> simp [pE, gQ, dQ] <;> norm_num
  have hsup : SupX cQ {true} pE (negS cQ false) (negS cQ true) := by
    refine ⟨Eventually.of_forall fun T θ hθ φ hφ => ?_, true, by simp, _, chooser_min (-1), Eventually.of_forall fun T => ?_⟩
    · obtain rfl := mem_singleton.1 hθ
      rw [hs, hs]
      have h1 := hφ.2.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at h1
      norm_num at h1 ⊢
      linarith
    · rw [hs, hs]; norm_num
  have hfl : ∀ l, FloorX cQ {true} pE 4 l := fun l θ _ s _ b => by
    show (4 : ℝ) ≤ gQ l s b - dQ l s b
    cases l <;> fin_cases b <;> norm_num [gQ, dQ]
  refine ⟨fun T => by rw [hs, hs]; norm_num, fun T => by rw [hw, hw]; norm_num, hfl, fun h => ?_⟩
  refine h.2 false (Or.inr rfl) ⟨fun P hP _ => ?_, SufferX cQ {true} pE {true, false}, by simp, ?_, fun h1 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact fun m hm h2 => by
        rcases hm with rfl | hm
        · exact absurd h2 (supX_asymm hsup)
        · rw [Set.mem_singleton_iff.1 hm] at h2; exact absurd h2 (not_supX_self _)
    exacts [hF _, hR _, hfl _]
  · exact fun m hm h2 => by
      rcases hm with rfl | hm
      · exact absurd h2 (supX_asymm hsup)
      · rw [Set.mem_singleton_iff.1 hm] at h2; exact absurd h2 (not_supX_self _)
  · obtain ⟨T, hT⟩ := (h1 false (Or.inr rfl) hsup).exists
    have := hT true (by simp) _ (chooser_min 5)
    rw [hw, hw] at this
    norm_num at this

theorem finding_not_enough : (∀ t : ℝ, 2 * (min 1 t - min (1 - 1) t) ≤ 2 * (min 3 t - min (3 - 3) t)) ∧ (3 : ℝ) < 2 * 3 - 2 * 1 ∧
    ¬ ∀ t : ℝ, 2 * (min 1 t - min (1 - 1) t) + 1 * (min 3 t - min (3 - 3) t) ≤ 2 * (min 3 t - min (3 - 3) t) := by
  refine ⟨(two_losers_iff two_pos two_pos one_pos (by norm_num)).2 ⟨by norm_num, by norm_num⟩, by norm_num, fun h => ?_⟩
  have := h 1
  norm_num at this

end Lex.BareBanReplaced
