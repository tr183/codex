import Lex.FloorDecides
import Lex.LossMadeGood
import Lex.DirectiveCapture
import Lex.HearingRules
import Lex.Accounts
import Lex.OneOrder
import Lex.FirmRules
import Lex.Worlds

namespace Lex.WantedModels

open Finset Filter Contract FiniteLots MinCascade

def goodsF (l : Fin 4) (_s b : Fin 3) : ℝ := ![![1, 1, 1], ![10, 0, 0], ![2, 1, 2], ![9, 9, 0]] l b

noncomputable def hurt (h x : ℝ) : ℝ := if x < 1 then h else 0

theorem goodsF_cases (l : Fin 4) (s b : Fin 3) : goodsF l s b = 0 ∨ 1 ≤ goodsF l s b := by
  fin_cases l <;> fin_cases b <;> simp [goodsF]

theorem deprivationF {h : ℝ} (hh : 0 ≤ h) :
    Step1Goods.Deprivation (Worlds.Gen3.econS (Fin 4) Set.univ fun l s b => goodsF l s b - hurt h (goodsF l s b)) goodsF
      (fun _ _ _ => 0) (hurt h) 1 where
  split l s b := by
    change max (-(goodsF l s b - hurt h (goodsF l s b))) 0 = 0 + hurt h (goodsF l s b)
    rcases goodsF_cases l s b with e | e
    · rw [e]; simp [hurt, hh]
    · rw [hurt, ite_eq_right (not_lt.2 e), max_eq_right (by linarith), zero_add]
  anti x y hxy := by
    unfold hurt
    split_ifs with h1 h2 <;> linarith
  zero w hw := by simp [hurt, not_lt.2 hw]

example {h : ℝ} (hh : 0 ≤ h) (compt : Fin 3 → Fin 3 → Prop) (cap : Fin 3 → Prop) :
    let C := Worlds.Gen3.econS (Fin 4) Set.univ fun l s b => goodsF l s b - hurt h (goodsF l s b)
    OrderOfDecision C id Set.univ compt 1 = {l | l ∈ Set.univ ∧ ∀ s b, 1 ≤ goodsF l s b} ∧
      OrderOfDecision C (C.apgProfile cap) Set.univ compt 1 = {l | l ∈ Set.univ ∧ ∀ s b, 1 ≤ goodsF l s b} ∧
      ((0 : Fin 4) ∈ {l | ∀ s b, 1 ≤ goodsF l s b}) ∧ (1 : Fin 4) ∉ {l | ∀ s b, 1 ≤ goodsF l s b} := by
  intro C
  have hw : ∀ l s b, C.welfare l s b = goodsF l s b - C.suffering l s b := fun l s b => by
    have := (deprivationF hh).split l s b
    rw [this, zero_add]
  have hF : ∀ l, FreedomTest C compt l := fun l => freedomTest_of_free _ fun _ _ => trivial
  have hR : ∀ l, RightsTest C l := fun l => rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl
  have h0 : ∀ s b, 1 ≤ goodsF 0 s b := fun s b => by fin_cases b <;> simp [goodsF]
  refine ⟨FloorDecides.order_eq_floor (deprivationF hh) hw le_rfl (fun _ _ _ _ => rfl) (fun _ _ b _ _ => hF b)
      (fun _ _ b _ _ => hR b) ⟨(0 : Fin 4), trivial, h0⟩,
    FloorDecides.order_eq_floor_apg (deprivationF hh) hw le_rfl (fun _ _ _ _ => rfl) (fun _ _ b _ _ => hF b)
      (fun _ _ b _ _ => (hR b).toR) ⟨(0 : Fin 4), trivial, h0⟩, h0, fun hn => ?_⟩
  have := hn 0 1
  norm_num [goodsF] at this

def testsF : Composition.Tests (Fin 3) where
  beats _ _ := False
  sup m l := l = 2 ∧ m ≠ 2
  exc _ _ := False
  fl l := l ≠ 2

example : ∀ a : Fin 3, a ∈ testsF.Perm univ ↔ a ≠ 2 := by
  have hJ : ∀ l, l ∈ testsF.J univ := fun l => by simp [testsF, Composition.Tests.J]
  exact fun a => (FloorDecides.perm_iff_floor (T := testsF) (fun l _ hl m _ hs => absurd hs.1 hl)
    ⟨0, hJ 0, show (0 : Fin 3) ≠ 2 by decide⟩).trans ⟨fun h => h.2, fun h => ⟨hJ a, h⟩⟩

example : ∀ φ, Chooser φ → φ (10 - 8) + ∑ j : Fin 3, φ ((![10, 12, 20] : Fin 3 → ℝ) j) ≤
    φ 10 + ∑ j : Fin 3, φ ((![10, 12, 20] : Fin 3 → ℝ) j - (![1, 3, 4] : Fin 3 → ℝ) j) :=
  LossMadeGood.moved_to_payers (fun j _ => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_three])
    fun j _ => by fin_cases j <;> norm_num

example : ∀ φ, Chooser φ → φ 10 + φ 0 + ∑ _j : Fin 2, φ 10 ≤ φ 10 + φ (0 + 10) + ∑ _j : Fin 2, φ (10 - 3) ∧
    φ (10 - 10) + φ (0 + 10) + ∑ _j : Fin 2, φ 10 ≤ φ 10 + φ (0 + 10) + ∑ _j : Fin 2, φ (10 - 3) :=
  LossMadeGood.made_good (J := (univ : Finset (Fin 2))) (b := fun _ => 10) (c := fun _ => 3) (d := 0) (g := 10) (x :=
      10)
    (l := 10) (by norm_num) (by norm_num [Finset.sum_const]) (by norm_num [Finset.sum_const]) (by norm_num)
      (by norm_num)
    (by norm_num [Finset.sum_const]) (by norm_num [Finset.sum_const])

example : ∀ φ, Chooser φ → φ 10 + φ 0 + ∑ _j : Fin 10, φ 10 ≤ φ 10 + φ (0 + 10) + ∑ _j : Fin 10, φ (10 - 1) ∧
    φ (10 - 10) + φ (0 + 10) + ∑ _j : Fin 10, φ 10 ≤ φ 10 + φ (0 + 10) + ∑ _j : Fin 10, φ (10 - 1) :=
  LossMadeGood.made_good_before (J := (univ : Finset (Fin 10))) (b := fun _ => 10) (c := fun _ => 1) (d := 0) (g := 10)
    (x := 10) (l := 10) (by norm_num) (by norm_num [Finset.sum_const]) (by norm_num [Finset.sum_const]) (by norm_num)
    (by norm_num)

example : (∀ φ, Chooser φ → φ (0 - 6) + (3 : ℕ) * φ 0 ≤ φ 0 + (3 : ℕ) * φ (0 - 1 * 6 / (3 : ℕ))) ∧
    (∀ φ, Chooser φ → φ 0 + (3 : ℕ) * φ (0 - 3 * 6 / (3 : ℕ)) ≤ φ (0 - 6) + (3 : ℕ) * φ 0) ∧
    (¬ ∀ φ, Chooser φ → φ (0 - 6) + (3 : ℕ) * φ 0 ≤ φ 0 + (3 : ℕ) * φ (0 - 2 * 6 / (3 : ℕ))) ∧
    ¬ ∀ φ, Chooser φ → φ 0 + (3 : ℕ) * φ (0 - 2 * 6 / (3 : ℕ)) ≤ φ (0 - 6) + (3 : ℕ) * φ 0 := by
  rw [LossMadeGood.topup_iff (by norm_num) (by norm_num) (by norm_num),
    LossMadeGood.topup_never_iff (by norm_num) (by norm_num),
    LossMadeGood.topup_iff (by norm_num) (by norm_num) (by norm_num),
    LossMadeGood.topup_never_iff (by norm_num) (by norm_num)]
  norm_num

example : ∀ φ, Chooser φ → φ 10 + φ 0 + φ 8 ≤ φ 10 + φ (0 + 10) + φ (8 - 3) ∧
    φ (10 - 10) + φ (0 + 10) + φ 8 ≤ φ 10 + φ (0 + 10) + φ (8 - 3) :=
  LossMadeGood.made_good_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (∀ φ, Chooser φ → φ (8 - 2) + (10 : ℕ) * φ 8 ≤ φ 8 + (10 : ℕ) * φ (8 - 2 / (10 : ℕ))) ∧
    ¬ ∀ φ, Chooser φ → φ (8 - 2) + (10 : ℕ) * φ 7 ≤ φ 8 + (10 : ℕ) * φ (7 - 2 / (10 : ℕ)) :=
  ⟨(LossMadeGood.moved_to_many_iff (by norm_num) (by norm_num)).2 le_rfl,
    fun h => absurd ((LossMadeGood.moved_to_many_iff (by norm_num) (by norm_num)).1 h) (by norm_num)⟩

example : ∀ φ, Chooser φ → 1 * φ (60 + 20) + ∑ _j : Fin 100, 1 * φ 150 ≤
    1 * φ (60 + 40) + ∑ _j : Fin 100, 1 * φ (150 - 0.2) :=
  LossMadeGood.victim_first (D := 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_const])

example : (∀ φ, Chooser φ → φ (5 - 5) + φ (3 + 5) ≤ φ 5 + φ 3) ∧
    ∃ φ, Chooser φ ∧ φ (5 - 5) + φ (3 + 5) < φ 5 + φ 3 :=
  (LossMadeGood.who_is_paid_iff (by norm_num)).2 (by norm_num)

example : (∀ φ, Chooser φ → (9 : ℕ) * φ 10 + φ (10 - 5) ≤ ((9 : ℕ) + 1) * φ (10 - 5 / ((9 : ℕ) + 1))) ∧
    ∃ φ, Chooser φ ∧ (9 : ℕ) * φ 10 + φ (10 - 5) < ((9 : ℕ) + 1) * φ (10 - 5 / ((9 : ℕ) + 1)) :=
  LossMadeGood.cost_met_sup (by norm_num) (by norm_num)

example : ∀ φ, Chooser φ → 1 * φ (120 - 9) + 1 * φ 120 ≤ 1 * φ 120 + 1 * φ (120 - 9) :=
  LossMadeGood.part_moved (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∀ φ, Chooser φ →
    φ (0 - 100) + ∑ i : Fin 3, ((![0, 0, 1/5] : Fin 3 → ℝ) i * φ (0 - 50) + (1 - (![0, 0, 1/5] : Fin 3 → ℝ) i) * φ 0) ≤
      φ 0 + ∑ i : Fin 3, ((![1/10, 1/10, 0] : Fin 3 → ℝ) i * φ (0 - 50) +
        (1 - (![1/10, 1/10, 0] : Fin 3 → ℝ) i) * φ 0) :=
  DirectiveCapture.capture_prefers (I := (univ : Finset (Fin 3))) (q := ![0, 0, 1/5]) (q' := ![1/10, 1/10, 0])
    (a := fun _ => 0) (H := fun _ => 50) (z := 0) (L := 100) (by norm_num) (by norm_num)
      (by norm_num [Fin.sum_univ_three])
    (by norm_num [Fin.sum_univ_three])

example : (∀ φ, Chooser φ → φ (0 - 100) + 1 / 2 * φ 0 ≤ φ 0 + 1 / 2 * φ (0 - 100)) ∧
    ¬ ∀ φ, Chooser φ → φ (0 - 100) + 1 / 2 * φ 0 ≤ φ 0 + 1 / 2 * φ (0 - 200) :=
  ⟨(DirectiveCapture.capture_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((DirectiveCapture.capture_one_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h).1
      (by norm_num)⟩

example : (∀ φ, Chooser φ → φ 3 + 1 * φ 1 ≤ φ 2 + 1 * φ 5) ∧ ¬ ∀ φ, Chooser φ → φ 3 + 1 * φ (9 / 2) ≤ φ 2 + 1 * φ 5 :=
  ⟨(DirectiveCapture.directive_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((DirectiveCapture.directive_iff (by norm_num) (by norm_num) (by norm_num)).1 h).1 (by norm_num)⟩

example : ∀ φ, Chooser φ → φ 5 + φ 3 ≤ φ (5 - 1) + φ (3 + 2) :=
  (DirectiveCapture.duty_iff (by norm_num) (by norm_num)).2 (by norm_num)

def wFrz (l : Bool) (s b : Fin 3) : ℝ := if b = 0 then (if l then ![0, 3, 0] s else 0) else 1

example : (Worlds.Gen3.econS Bool Set.univ wFrz).Prefers true false ∧
    (Worlds.Gen3.econS Bool Set.univ wFrz).Superior true false := by
  have h := DirectiveCapture.freeze_prefers (C := Worlds.Gen3.econS Bool Set.univ wFrz) (frz := true) (conf := false)
    (b := (0 : Fin 3)) (R := ![0, 3, 0]) (fun s => by fin_cases s <;> norm_num)
    (fun s => by change wFrz true s 0 = wFrz false s 0 + _; simp [wFrz])
    (fun s x hx => by change wFrz true s x = wFrz false s x; simp [wFrz, hx])
  exact ⟨h.1, h.2.2 ⟨(1 : Fin 3), by norm_num⟩⟩

example : (∀ φ, Chooser φ → (1 / 2 + 1 / 4) * φ (0 + 4) + (1 / 8 + 1 / 8) * φ (0 - 10) ≤
      1 / 2 * φ (0 + (1 - 0) * 4) + (1 / 4 + 1 / 8) * φ 0 + 1 / 8 * φ (0 - (1 - 0) * 10)) ∧
    ¬ ∀ φ, Chooser φ → (1 / 2 + 1 / 4) * φ (0 + 4) + (1 / 8 + 1 / 8) * φ (0 - 10) ≤
      1 / 2 * φ (0 + (1 - 1 / 2) * 4) + (1 / 4 + 1 / 8) * φ 0 + 1 / 8 * φ (0 - (1 - 1 / 2) * 10) := by
  constructor
  · exact (DirectiveCapture.rest_prefers_iff (g := 1 / 2) (r := 1 / 4) (q := 1 / 8) (b := 1 / 8) (G := 4) (H := 10)
    (θ := 0)
      (y := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)
  · intro h
    have := (DirectiveCapture.rest_prefers_iff (g := 1 / 2) (r := 1 / 4) (q := 1 / 8) (b := 1 / 8) (G := 4) (H := 10)
      (θ := 1 / 2) (y := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 h
    norm_num at this

def wDem (l : Fin 4) (s b : Fin 3) : ℝ :=
  ![![3, 0, 0], ![2, 2, 0], ![2, 0, 2], if s = 0 then ![2, 2, 0] else ![2, 0, 2]] l b

example : (Worlds.Gen3.econS (Fin 4) Set.univ wDem).Superior 3 0 := by
  have key : ∀ φ, Chooser φ → φ 3 + φ 0 ≤ φ 2 + φ 2 := fun φ hφ => by
    have := LossMadeGood.losers_weak (J := (univ : Finset Unit)) (v := fun _ => 1) (b := fun _ => 3) (c := fun _ => 1)
      (w := 1) (x := 2) (L := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        φ hφ
    simp at this
    norm_num at this
    linarith
  have hs : ∀ (φ : ℝ → ℝ) (l : Fin 4) (s : Fin 3), ∑ x ∈ (univ : Finset (Fin 3)),
      (Worlds.Gen3.econS (Fin 4) Set.univ wDem).chance x * φ ((Worlds.Gen3.econS (Fin 4) Set.univ wDem).welfare l s x) =
        φ (wDem l s 0) + φ (wDem l s 1) + φ (wDem l s 2) := fun φ l s => by
    refine (Fin.sum_univ_three _).trans ?_
    simp only [one_mul]
  refine DirectiveCapture.one_of_two_superior (C := Worlds.Gen3.econS (Fin 4) Set.univ wDem) (G := univ) (no := (0 :
    Fin 4))
    (a := (1 : Fin 4)) (b := (2 : Fin 4)) (one := (3 : Fin 4)) (fun s x hx => absurd (mem_univ x) hx) (fun s => ?_)
    (fun φ hφ s => ?_) (fun φ hφ s => ?_) ⟨id, chooser_id, (0 : Fin 3), ?_, ?_⟩
  · by_cases h : s = 0
    · exact Or.inl fun x _ => by change wDem 3 s x = wDem 1 s x; simp [wDem, h]
    · exact Or.inr fun x _ => by change wDem 3 s x = wDem 2 s x; simp [wDem, h]
  · rw [hs, hs]; have := key φ hφ; simp [wDem]; linarith
  · rw [hs, hs]; have := key φ hφ; simp [wDem]; linarith
  · rw [hs, hs]; norm_num [wDem]
  · rw [hs, hs]; norm_num [wDem]

def wEach (l : Fin 4) (s b : Fin 3) : ℝ :=
  if s = 2 then ![10, 0, 0] b
  else if l = 0 then ![10, 0, 0] b
  else if l = 3 then ![6, 0, 0] b
  else if (l = 1 ↔ s = 0) then ![10, 6, 0] b else ![6, 0, 0] b

theorem one_of_two_needs_each_case :
    let C := Worlds.Gen3.econS (Fin 4) Set.univ wEach
    C.Superior 1 0 ∧ C.Superior 2 0 ∧
      (∀ s : Fin 3, (∀ b : Fin 3, wEach 3 s b = wEach 1 s b) ∨ ∀ b : Fin 3, wEach 3 s b = wEach 2 s b) ∧
      C.Superior 0 3 := by
  intro C
  have hv : ∀ (φ : ℝ → ℝ) (l : Fin 4) (T : ℕ), 1 ≤ T → C.value T φ l =
      φ (wEach l 0 0) + φ (wEach l 0 1) + φ (wEach l 0 2) + (φ (wEach l 1 0) + φ (wEach l 1 1) + φ (wEach l 1 2)) +
        (φ (wEach l 2 0) + φ (wEach l 2 1) + φ (wEach l 2 2)) := fun φ l T hT => by
    rw [Worlds.Gen3.econS_value hT]
    simp only [Fin.sum_univ_three]
  have key : ∀ φ, Chooser φ → φ 10 + φ 0 ≤ φ 6 + φ 6 := fun φ hφ => by
    have := LossMadeGood.losers_weak (J := (univ : Finset Unit)) (v := fun _ => 1) (b := fun _ => 10) (c := fun _ => 4)
      (w := 1) (x := 6) (L := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        φ hφ
    simp at this
    norm_num at this
    linarith
  refine ⟨⟨eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, id, chooser_id, eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩,
    ⟨eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, id, chooser_id, eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩, fun s => ?_,
    ⟨eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, id, chooser_id, eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩⟩
  · rw [hv φ _ T hT, hv φ _ T hT]; have := key φ hφ; simp +decide [wEach]; linarith
  · rw [hv id _ T hT, hv id _ T hT]; simp +decide [wEach]; norm_num
  · rw [hv φ _ T hT, hv φ _ T hT]; have := key φ hφ; simp +decide [wEach]; linarith
  · rw [hv id _ T hT, hv id _ T hT]; simp +decide [wEach]; norm_num
  · fin_cases s
    · exact Or.inr fun b => by simp +decide [wEach]
    · exact Or.inl fun b => by simp +decide [wEach]
    · exact Or.inl fun b => by simp +decide [wEach]
  · rw [hv φ _ T hT, hv φ _ T hT]
    have := hφ.1 (by norm_num : (6 : ℝ) ≤ 10); simp +decide [wEach]; linarith
  · rw [hv id _ T hT, hv id _ T hT]; simp +decide [wEach]; norm_num

example : ¬ (1 / 10 : ℝ) ≤ 1 / 20 ∧ ∃ E : HearingRules.Evidence 2 (1 / 20), E.Grants (1 / 10) :=
  HearingRules.own_standard_refuses (by norm_num) (by norm_num) (by norm_num)

example : ((1 / 10 : ℝ) * 11 + 1 / 10) / (1 / 10 * 11 + 9 / 10 * 1) = 3 / 5 ∧
    (0 < (7 / 10 : ℝ) * (9 / 10 * 1) - (1 - 7 / 10) * (1 / 10 * 11) - 1 / 10) :=
  ⟨by norm_num, (HearingRules.retrial_iff (by norm_num)).2 (by norm_num)⟩

example : (9 - 1 / 2 * 0) / (1 * (1 / 2 * (1 - 1 / 3) - 1 / 20)) = (540 / 17 : ℝ) ∧
    (9 : ℝ) - 1 / 2 * 0 - 1 / 2 * (1 - 1 / 3) * (1 * (540 / 17)) ≤ -(1 / 20 * (1 * (540 / 17))) ∧
    (9 - 1 / 2 * 0 : ℝ) / (1 * (1 / 2 * (1 - 0) - 1 / 20)) = 20 :=
  ⟨by norm_num, (HearingRules.plea_deters_iff (by norm_num) (by norm_num)).2 (by norm_num), by norm_num⟩

example : ∀ φ, Chooser φ → 1 * (3 / 4 * φ (10 - 8) + (1 - 3 / 4) * φ 10) + 1 * φ 10 + ∑ _j : Fin 2, 1 * φ 10 ≤
    1 * (3 / 4 * (3 / 4 * φ 10 + (1 - 3 / 4) * φ (10 - 8)) + (1 - 3 / 4) * φ 10) +
      1 * ((1 - (1 - 3 / 4) * (1 - 3 / 4)) * φ 10 + (1 - 3 / 4) * (1 - 3 / 4) * φ (10 - 8)) +
        ∑ _j : Fin 2, 1 * φ (10 - 1) :=
  HearingRules.decide_weak (J := (univ : Finset (Fin 2))) (v := fun _ => 1) (b := fun _ => 10) (c := fun _ => 1)
    (g := 3 / 4) (q := 3 / 4) (wc := 1) (wr := 1) (x := 10) (y := 10) (L := 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_const])

example : (1 * (1 / 2 * (1 / 4)) * 4 + 1 / 2 : ℝ) + 1 / 2 = 1 * (1 / 2 * (3 / 4)) * 4 ∧
    ¬ (1 * ((1 - 1 / 2) * (1 - 1 / 3)) * 4 + 0 : ℝ) < 1 * (1 / 2 * (1 / 3)) * 4 := by norm_num

example : 3 / 4 ≤ HearingRules.majority (3 / 4) (2 / 3) ∧ ¬ 3 / 4 ≤ HearingRules.majority (3 / 4) (3 / 5) := by
  rw [HearingRules.majority_iff, HearingRules.majority_iff]
  norm_num

example : let o : ℕ → ℝ := fun i => if i = 0 then 60 else 100
    Accounts.pays 100 o 0 0 = 60 ∧ Accounts.pays 100 o 0 1 = 40 ∧ Accounts.pays 100 o 70 0 = 30 ∧
      Accounts.pays 100 o 70 1 = 0 ∧ ∀ i, 0 ≤ o i := by
  intro o
  have ho : ∀ i, 0 ≤ o i := fun i => by simp only [o]; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ho⟩ <;> rw [Accounts.pays_eq ho] <;> norm_num [o, Accounts.upTo]

example : Accounts.surplus (univ : Finset (Fin 2)) (fun _ => 1) ![5, 12] 10 20 <
    Accounts.surplus (univ : Finset (Fin 2)) (fun _ => 1) ![5, 12] 10 10 :=
  (Accounts.surplus_lt_iff (by norm_num)).2 ⟨1, mem_univ _, Or.inr (by norm_num)⟩

example : Accounts.expected (univ : Finset (Fin 2)) (fun _ => 1) (fun _ => 1 / 2) (fun _ => 60)
      (fun _ => 45 * 60 / ∑ _j : Fin 2, 1 * 60) 45 = ∑ _i : Fin 2, 1 * 60 ∧
    (45 * 60 / ∑ _j : Fin 2, 1 * 60 : ℝ) = 45 / 2 :=
  ⟨Accounts.expected_payment_eq (by norm_num) (by norm_num [Finset.sum_const]), by norm_num [Finset.sum_const]⟩

example : ∑ _i : Fin 1, (1 / 10 : ℝ) * 300 = 30 ∧
    Accounts.expected (univ : Finset (Fin 1)) (fun _ => 1 / 10) (fun _ => 1 / 10) (fun _ => 300)
      (fun _ => min 30 (30 * 300 / ∑ _j : Fin 1, 1 / 10 * 300)) 30 = 57 := by
  constructor <;> norm_num [Accounts.expected]

example : ∑ i : Fin 2, Accounts.bandTax (univ : Finset (Fin 1)) (fun _ => 1 / 4) (fun _ => 20) ((![90, 30] : Fin 2 →
    ℝ) i) =
      Accounts.bandTax (univ : Finset (Fin 1)) (fun _ => 1 / 4) (fun _ => 40) (∑ i : Fin 2, (![90, 30] : Fin 2 → ℝ) i) ∧
    Weak (univ : Finset (Fin 2)) (fun _ => 1)
      (fun i => (![90, 30] : Fin 2 → ℝ) i -
        Accounts.bandTax (univ : Finset (Fin 1)) (fun _ => 1 / 4) (fun _ => 20) ((![90, 30] : Fin 2 → ℝ) i))
      (fun i => 5 / 6 * (![90, 30] : Fin 2 → ℝ) i) :=
  ⟨Accounts.bands_add_up (by norm_num [Fin.sum_univ_two]),
    Accounts.bands_weak (by norm_num) (fun i _ => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Fin.sum_univ_two, Accounts.bandTax])⟩

def like : Fin 4 → Fin 3 → ℕ := ![![3, 2, 1], ![3, 2, 1], ![2, 3, 1], ![3, 1, 2]]

example : (∀ i, Function.Injective (like i)) ∧ ([0, 1, 2, 3] : List (Fin 4)).Nodup ∧
    OneOrder.run like [0, 1, 2, 3] (fun _ => 1) = [some 0, some 1, some 2, none] ∧
    OneOrder.pass like [1, 2, 3] (some 0) [some 1, some 2, none] = [some 0, some 1, some 2] ∧
    OneOrder.run like [1, 2, 3] (fun _ => 1) = [some 0, some 1, some 2] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

example : (univ.filter fun π : Equiv.Perm (Fin 4) =>
      (OneOrder.run like ((List.finRange 4).map π) fun _ => 1).getD (π.symm 0) none = some 0).card =
    (univ.filter fun π : Equiv.Perm (Fin 4) =>
      (OneOrder.run like ((List.finRange 4).map π) fun _ => 1).getD (π.symm 1) none = some 0).card :=
  OneOrder.same_list_same_chance (by decide) _ _

example {W : World} (C : Contract W) : CoreExtSites.TerritorialS C ⟨W.Being, id, W.place, fun _ => rfl⟩
    fun j => {b | b ∈ C.scope j} := ⟨fun _ _ => Iff.rfl⟩

example : ∀ φ, Chooser φ →
    ∑ i : Fin 2, 1 * Concentration.lv φ (1 / 10) ((![120, 150] : Fin 2 → ℝ) i) ((![120, 150] : Fin 2 → ℝ) i - 100) +
        ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i * φ ((![130, 150] : Fin 2 → ℝ) i) ≤
      ∑ i : Fin 2, 1 * Concentration.lv φ 0 ((![120, 150] : Fin 2 → ℝ) i - 9 + (![4, 0] : Fin 2 → ℝ) i)
          ((![120, 150] : Fin 2 → ℝ) i - 100) +
        ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i * (1 * φ ((![130, 150] : Fin 2 → ℝ) i - (![4, 0] : Fin 2 → ℝ) i) +
          (1 - 1) * φ ((![130, 150] : Fin 2 → ℝ) i)) :=
  FirmRules.guarantee_moved (P := (univ : Finset (Fin 2))) (w := fun _ => 1) (b := ![120, 150]) (D := fun _ => 100)
    (c := fun _ => 9) (p := 1 / 10) (p' := 0) (u := ![1, 0]) (e := ![130, 150]) (m := ![4, 0]) (r := fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num)
    (fun i _ => by fin_cases i <;> norm_num) fun i _ => by fin_cases i <;> norm_num

example : Finance.riskGain (9 / 10) (108 / 100) 1 (3 / 4) + 0 - 1 / 100 < 0 ∧
    Finance.kStar (9 / 10) (108 / 100) 1 + 0 / (1 - 9 / 10) - 1 / 100 / (1 - 9 / 10) = 62 / 100 := by
  refine ⟨(FirmRules.deterred_iff (by norm_num)).2 ?_, ?_⟩ <;> norm_num [Finance.kStar]

example : let net : ℝ → ℝ := fun p => if p = 1 / 2 then 100 else 90
    (20 : ℝ) - min 5 (3 / 4 * 12) - (100 - net (3 / 4)) / (10 : ℕ) <
      20 - min 5 (1 / 2 * 12) - (100 - net (1 / 2)) / (10 : ℕ) :=
  (FirmRules.audit_beyond_best (ι := Unit) (y := fun _ => 20) (t := fun _ => 5) (F := fun _ => 12)
    (net := fun p => if p = 1 / 2 then 100 else 90) (G := 100) (p := 1 / 2) (p' := 3 / 4) (n := 10) (by norm_num)
    (by norm_num) (by norm_num) ()).2 (by norm_num) (by norm_num)

example : -((1 / 5 : ℝ) * 15) < 12 - 14 := FirmRules.kept_iff.2 (by norm_num)

example : (1000 ≤ 50 * (18 : ℝ) + 100) ∧ ¬ (1000 ≤ 50 * (18 : ℝ)) ∧ (1000 ≤ 50 * (20 : ℝ)) :=
  ⟨(FirmRules.term_grows (by norm_num)).1.2 (by norm_num), by norm_num,
    (FirmRules.term_grows (l := 100) (by norm_num)).2.2 (by norm_num)⟩

end Lex.WantedModels
