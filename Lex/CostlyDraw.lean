import Lex.AlikeBase
import Lex.EqualRightsAPG
import Lex.CoreAPGCases
import Lex.CoreOD

open Finset Filter

namespace Lex.CostlyDraw

open Contract

section General

variable {W : World} {C : Contract W}

open Classical in

theorem value_gap {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) {d f : C.Law} {x y v : ℝ}
    (hfa : ∀ s, C.welfare f s a = x) (hfb : ∀ s, C.welfare f s b = y)
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = v)
    (hfair : ∀ s, C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare d s c = C.welfare f s c)
    (φ : ℝ → ℝ) (T : ℕ) (ha' : a ∈ W.upto T) (hb' : b ∈ W.upto T) :
    C.valueAPG cap T φ d - C.valueAPG cap T φ f =
      C.chance b * (∑ s ∈ C.states, C.prob s) * (2 * φ (v / 2) - φ x - φ y) := by
  have hda : ∀ s, C.apgProfile cap (C.welfare d) s a = v / 2 := fun s => by
    simp only [Contract.apgProfile, ha, ↓reduceIte]
    exact (EqualRightsAPG.conductPart_draw hcost hfair s).1
  have hdb : ∀ s, C.apgProfile cap (C.welfare d) s b = v / 2 := fun s => by
    simp only [Contract.apgProfile, hb, ↓reduceIte]
    exact (EqualRightsAPG.conductPart_draw hcost hfair s).2
  have hfa' : ∀ s, C.apgProfile cap (C.welfare f) s a = x := fun s => by
    simp only [Contract.apgProfile, ha, ↓reduceIte]
    rw [conductPart_of_const (w := C.welfare f) (b := a) (fun s s' _ => by rw [hfa, hfa])]
    exact hfa s
  have hfb' : ∀ s, C.apgProfile cap (C.welfare f) s b = y := fun s => by
    simp only [Contract.apgProfile, hb, ↓reduceIte]
    rw [conductPart_of_const (w := C.welfare f) (b := b) (fun s s' _ => by rw [hfb, hfb])]
    exact hfb s
  have hc : ∀ c, c ≠ a → c ≠ b → ∀ s,
      C.apgProfile cap (C.welfare d) s c = C.apgProfile cap (C.welfare f) s c := by
    intro c h1 h2 s
    simp only [Contract.apgProfile]
    split_ifs
    · exact conductPart_col (hrest c h1 h2) s
    · exact hrest c h1 h2 s
  unfold valueAPG
  rw [valueP_eq_beings, valueP_eq_beings, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ ha']
  have hb'' : b ∈ (W.upto T).erase a := Finset.mem_erase.2 ⟨hab.symm, hb'⟩
  rw [← Finset.add_sum_erase _ _ hb'']
  have hz : ∑ c ∈ ((W.upto T).erase a).erase b,
      (C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare d) s c) -
        C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare f) s c)) = 0 := by
    refine Finset.sum_eq_zero fun c hc' => ?_
    obtain ⟨hcb, hc''⟩ := Finset.mem_erase.1 hc'
    obtain ⟨hca, -⟩ := Finset.mem_erase.1 hc''
    simp only [hc c hca hcb, sub_self]
  rw [hz]
  simp only [hda, hdb, hfa', hfb', ← Finset.sum_mul, hch]
  ring

theorem eventually_mem (a b : W.Being) : ∀ᶠ T in atTop, a ∈ W.upto T ∧ b ∈ W.upto T :=
  eventually_atTop.2 ⟨max (W.gen a) (W.gen b), fun _ hT =>
    ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩

theorem total_prob_pos [Nonempty C.State] : 0 < ∑ s ∈ C.states, C.prob s := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩

theorem costly_not_superior_fixed {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) [Nonempty C.State] {d f : C.Law} {x y e : ℝ} (he : 0 < e)
    (hfa : ∀ s, C.welfare f s a = x) (hfb : ∀ s, C.welfare f s b = y)
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = x + y - e)
    (hfair : ∀ s, C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare d s c = C.welfare f s c) :
    ¬ C.SuperiorAPG cap d f := by
  intro h
  obtain ⟨T, hT, hm⟩ := (h.1.and (eventually_mem a b)).exists
  have hg := value_gap hab ha hb hch hfa hfb hcost hfair hrest id T hm.1 hm.2
  have hle := hT id chooser_id
  have hpos : 0 < C.chance b * (∑ s ∈ C.states, C.prob s) * e :=
    mul_pos (mul_pos (C.chance_pos b) total_prob_pos) he
  simp only [id] at hg
  nlinarith

theorem fixed_not_superior_costly {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) [Nonempty C.State] {d f : C.Law} {x y e : ℝ} (he : 0 ≤ e)
    (hlt : e < x - y)
    (hfa : ∀ s, C.welfare f s a = x) (hfb : ∀ s, C.welfare f s b = y)
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = x + y - e)
    (hfair : ∀ s, C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare d s c = C.welfare f s c) :
    ¬ C.SuperiorAPG cap f d := by
  intro h
  set m := (x + y - e) / 2 with hm
  obtain ⟨T, hT, hmem⟩ := (h.1.and (eventually_mem a b)).exists
  have hg := value_gap hab ha hb hch hfa hfb hcost hfair hrest (fun z => min z m) T hmem.1 hmem.2
  have hle := hT (fun z => min z m) (chooser_min m)
  have e1 : min x m = m := min_eq_right (by rw [hm]; linarith)
  have e2 : min y m = y := min_eq_left (by rw [hm]; linarith)
  rw [← hm] at hg
  simp only [min_self, e1, e2] at hg
  have hpos : 0 < C.chance b * (∑ s ∈ C.states, C.prob s) * (m - y) :=
    mul_pos (mul_pos (C.chance_pos b) total_prob_pos) (by rw [hm]; linarith)
  nlinarith

theorem fixed_superior_costly {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) [Nonempty C.State] {d f : C.Law} {x y e : ℝ} (he : 0 < e)
    (hxy : y ≤ x) (hge : x - y ≤ e)
    (hfa : ∀ s, C.welfare f s a = x) (hfb : ∀ s, C.welfare f s b = y)
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = x + y - e)
    (hfair : ∀ s, C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare d s c = C.welfare f s c) :
    C.SuperiorAPG cap f d := by
  have hK : 0 ≤ C.chance b * (∑ s ∈ C.states, C.prob s) :=
    (mul_pos (C.chance_pos b) total_prob_pos).le
  refine ⟨(eventually_mem a b).mono fun T hT φ hφ => ?_, id, chooser_id, (eventually_mem a b).mono fun T hT => ?_⟩
  · have hg := value_gap hab ha hb hch hfa hfb hcost hfair hrest φ T hT.1 hT.2
    have h1 : φ ((x + y - e) / 2) ≤ φ y := hφ.1 (by linarith)
    have h2 : φ y ≤ φ x := hφ.1 hxy
    have : C.chance b * (∑ s ∈ C.states, C.prob s) * (2 * φ ((x + y - e) / 2) - φ x - φ y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK (by linarith)
    linarith
  · have hg := value_gap hab ha hb hch hfa hfb hcost hfair hrest id T hT.1 hT.2
    have hpos : 0 < C.chance b * (∑ s ∈ C.states, C.prob s) * e :=
      mul_pos (mul_pos (C.chance_pos b) total_prob_pos) he
    simp only [id] at hg
    nlinarith

end General

namespace Record

open CoreAPGCases (world)

noncomputable def tab (c : ℝ) : Fin 3 → Fin 2 × Fin 2 → Fin 2 → ℝ := fun l s b =>
  if l = 0 then (if b = 0 then 10 else 0) else if l = 2 then (if b = 1 then 10 else 0)
  else (if b = s.2 then 10 - c else 0)

def H : Fin 3 → Fin 2 → Unit → Prop := fun l b _ => l = 1 ∨ (l = 0 ∧ b = 0) ∨ (l = 2 ∧ b = 1)

def capAll : Fin 2 → Prop := fun _ => True

noncomputable abbrev C (c : ℝ) : Contract world :=
  { CoreAPGCases.model (Set.univ : Set (Fin 3)) (tab c) with holds := H }

instance (c : ℝ) : Nonempty (C c).State := ⟨((0 : Fin 2), (0 : Fin 2))⟩

theorem classSum_eq (c : ℝ) (f : Fin 2 × Fin 2 → ℝ) (s : Fin 2 × Fin 2) :
    (C c).classSum f s = f (s.1, 0) + f (s.1, 1) :=
  CoreAPGCases.classSum_eq (F := Set.univ) (wt := tab c) f s

theorem welfare_eq (c : ℝ) (l : Fin 3) (s : Fin 2 × Fin 2) (b : Fin 2) : (C c).welfare l s b = tab c l s b := rfl

theorem hfa (c : ℝ) (s : Fin 2 × Fin 2) : (C c).welfare 0 s 0 = 10 := by simp [tab]
theorem hfb (c : ℝ) (s : Fin 2 × Fin 2) : (C c).welfare 0 s 1 = 0 := by simp [tab]

theorem hcost (c : ℝ) (s : Fin 2 × Fin 2) : (C c).welfare 1 s 0 + (C c).welfare 1 s 1 = 10 + 0 - c := by
  obtain ⟨s1, s2⟩ := s
  fin_cases s2 <;> simp [tab]

theorem hfair (c : ℝ) (s : Fin 2 × Fin 2) :
    (C c).classSum (fun s' => (C c).welfare 1 s' 0) s = (C c).classSum (fun s' => (C c).welfare 1 s' 1) s := by
  rw [classSum_eq, classSum_eq]
  simp [tab]

theorem hrest (c : ℝ) : ∀ x : Fin 2, x ≠ 0 → x ≠ 1 → ∀ s, (C c).welfare 1 s x = (C c).welfare 0 s x := by
  intro x h0 h1
  fin_cases x <;> simp_all

theorem hch (c : ℝ) : (C c).chance 0 = (C c).chance 1 := rfl

theorem hfa2 (c : ℝ) (s : Fin 2 × Fin 2) : (C c).welfare 2 s 1 = 10 := by simp [tab]
theorem hfb2 (c : ℝ) (s : Fin 2 × Fin 2) : (C c).welfare 2 s 0 = 0 := by simp [tab]

theorem hcost2 (c : ℝ) (s : Fin 2 × Fin 2) : (C c).welfare 1 s 1 + (C c).welfare 1 s 0 = 10 + 0 - c := by
  rw [add_comm]; exact hcost c s

theorem hfair2 (c : ℝ) (s : Fin 2 × Fin 2) :
    (C c).classSum (fun s' => (C c).welfare 1 s' 1) s = (C c).classSum (fun s' => (C c).welfare 1 s' 0) s :=
  (hfair c s).symm

theorem hrest2 (c : ℝ) : ∀ x : Fin 2, x ≠ 1 → x ≠ 0 → ∀ s, (C c).welfare 1 s x = (C c).welfare 2 s x := by
  intro x h1 h0
  fin_cases x <;> simp_all

theorem value_20 (c : ℝ) (T : ℕ) (φ : ℝ → ℝ) :
    (C c).valueAPG capAll T φ 2 = (C c).valueAPG capAll T φ 0 := by
  have m : ∀ b : Fin 2, b ∈ world.upto T := fun b => by rw [CoreAPGCases.upto_univ]; exact Finset.mem_univ b
  have g0 := value_gap (C := C c) (cap := capAll) (a := 0) (b := 1) (d := 1) (f := 0) (by decide) trivial trivial
    (hch c) (hfa c) (hfb c) (hcost c) (hfair c) (hrest c) φ T (m 0) (m 1)
  have g2 := value_gap (C := C c) (cap := capAll) (a := 1) (b := 0) (d := 1) (f := 2) (by decide) trivial trivial
    (hch c).symm (hfa2 c) (hfb2 c) (hcost2 c) (hfair2 c) (hrest2 c) φ T (m 1) (m 0)
  rw [← hch c] at g0
  linarith

theorem not_superior_of_value_eq {c : ℝ} {l l' : Fin 3}
    (h : ∀ T φ, (C c).valueAPG capAll T φ l = (C c).valueAPG capAll T φ l') : ¬ (C c).SuperiorAPG capAll l l' := by
  rintro ⟨-, φ, -, hs⟩
  obtain ⟨T, hT⟩ := hs.exists
  linarith [h T φ]

open Classical in

theorem tab_act (c : ℝ) (l : Fin 3) (s : Fin 2 × Fin 2) (x : Fin 2) :
    tab c (Equiv.swap (0 : Fin 3) 2 l) (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1) s) x =
      tab c l s (Equiv.swap (0 : Fin 2) 1 x) := by
  obtain ⟨s1, s2⟩ := s
  fin_cases l <;> fin_cases s2 <;> fin_cases x <;> simp [tab, Equiv.swap_apply_def]

open Classical in

def swap01 (c : ℝ) : SwapOf (C c) 0 1 where
  act := Equiv.swap (0 : Fin 3) 2
  τ := Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
  prob_τ _ := rfl
  capable_σ _ := Iff.rfl
  feasible_act _ := iff_of_true (Set.mem_univ _) (Set.mem_univ _)
  welfare_act l s x := by
    show tab c _ _ x = tab c l s _
    convert tab_act c l s x
  suffering_act l s x := by
    show max (-(tab c _ _ x)) 0 = max (-(tab c l s _)) 0
    congr 2
    convert tab_act c l s x
  holds_act l x r := by
    show H _ x r ↔ H l _ r
    fin_cases l <;> fin_cases x <;> simp [H, Equiv.swap_apply_def]
  power_act _ _ _ _ := rfl

theorem alike01 (c : ℝ) : AlikeV (C c) 0 1 := alikeV_of_swapOf (hch c) (swap01 c)

theorem _root_.Lex.AlikeReading.costlyDraw_conduct (c : ℝ) (s t : Fin 2 × Fin 2) :
    (C c).conduct t = (C c).conduct s ↔ t.1 = s.1 :=
  CoreAPGCases.conduct_eq_iff (F := Set.univ) (wt := tab c) s t

theorem _root_.Lex.AlikeReading.costlyDraw_alikeR (c : ℝ) {cap : Fin 2 → Prop} (h : cap 0 ↔ cap 1) :
    AlikeR (C c) ((C c).apgProfile cap) (0 : Fin 2) (1 : Fin 2) := by
  classical
  refine AlikeReading.alikeR_apg_of_swapOf (hch c) (swap01 c) (fun s t => ?_) h
  refine (AlikeReading.costlyDraw_conduct c s t).trans (Iff.trans ?_ (AlikeReading.costlyDraw_conduct c _ _).symm)
  exact (Equiv.injective _).eq_iff.symm

theorem not_rightsR_fixed (c : ℝ) : ¬ RightsTestR (C c) ((C c).apgProfile capAll) 0 :=
  AlikeReading.not_rightsTestR_of_alike (r := ()) ((AlikeReading.costlyDraw_alikeR c Iff.rfl).alikeAt (Set.mem_univ _)) trivial
    trivial
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simp [H])

theorem both_justified {c : ℝ} (hc0 : 0 < c) (hc : c < 10) :
    (C c).JustifiedAPG capAll 0 ∧ (C c).JustifiedAPG capAll 1 := by
  have h01 : ¬ (C c).SuperiorAPG capAll 1 0 :=
    costly_not_superior_fixed (C := C c) (cap := capAll) (a := 0) (b := 1) (d := 1) (f := 0) (by decide) trivial trivial (hch c) hc0 (hfa c) (hfb c) (hcost c)
      (hfair c) (hrest c)
  have h10 : ¬ (C c).SuperiorAPG capAll 0 1 :=
    fixed_not_superior_costly (C := C c) (cap := capAll) (a := 0) (b := 1) (d := 1) (f := 0) (by decide) trivial trivial (hch c) hc0.le (by linarith) (hfa c)
      (hfb c) (hcost c) (hfair c) (hrest c)
  have irr : ∀ l, ¬ (C c).SuperiorAPG capAll l l := fun l h => by
    obtain ⟨-, φ, -, hs⟩ := h
    obtain ⟨T, hT⟩ := hs.exists
    exact lt_irrefl _ hT
  have h21 : ¬ (C c).SuperiorAPG capAll 2 1 :=
    fixed_not_superior_costly (C := C c) (cap := capAll) (a := 1) (b := 0) (d := 1) (f := 2) (by decide) trivial trivial
      (hch c).symm hc0.le (by linarith) (hfa2 c) (hfb2 c) (hcost2 c) (hfair2 c) (hrest2 c)
  have h20 : ¬ (C c).SuperiorAPG capAll 2 0 := not_superior_of_value_eq fun T φ => value_20 c T φ
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · fin_cases l'
    · exact irr 0
    · exact h01
    · exact h20
  · fin_cases l'
    · exact h10
    · exact irr 1
    · exact h21

theorem draw_beaten {c : ℝ} (hc : 10 ≤ c) :
    (C c).SuperiorAPG capAll 0 1 ∧ ¬ (C c).JustifiedAPG capAll 1 := by
  have h := fixed_superior_costly (C := C c) (cap := capAll) (a := 0) (b := 1) (d := 1) (f := 0) (by decide) trivial
    trivial (hch c) (by linarith) (by norm_num) (by linarith) (hfa c) (hfb c) (hcost c) (hfair c) (hrest c)
  exact ⟨h, fun hj => hj.2 0 (Set.mem_univ _) h⟩

theorem free_draw : ¬ (C 0).JustifiedAPG capAll 0 :=
  EqualRightsAPG.not_justifiedAPG_fixed (C := C 0) (a := 0) (b := 1) (d := 1) (f := 0) (by decide) trivial trivial
    (hch 0) (by norm_num : (0 : ℝ) < 10) (hfa 0) (hfb 0) (fun s => by rw [hcost]; ring) (hfair 0) (hrest 0)
    (Set.mem_univ _)

theorem welfare_nonneg {c : ℝ} (hc : c ≤ 10) (l : Fin 3) (s : Fin 2 × Fin 2) (b : Fin 2) :
    0 ≤ (C c).welfare l s b := by
  rw [welfare_eq]
  unfold tab
  split_ifs <;> linarith

theorem negS_eq {c : ℝ} (hc : c ≤ 10) (l l' : Fin 3) : negS (C c) l = negS (C c) l' := by
  funext s b
  show -max (-(tab c l s b)) 0 = -max (-(tab c l' s b)) 0
  rw [max_eq_right (by linarith [welfare_nonneg hc l s b, welfare_eq c l s b]),
    max_eq_right (by linarith [welfare_nonneg hc l' s b, welfare_eq c l' s b])]

theorem floor_iff {c : ℝ} (hc : c ≤ 10) (t : ℝ) (l : Fin 3) : Floor (C c) t l ↔ t ≤ 0 := by
  constructor
  · intro h
    have h1 := h (0, 0) 1
    have h0 := h (0, 0) 0
    rw [welfare_eq] at h1 h0
    fin_cases l
    · simpa [tab] using h1
    · simpa [tab] using h1
    · simpa [tab] using h0
  · intro ht s b
    linarith [welfare_nonneg hc l s b]

theorem rights_draw (c : ℝ) : RightsTest (C c) 1 :=
  fun _ _ _ _ _ _ => iff_of_true (Or.inl rfl) (Or.inl rfl)

theorem not_rights_fixed (c : ℝ) : ¬ RightsTest (C c) 0 :=
  not_rightsTest_of_alike (C c) (r := ()) (AlikeReading.AlikeR.alikeAt (alike01 c) (Set.mem_univ _)) trivial trivial (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (by simp [H])

theorem not_rights_fixed1 (c : ℝ) : ¬ RightsTest (C c) 2 :=
  fun h => by
    have := (h () 0 1 trivial trivial
      (AlikeReading.AlikeR.alikeAt (alike01 c) (Set.mem_univ _))).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp [H] at this

theorem rights_decides {c : ℝ} (hc0 : 0 < c) (hc : c < 10) (compt : (C c).State → Fin 2 → Prop)
    (lift : (C c).Law → Fin 2 → Unit → (C c).Law) (t : ℝ) :
    (C c).JustifiedAPG capAll 0 ∧ (C c).JustifiedAPG capAll 1 ∧
      (1 : Fin 3) ∈ CoreOD.orderG (C c) capAll compt lift t ∧
      (0 : Fin 3) ∉ CoreOD.orderG (C c) capAll compt lift t ∧
      (0 : Fin 3) ∈ MinCascade.undom [CoreOD.sufferingG (C c) capAll (CoreOD.JG (C c) capAll),
        FreedomTest (C c) compt, Floor (C c) t] (CoreOD.JG (C c) capAll) := by
  obtain ⟨j0, j1⟩ := both_justified hc0 hc
  have su : ∀ l, CoreOD.sufferingG (C c) capAll (CoreOD.JG (C c) capAll) l := fun l =>
    CoreOD.sufferingTest_of_const fun l' _ => negS_eq hc.le l' l
  have tf : ∀ l, FreedomTest (C c) compt l := fun _ =>
    freedomTest_of_free _ fun _ _ => trivial
  have fl : ∀ l l', Floor (C c) t l → Floor (C c) t l' := fun l l' h =>
    (floor_iff hc.le t l').2 ((floor_iff hc.le t l).1 h)
  refine ⟨j0, j1, ⟨j1, fun b _ => StepsMin.not_dom_of_all fun P hP hPb => ?_⟩, fun h => ?_,
    ⟨j0, fun b _ => StepsMin.not_dom_of_all fun P hP hPb => ?_⟩⟩
  · simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact su _
    · exact tf _
    · exact (rights_draw c).toR
    · exact fl b _ hPb
  · refine h.2 1 j1 ⟨fun P hP hP0 => ?_, RightsTestR (C c) ((C c).apgProfile capAll),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), (rights_draw c).toR, not_rightsR_fixed c⟩
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact su _
    · exact tf _
    · exact (rights_draw c).toR
    · exact fl 0 1 hP0
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact su _
    · exact tf _
    · exact fl b _ hPb

end Record

end Lex.CostlyDraw

#print axioms Lex.CostlyDraw.value_gap
#print axioms Lex.CostlyDraw.costly_not_superior_fixed
#print axioms Lex.CostlyDraw.fixed_not_superior_costly
#print axioms Lex.CostlyDraw.fixed_superior_costly
#print axioms Lex.CostlyDraw.Record.both_justified
#print axioms Lex.CostlyDraw.Record.draw_beaten
#print axioms Lex.CostlyDraw.Record.free_draw
#print axioms Lex.CostlyDraw.Record.rights_decides
