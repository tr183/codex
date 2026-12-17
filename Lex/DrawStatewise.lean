import Lex.EqualRightsAPG
import Lex.JointWitnessVI

open Finset Filter

namespace Lex.DrawStatewise

abbrev Prospect := Fin 2 → Fin 2 → ℝ

def sure (v : Fin 2 → ℝ) : Prospect := fun _ => v

noncomputable def mean (P : Prospect) (i : Fin 2) : ℝ := (P 0 i + P 1 i) / 2

def Averaging (R : Prospect → Prospect → Prop) : Prop := ∀ P Q, mean P = mean Q → R P Q

def Anonymity (R : Prospect → Prospect → Prop) : Prop := ∀ u v : ℝ, R (sure ![u, v]) (sure ![v, u])

def Statewise (R : Prospect → Prospect → Prop) : Prop := ∀ P Q, (∀ n, R (sure (Q n)) (sure (P n))) → R Q P

def Aversion (R : Prospect → Prospect → Prop) : Prop := ¬ R (sure ![1, 0]) (sure ![1 / 2, 1 / 2])

def diamond : Prospect := ![![1, 0], ![0, 1]]

theorem mean_diamond : mean diamond = mean (sure ![1 / 2, 1 / 2]) := by
  funext i; fin_cases i <;> simp [mean, diamond, sure]

theorem trilemma {R : Prospect → Prospect → Prop} (ht : ∀ P Q S, R P Q → R Q S → R P S)
    (hA : Averaging R) (hN : Anonymity R) (hS : Statewise R) : ¬ Aversion R := by
  intro hI
  have h1 : R diamond (sure ![1 / 2, 1 / 2]) := hA _ _ mean_diamond
  have h2 : R (sure ![1, 0]) diamond := hS diamond (sure ![1, 0]) (fun n => by
    fin_cases n
    · exact hA _ _ (by funext i; fin_cases i <;> simp [mean, diamond, sure])
    · exact hN 1 0)
  exact hI (ht _ _ _ h2 h1)

def ante (P Q : Prospect) : Prop := ∀ φ, Chooser φ → ∑ i, φ (mean Q i) ≤ ∑ i, φ (mean P i)

def post (P Q : Prospect) : Prop := ∀ φ, Chooser φ → ∑ n, ∑ i, φ (Q n i) ≤ ∑ n, ∑ i, φ (P n i)

def util (P Q : Prospect) : Prop := ∑ n, ∑ i, Q n i ≤ ∑ n, ∑ i, P n i

theorem ante_trans : ∀ P Q S, ante P Q → ante Q S → ante P S :=
  fun _ _ _ h1 h2 φ hφ => (h2 φ hφ).trans (h1 φ hφ)

theorem ante_averaging : Averaging ante := fun P Q h φ _ => by rw [h]

theorem mean_sure (v : Fin 2 → ℝ) : mean (sure v) = v := by
  funext i; simp [mean, sure]

theorem ante_anonymity : Anonymity ante := fun u v φ _ => by
  simp only [mean_sure, Fin.sum_univ_two]; simp [add_comm]

theorem ante_aversion : Aversion ante := by
  intro h
  have := h (fun z => min z (1 / 2)) (chooser_min _)
  simp only [mean_sure, Fin.sum_univ_two] at this
  norm_num at this

theorem ante_not_statewise : ¬ Statewise ante := fun hS =>
  trilemma ante_trans ante_averaging ante_anonymity hS ante_aversion

theorem post_trans : ∀ P Q S, post P Q → post Q S → post P S :=
  fun _ _ _ h1 h2 φ hφ => (h2 φ hφ).trans (h1 φ hφ)

theorem post_statewise : Statewise post := fun P Q h φ hφ => by
  have h0 := h 0 φ hφ
  have h1 := h 1 φ hφ
  simp only [sure, Fin.sum_univ_two] at h0 h1 ⊢
  linarith

theorem post_anonymity : Anonymity post := fun u v φ _ => by
  simp [sure, Fin.sum_univ_two, add_comm]

theorem post_aversion : Aversion post := by
  intro h
  have := h (fun z => min z (1 / 2)) (chooser_min _)
  simp only [sure, Fin.sum_univ_two] at this
  norm_num at this

theorem post_not_averaging : ¬ Averaging post := fun hA =>
  trilemma post_trans hA post_anonymity post_statewise post_aversion

theorem util_trans : ∀ P Q S, util P Q → util Q S → util P S := fun _ _ _ h1 h2 => h2.trans h1

theorem util_averaging : Averaging util := fun P Q h => by
  have e : ∀ R : Prospect, ∑ n, ∑ i, R n i = 2 * ∑ i, mean R i := fun R => by
    simp only [mean, Fin.sum_univ_two]; ring
  unfold util; rw [e, e, h]

theorem util_anonymity : Anonymity util := fun u v => by
  simp [util, sure, Fin.sum_univ_two]; linarith

theorem util_statewise : Statewise util := fun P Q h => by
  have h0 := h 0
  have h1 := h 1
  simp only [util, sure, Fin.sum_univ_two] at h0 h1 ⊢
  linarith

theorem util_not_aversion : ¬ Aversion util :=
  trilemma util_trans util_averaging util_anonymity util_statewise

section Coin

open Classical Contract JointWitnessVI

variable {W : World} {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}

theorem welfare_coin (f : (coin C P hP).Law) (s : C.State) (n : Fin 2) (b : W.Being) :
    (coin C P hP).welfare f (s, n) b = C.welfare (f.1 n) s b := rfl

theorem conduct_coin (st : (coin C P hP).State) : (coin C P hP).conduct st = C.conduct st.1 := rfl

theorem classSum_coin (g : (coin C P hP).State → ℝ) (st : (coin C P hP).State) :
    (coin C P hP).classSum g st =
      C.classSum (fun s => (g ((s, 0) : C.State × Fin 2) + g ((s, 1) : C.State × Fin 2)) / 2) st.1 := by
  unfold Contract.classSum Contract.conductClass
  rw [Finset.sum_filter, Finset.sum_filter]
  show ∑ x ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)),
      (if C.conduct x.1 = C.conduct st.1 then C.prob x.1 / 2 * g x else 0) = _
  rw [sum_coin]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

theorem classWeight_coin (st : (coin C P hP).State) : (coin C P hP).classWeight st = C.classWeight st.1 := by
  unfold Contract.classWeight Contract.conductClass
  rw [Finset.sum_filter, Finset.sum_filter]
  show ∑ x ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)),
      (if C.conduct x.1 = C.conduct st.1 then C.prob x.1 / 2 else 0) = _
  rw [sum_coin]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

theorem conductPart_coin (f : (coin C P hP).Law) (st : (coin C P hP).State) (b : W.Being) :
    (coin C P hP).conductPart ((coin C P hP).welfare f) st b =
      (C.conductPart (C.welfare (f.1 0)) st.1 b + C.conductPart (C.welfare (f.1 1)) st.1 b) / 2 := by
  rw [conductPart_eq, classSum_coin, classWeight_coin, conductPart_eq, conductPart_eq]
  have e : C.classSum (fun s => ((coin C P hP).welfare f (s, 0) b + (coin C P hP).welfare f (s, 1) b) / 2) st.1 =
      (C.classSum (fun s => C.welfare (f.1 0) s b) st.1 + C.classSum (fun s => C.welfare (f.1 1) s b) st.1) / 2 := by
    unfold Contract.classSum
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by
      show C.prob s * ((C.welfare (f.1 0) s b + C.welfare (f.1 1) s b) / 2) =
        (C.prob s * C.welfare (f.1 0) s b + C.prob s * C.welfare (f.1 1) s b) / 2
      ring
  rw [e]
  ring

theorem apgProfile_coin (cap : W.Being → Prop) (f : (coin C P hP).Law) (s : C.State) (n : Fin 2) (b : W.Being) :
    (coin C P hP).apgProfile cap ((coin C P hP).welfare f) (s, n) b =
      if cap b then (C.apgProfile cap (C.welfare (f.1 0)) s b + C.apgProfile cap (C.welfare (f.1 1)) s b) / 2
      else C.welfare (f.1 n) s b := by
  unfold Contract.apgProfile
  split_ifs
  · exact conductPart_coin f (s, n) b
  · rfl

theorem valueAPG_coin_eq (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (f : (coin C P hP).Law) :
    (coin C P hP).valueAPG cap T φ f = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b *
      ((φ ((coin C P hP).apgProfile cap ((coin C P hP).welfare f) (s, 0) b) +
        φ ((coin C P hP).apgProfile cap ((coin C P hP).welfare f) (s, 1) b)) / 2) := by
  show ∑ st ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)), ∑ b ∈ W.upto T,
    C.prob st.1 / 2 * C.chance b * φ ((coin C P hP).apgProfile cap ((coin C P hP).welfare f) st b) = _
  rw [sum_coin]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem valueAPG_coin_ge (cap : W.Being → Prop) (T : ℕ) {φ : ℝ → ℝ} (hφ : Chooser φ) (f : (coin C P hP).Law) :
    (C.valueAPG cap T φ (f.1 0) + C.valueAPG cap T φ (f.1 1)) / 2 ≤ (coin C P hP).valueAPG cap T φ f := by
  rw [valueAPG_coin_eq]
  unfold Contract.valueAPG Contract.valueP
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => ?_
  have hw : 0 ≤ C.prob s * C.chance b := (mul_pos (C.prob_pos s) (C.chance_pos b)).le
  rw [apgProfile_coin, apgProfile_coin]
  by_cases hb : cap b
  · simp only [if_pos hb]
    have hJ := hφ.2.2 (Set.mem_univ (C.apgProfile cap (C.welfare (f.1 0)) s b))
      (Set.mem_univ (C.apgProfile cap (C.welfare (f.1 1)) s b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hJ
    have e : (1 / 2 : ℝ) * C.apgProfile cap (C.welfare (f.1 0)) s b + 1 / 2 * C.apgProfile cap (C.welfare (f.1 1)) s b
        = (C.apgProfile cap (C.welfare (f.1 0)) s b + C.apgProfile cap (C.welfare (f.1 1)) s b) / 2 := by ring
    rw [e] at hJ
    nlinarith
  · simp only [if_neg hb]
    have e0 : C.apgProfile cap (C.welfare (f.1 0)) s b = C.welfare (f.1 0) s b := by
      simp only [Contract.apgProfile, if_neg hb]
    have e1 : C.apgProfile cap (C.welfare (f.1 1)) s b = C.welfare (f.1 1) s b := by
      simp only [Contract.apgProfile, if_neg hb]
    rw [e0, e1]
    linarith

theorem valueAPG_coin_bot (T : ℕ) (φ : ℝ → ℝ) (f : (coin C P hP).Law) :
    (coin C P hP).valueAPG (fun _ => False) T φ f =
      (C.valueAPG (fun _ => False) T φ (f.1 0) + C.valueAPG (fun _ => False) T φ (f.1 1)) / 2 := by
  rw [valueAPG_coin_eq]
  unfold Contract.valueAPG Contract.valueP
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [apgProfile_coin, apgProfile_coin]
  simp only [Contract.apgProfile, ite_false]
  ring

theorem valueAPG_cst (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (x : C.Law) :
    (coin C P hP).valueAPG cap T φ (cst x) = C.valueAPG cap T φ x := by
  rw [valueAPG_coin_eq]
  unfold Contract.valueAPG Contract.valueP
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [apgProfile_coin, apgProfile_coin]
  simp only [cst_apply]
  by_cases hb : cap b
  · simp only [if_pos hb, Contract.apgProfile]; ring
  · simp only [if_neg hb, Contract.apgProfile]; ring

theorem prefersAPG_cst_iff (cap : W.Being → Prop) {x y : C.Law} :
    (coin C P hP).PrefersAPG cap (cst x) (cst y) ↔ C.PrefersAPG cap x y := by
  unfold Contract.PrefersAPG; simp only [valueAPG_cst]

theorem superiorAPG_cst_iff (cap : W.Being → Prop) {x y : C.Law} :
    (coin C P hP).SuperiorAPG cap (cst x) (cst y) ↔ C.SuperiorAPG cap x y := by
  unfold Contract.SuperiorAPG; rw [prefersAPG_cst_iff]; simp only [valueAPG_cst]

def draw (hP : SameProv C P) {x y : C.Law} (h : P x y) : (coin C P hP).Law := ⟨![x, y], h⟩

theorem mirror_value_eq {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) {x y : C.Law} {u v : ℝ}
    (hxa : ∀ s, C.welfare x s a = u) (hxb : ∀ s, C.welfare x s b = v)
    (hya : ∀ s, C.welfare y s a = v) (hyb : ∀ s, C.welfare y s b = u)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare y s c = C.welfare x s c)
    (φ : ℝ → ℝ) (T : ℕ) (ha' : a ∈ W.upto T) (hb' : b ∈ W.upto T) :
    C.valueAPG cap T φ x = C.valueAPG cap T φ y := by
  have hconst : ∀ (l : C.Law) (c : W.Being) (z : ℝ), cap c → (∀ s, C.welfare l s c = z) →
      ∀ s, C.apgProfile cap (C.welfare l) s c = z := fun l c z hc hz s => by
    simp only [Contract.apgProfile, if_pos hc]
    rw [conductPart_of_const (w := C.welfare l) (b := c) (fun s s' _ => by rw [hz, hz])]
    exact hz s
  have hc : ∀ c, c ≠ a → c ≠ b → ∀ s,
      C.apgProfile cap (C.welfare y) s c = C.apgProfile cap (C.welfare x) s c := by
    intro c h1 h2 s
    simp only [Contract.apgProfile]
    split_ifs
    · exact conductPart_col (hrest c h1 h2) s
    · exact hrest c h1 h2 s
  unfold Contract.valueAPG
  rw [valueP_eq_beings, valueP_eq_beings, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ ha']
  have hb'' : b ∈ (W.upto T).erase a := Finset.mem_erase.2 ⟨hab.symm, hb'⟩
  rw [← Finset.add_sum_erase _ _ hb'']
  have hz : ∑ c ∈ ((W.upto T).erase a).erase b,
      (C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare x) s c) -
        C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare y) s c)) = 0 := by
    refine Finset.sum_eq_zero fun c hc' => ?_
    obtain ⟨hcb, hc''⟩ := Finset.mem_erase.1 hc'
    obtain ⟨hca, -⟩ := Finset.mem_erase.1 hc''
    simp only [hc c hca hcb, sub_self]
  rw [hz]
  simp only [hconst x a u ha hxa, hconst x b v hb hxb, hconst y a v ha hya, hconst y b u hb hyb,
    ← Finset.sum_mul, hch]
  ring

theorem mirror_prefers {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) {x y : C.Law} {u v : ℝ}
    (hxa : ∀ s, C.welfare x s a = u) (hxb : ∀ s, C.welfare x s b = v)
    (hya : ∀ s, C.welfare y s a = v) (hyb : ∀ s, C.welfare y s b = u)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare y s c = C.welfare x s c) :
    C.PrefersAPG cap x y ∧ C.PrefersAPG cap y x := by
  have hev : ∀ᶠ T in atTop, a ∈ W.upto T ∧ b ∈ W.upto T :=
    eventually_atTop.2 ⟨max (W.gen a) (W.gen b), fun T hT =>
      ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
  exact ⟨hev.mono fun T hT φ _ =>
      (mirror_value_eq hab ha hb hch hxa hxb hya hyb hrest φ T hT.1 hT.2).symm.le,
    hev.mono fun T hT φ _ => (mirror_value_eq hab ha hb hch hxa hxb hya hyb hrest φ T hT.1 hT.2).le⟩

theorem coin_draw_superior {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) [Nonempty C.State] {x y : C.Law} (hxy : P x y) {u v : ℝ} (huv : v < u)
    (hxa : ∀ s, C.welfare x s a = u) (hxb : ∀ s, C.welfare x s b = v)
    (hya : ∀ s, C.welfare y s a = v) (hyb : ∀ s, C.welfare y s b = u)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare y s c = C.welfare x s c) :
    (coin C P hP).SuperiorAPG cap (draw hP hxy) (cst x) := by
  have : Nonempty (coin C P hP).State := ⟨(Classical.arbitrary C.State, 0)⟩
  have hd : ∀ (st : (coin C P hP).State) (c : W.Being),
      (coin C P hP).welfare (draw hP hxy) st c = if st.2 = 0 then C.welfare x st.1 c else C.welfare y st.1 c := by
    rintro ⟨s, n⟩ c
    fin_cases n <;> rfl
  refine EqualRightsAPG.draw_superiorAPG_fixed (C := coin C P hP) hab ha hb hch huv
    (fun st => hxa st.1) (fun st => hxb st.1) (fun st => ?_) (fun st => ?_) (fun c h1 h2 st => ?_)
  · rw [hd, hd]; split_ifs
    · rw [hxa, hxb]
    · rw [hya, hyb]; ring
  · rw [classSum_coin, classSum_coin]
    congr 1
    funext s
    show (C.welfare x s a + C.welfare y s a) / 2 = (C.welfare x s b + C.welfare y s b) / 2
    rw [hxa, hya, hxb, hyb]; ring
  · rw [hd]
    show _ = C.welfare x st.1 c
    split_ifs
    · rfl
    · exact hrest c h1 h2 st.1

theorem coin_mirror_prefers {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) {x y : C.Law} {u v : ℝ}
    (hxa : ∀ s, C.welfare x s a = u) (hxb : ∀ s, C.welfare x s b = v)
    (hya : ∀ s, C.welfare y s a = v) (hyb : ∀ s, C.welfare y s b = u)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare y s c = C.welfare x s c) :
    (coin C P hP).PrefersAPG cap (cst x) (cst x) ∧ (coin C P hP).PrefersAPG cap (cst x) (cst y) := by
  refine ⟨Filter.Eventually.of_forall fun T φ _ => le_rfl, ?_⟩
  rw [prefersAPG_cst_iff]
  exact (mirror_prefers hab ha hb hch hxa hxb hya hyb hrest).1

theorem inForce_coin (f : (coin C P hP).Law) (m : C.Measure) :
    (coin C P hP).inForce f m ↔ C.inForce (f.1 0) m := Iff.rfl

theorem no_draw_of_provisions {x y : C.Law} {m : C.Measure} (hx : C.inForce x m) (hy : ¬ C.inForce y m) :
    ¬ ∃ f : (coin C P hP).Law, f.1 0 = x ∧ f.1 1 = y := by
  rintro ⟨f, h0, h1⟩
  have h := hP.inForce (f.1 0) (f.1 1) m f.2 (by rw [h0]; exact hx)
  rw [h1] at h
  exact hy h

def FixesProv {α : Type*} (prov : C.Law → α) (P : C.Law → C.Law → Prop) : Prop :=
  ∀ x y, P x y → prov x = prov y

theorem no_draw_of_provision {α : Type*} (prov : C.Law → α) (hfix : FixesProv prov P) {x y : C.Law}
    (hxy : prov x ≠ prov y) : ¬ ∃ f : (coin C P hP).Law, f.1 0 = x ∧ f.1 1 = y := by
  rintro ⟨f, h0, h1⟩
  have h := hfix _ _ f.2
  rw [h0, h1] at h
  exact hxy h

theorem no_draw_of_provisions_both (hfix : FixesProv C.inForce P) {x y : C.Law} {m : C.Measure}
    (hx : C.inForce x m) (hy : ¬ C.inForce y m) :
    ¬ ∃ f : (coin C P hP).Law, (f.1 0 = x ∧ f.1 1 = y) ∨ (f.1 0 = y ∧ f.1 1 = x) := by
  rintro ⟨f, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · have h := congrFun (hfix _ _ f.2) m
    rw [h0, h1] at h
    exact hy (h ▸ hx)
  · have h := congrFun (hfix _ _ f.2) m
    rw [h0, h1] at h
    exact hy (h.symm ▸ hx)

end Coin

section Realized

open Classical Contract

variable {W : World} {C : Contract W}

structure Lottery (C : Contract W) where
  supp : Finset C.Law
  wt : C.Law → ℝ
  wt_pos : ∀ l ∈ supp, 0 < wt l
  wt_sum : ∑ l ∈ supp, wt l = 1

noncomputable def valueReal (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (ρ : Lottery C) : ℝ :=
  ∑ l ∈ ρ.supp, ρ.wt l * C.valueAPG cap T φ l

def SuperiorReal (cap : W.Being → Prop) (ρ : Lottery C) (l : C.Law) : Prop :=
  (∀ᶠ T in atTop, ∀ φ, Chooser φ → C.valueAPG cap T φ l ≤ valueReal cap T φ ρ) ∧
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.valueAPG cap T φ l < valueReal cap T φ ρ

theorem statewise_real {cap : W.Being → Prop} {ρ : Lottery C} {l : C.Law}
    (h : ∀ l' ∈ ρ.supp, C.PrefersAPG cap l l') :
    (∀ᶠ T in atTop, ∀ φ, Chooser φ → valueReal cap T φ ρ ≤ C.valueAPG cap T φ l) ∧ ¬ SuperiorReal cap ρ l := by
  have hall : ∀ᶠ T in atTop, ∀ l' ∈ ρ.supp, ∀ φ, Chooser φ → C.valueAPG cap T φ l' ≤ C.valueAPG cap T φ l :=
    (Filter.eventually_all_finset ρ.supp).2 h
  have hle : ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueReal cap T φ ρ ≤ C.valueAPG cap T φ l :=
    hall.mono fun T hT φ hφ => by
      unfold valueReal
      calc ∑ l' ∈ ρ.supp, ρ.wt l' * C.valueAPG cap T φ l'
          ≤ ∑ l' ∈ ρ.supp, ρ.wt l' * C.valueAPG cap T φ l :=
            Finset.sum_le_sum fun l' hl' => mul_le_mul_of_nonneg_left (hT l' hl' φ hφ) (ρ.wt_pos l' hl').le
        _ = C.valueAPG cap T φ l := by rw [← Finset.sum_mul, ρ.wt_sum, one_mul]
  refine ⟨hle, fun ⟨_, φ, hφ, hs⟩ => ?_⟩
  obtain ⟨T, hT⟩ := (hs.and hle).exists
  exact absurd (hT.2 φ hφ) (not_le.2 hT.1)

theorem valueReal_single (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) (ρ : Lottery C) {l : C.Law}
    (h : ρ.supp = {l}) : valueReal cap T φ ρ = C.valueAPG cap T φ l := by
  have hw : ρ.wt l = 1 := by have := ρ.wt_sum; rw [h, Finset.sum_singleton] at this; exact this
  unfold valueReal; rw [h, Finset.sum_singleton, hw, one_mul]

end Realized

end Lex.DrawStatewise

#print axioms Lex.DrawStatewise.trilemma
#print axioms Lex.DrawStatewise.ante_not_statewise
#print axioms Lex.DrawStatewise.post_not_averaging
#print axioms Lex.DrawStatewise.util_not_aversion
#print axioms Lex.DrawStatewise.conductPart_coin
#print axioms Lex.DrawStatewise.valueAPG_coin_ge
#print axioms Lex.DrawStatewise.valueAPG_coin_bot
#print axioms Lex.DrawStatewise.superiorAPG_cst_iff
#print axioms Lex.DrawStatewise.coin_draw_superior
#print axioms Lex.DrawStatewise.coin_mirror_prefers
#print axioms Lex.DrawStatewise.no_draw_of_provisions
#print axioms Lex.DrawStatewise.no_draw_of_provision
#print axioms Lex.DrawStatewise.statewise_real
#print axioms Lex.DrawStatewise.valueReal_single
