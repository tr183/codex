import Lex.Proportionality
import Lex.Subsidiarity
import Lex.Lineages
import Lex.RegCivil

open Finset Filter

namespace Lex.ReadingsDerived

open Lex.Contract

section APG

variable {W : World} {C : Contract W}

theorem superiorAPG_of_paretoBetter (cap : W.Being → Prop) {l l' : C.Law} (h : C.ParetoBetter l l') :
    C.SuperiorAPG cap l l' := by
  refine RegCivil.superiorAPG_of_classMeans (fun b _ s => ?_) (fun b _ s => h.1 s b) ?_
  · refine RegCivil.conductPart_le_of_classSum_diff ?_
    unfold classSum
    exact Finset.sum_nonneg fun x _ => mul_nonneg (C.prob_pos x).le (sub_nonneg.2 (h.1 x b))
  · obtain ⟨s, b, hlt⟩ := h.2
    refine ⟨s, b, ?_⟩
    unfold apgProfile
    by_cases hb : cap b
    · rw [if_pos hb, if_pos hb, conductPart_eq, conductPart_eq]
      apply div_lt_div_of_pos_right _ (C.classWeight_pos s)
      unfold classSum
      exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (h.1 x b) (C.prob_pos x).le)
        ⟨s, C.mem_conductClass_self s, mul_lt_mul_of_pos_left hlt (C.prob_pos s)⟩
    · rw [if_neg hb, if_neg hb]
      exact hlt

end APG

section Able

open Subsidiarity

variable {W : World} {C : Contract W} {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}

theorem Delay.not_capable {seat : C.Level → Place} {site : C.Task → Place} {resp : C.Task → ℝ}
    {dist : Place → Place → ℝ} (hD : Delay C can seat site resp dist) {j : C.Level} {t : C.Task}
    (hlate : resp t < dist (seat j) (site t) / lightSpeed) : ¬ Capable C move can j t :=
  fun h => absurd (hD.in_time j t h.2.1) (not_le.2 hlate)

theorem decides_at_site_capable {seat : C.Level → Place} {site : C.Task → Place} {resp : C.Task → ℝ}
    {dist : Place → Place → ℝ} (hD : Delay C can seat site resp dist) {l : C.Law}
    (hs : C.SubsidiaryCapable move can l) {t : C.Task}
    (hfar : ∀ j, seat j ≠ site t → resp t < dist (seat j) (site t) / lightSpeed) :
    seat (C.assigned l t) = site t := by
  by_contra hne
  exact Delay.not_capable (move := move) hD (hfar _ hne) (hs t).1

theorem mars_decides_capable {seat : C.Level → Place} {site : C.Task → Place} {resp : C.Task → ℝ}
    {dist : Place → Place → ℝ} (hD : Delay C can seat site resp dist) {l : C.Law}
    (hs : C.SubsidiaryCapable move can l) {t : C.Task} (hseat : ∀ j, seat j = .earth ∨ seat j = site t)
    (hdist : 5.46e10 ≤ dist .earth (site t)) (hresp : resp t ≤ 180) : seat (C.assigned l t) = site t :=
  decides_at_site_capable hD hs fun j hj => by
    rcases hseat j with h | h
    · rw [h]; linarith [delay_gt_180 hdist]
    · exact absurd h hj

theorem Justified.move_down_capable {l : C.Law} (h : C.Justified l) (hR : Reassign C move can) {t : C.Task}
    {j : C.Level} (hj : C.smaller j (C.assigned l t)) (hja : Capable C move can j t) (hk : can (C.assigned l t) t) :
    C.Justified (move l t j) := by
  obtain ⟨-, hcj, hwell⟩ := hja
  exact ⟨hR.feasible l h.1 t j hcj, fun l' hl' hs =>
    h.2 l' hl' (superior_of_superior_of_prefers hs (prefers_trans (hwell l h.1 _ hj hk) (hR.prefers_self l t)))⟩

theorem exists_subsidiaryCapable_at (hwf : WellFounded C.smaller) {l : C.Law} (h : C.Justified l)
    (hR : Reassign C move can) (t : C.Task) (ha : Capable C move can (C.assigned l t) t) :
    ∃ l', C.Justified l' ∧ Capable C move can (C.assigned l' t) t ∧
      ∀ j, C.smaller j (C.assigned l' t) → ¬ Capable C move can j t := by
  obtain ⟨j, ⟨hja, hjJ⟩, hmin⟩ := hwf.has_min {j | Capable C move can j t ∧ C.Justified (move l t j)}
    ⟨C.assigned l t, ha, justified_congr h (hR.feasible l h.1 t _ ha.2.1) (hR.self l t)⟩
  refine ⟨move l t j, hjJ, by rw [hR.assigned]; exact hja, fun j' hj' hj'a => ?_⟩
  rw [hR.assigned] at hj'
  have hJ := Justified.move_down_capable hjJ hR (t := t) (j := j') (by rwa [hR.assigned]) hj'a
    (by rw [hR.assigned]; exact hja.2.1)
  exact hmin j' ⟨hj'a, justified_congr hJ (hR.feasible l h.1 t j' hj'a.2.1)
    fun s b => (hR.twice l t j j' s b).symm⟩ hj'

end Able

section Burden

open Proportionality

variable {W : World} {C : Contract W}

def Burdens (C : Contract W) (l : C.Law) (m : C.Measure) : Prop :=
  ∃ s b, C.welfare l s b < C.welfare (C.without l m) s b

def ProportionateB (C : Contract W) (l : C.Law) : Prop :=
  ∀ m, C.inForce l m → Burdens C l m →
    Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧ NotRejected C l m

theorem suitable_of_burdens {l : C.Law} (h : C.Justified l) {m : C.Measure} (hm : C.inForce l m)
    (hb : Burdens C l m) : Suitable C l m :=
  (suitable_or_idle h hm).resolve_right fun hi => by
    obtain ⟨s, b, hlt⟩ := hb
    rw [hi s b] at hlt
    exact lt_irrefl _ hlt

theorem proportionateB_of_justified {l : C.Law} (h : C.Justified l) : ProportionateB C l :=
  fun _ hm hb => ⟨suitable_of_burdens h hm hb, h.necessary, notRejected_of_justified h hm⟩

theorem proportionateB_iff_of_burden (hB : MeasuresBurden C) (l : C.Law) :
    ProportionateB C l ↔ ProportionateV C l :=
  ⟨fun h m hm => h m hm (hB.burdens l m hm), fun h m hm _ => h m hm⟩

theorem proportionateB_of_justifiedAPG {cap : W.Being → Prop} {l : C.Law} (h : C.JustifiedAPG cap l) :
    ∀ m, C.inForce l m → Burdens C l m →
      Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l) ∧ ¬ C.SuperiorAPG cap (C.without l m) l := by
  have hnec : ¬ ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l :=
    fun ⟨l'', hf, hp⟩ => h.2 l'' hf (superiorAPG_of_paretoBetter cap hp)
  intro m hm hb
  refine ⟨?_, hnec, h.2 _ (C.without_feasible l m h.1 hm)⟩
  by_contra hs
  have hle : ∀ s b, C.welfare l s b ≤ C.welfare (C.without l m) s b :=
    fun s b => not_lt.1 fun hlt => hs ⟨s, b, hlt⟩
  exact hnec ⟨_, C.without_feasible l m h.1 hm, hle, hb⟩

end Burden

section Choosers

def AgreesSure {P : Type*} (w : P → ℝ) (φ : ℝ → ℝ) : Prop := ∀ x y, w y ≤ w x → φ (w y) ≤ φ (w x)

theorem agreesSure_iff_monotoneOn {P : Type*} (w : P → ℝ) (φ : ℝ → ℝ) :
    AgreesSure w φ ↔ MonotoneOn φ (Set.range w) := by
  constructor
  · rintro h _ ⟨y, rfl⟩ _ ⟨x, rfl⟩ hyx
    exact h x y hyx
  · intro h x y hyx
    exact h ⟨y, rfl⟩ ⟨x, rfl⟩ hyx

def NoRiskSeeking (φ : ℝ → ℝ) : Prop :=
  ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a * φ x + b * φ y ≤ φ (a * x + b * y)

theorem chooser_iff (φ : ℝ → ℝ) : Chooser φ ↔ Monotone φ ∧ NoRiskSeeking φ := by
  constructor
  · rintro ⟨hm, hc⟩
    exact ⟨hm, fun x y a b ha hb hab => by
      simpa [smul_eq_mul] using hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  · rintro ⟨hm, hr⟩
    exact ⟨hm, ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      simpa [smul_eq_mul] using hr x y a b ha hb hab⟩⟩

def Supported (S : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∃ d, 0 ≤ d ∧ ∀ y ∈ S, f y ≤ f x + d * (y - x)

theorem chooser_three {φ : ℝ → ℝ} (hφ : Chooser φ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    (z - y) * φ x + (y - x) * φ z ≤ (z - x) * φ y := by
  have h := hφ.2.neg.secant_mono_aux1 (Set.mem_univ x) (Set.mem_univ z) hxy hyz
  simp only [Pi.neg_apply] at h
  linarith

theorem supported_of_chooser {φ : ℝ → ℝ} (hφ : Chooser φ) (S : Finset ℝ) : Supported S φ := by
  intro x hx
  by_cases hL : (S.filter (· < x)).Nonempty
  ·
    obtain ⟨p, hpm, hpmax⟩ : ∃ p ∈ S.filter (· < x), ∀ y ∈ S.filter (· < x), y ≤ p :=
      ⟨_, Finset.max'_mem _ hL, fun y hy => Finset.le_max' _ y hy⟩
    have hpx : p < x := (Finset.mem_filter.1 hpm).2
    have hxp : 0 < x - p := by linarith
    refine ⟨(φ x - φ p) / (x - p), div_nonneg (sub_nonneg.2 (hφ.1 hpx.le)) hxp.le, fun y hy => ?_⟩
    have hdB : (φ x - φ p) / (x - p) * (x - p) = φ x - φ p := div_mul_cancel₀ _ hxp.ne'
    generalize (φ x - φ p) / (x - p) = d at hdB ⊢
    rcases lt_trichotomy y x with hyx | hyx | hxy
    · have hyp : y ≤ p := hpmax y (Finset.mem_filter.2 ⟨hy, hyx⟩)
      rcases hyp.eq_or_lt with hyp' | hyp'
      · rw [hyp']; nlinarith
      · have hc := chooser_three hφ hyp' hpx
        have e : (x - p) * (φ x + d * (y - x) - φ y) =
            (x - p) * φ x + (φ x - φ p) * (y - x) - (x - p) * φ y := by rw [← hdB]; ring
        have h0 : 0 ≤ (x - p) * (φ x + d * (y - x) - φ y) := by rw [e]; nlinarith
        have := (mul_nonneg_iff_of_pos_left hxp).1 h0
        linarith
    · rw [hyx]; simp
    · have hc := chooser_three hφ hpx hxy
      have e : (x - p) * (φ x + d * (y - x) - φ y) =
          (x - p) * φ x + (φ x - φ p) * (y - x) - (x - p) * φ y := by rw [← hdB]; ring
      have h0 : 0 ≤ (x - p) * (φ x + d * (y - x) - φ y) := by rw [e]; nlinarith
      have := (mul_nonneg_iff_of_pos_left hxp).1 h0
      linarith
  · by_cases hR : (S.filter (x < ·)).Nonempty
    ·
      obtain ⟨q, hqm, hqmin⟩ : ∃ q ∈ S.filter (x < ·), ∀ y ∈ S.filter (x < ·), q ≤ y :=
        ⟨_, Finset.min'_mem _ hR, fun y hy => Finset.min'_le _ y hy⟩
      have hxq : x < q := (Finset.mem_filter.1 hqm).2
      have hqx : 0 < q - x := by linarith
      refine ⟨(φ q - φ x) / (q - x), div_nonneg (sub_nonneg.2 (hφ.1 hxq.le)) hqx.le, fun y hy => ?_⟩
      have hdB : (φ q - φ x) / (q - x) * (q - x) = φ q - φ x := div_mul_cancel₀ _ hqx.ne'
      generalize (φ q - φ x) / (q - x) = d at hdB ⊢
      rcases lt_trichotomy y x with hyx | hyx | hxy
      · exact absurd ⟨y, Finset.mem_filter.2 ⟨hy, hyx⟩⟩ hL
      · rw [hyx]; simp
      · have hqy : q ≤ y := hqmin y (Finset.mem_filter.2 ⟨hy, hxy⟩)
        rcases hqy.eq_or_lt with hqy' | hqy'
        · rw [← hqy']; linarith
        · have hc := chooser_three hφ hxq hqy'
          have e : (q - x) * (φ x + d * (y - x) - φ y) =
              (q - x) * φ x + (φ q - φ x) * (y - x) - (q - x) * φ y := by rw [← hdB]; ring
          have h0 : 0 ≤ (q - x) * (φ x + d * (y - x) - φ y) := by rw [e]; nlinarith
          have := (mul_nonneg_iff_of_pos_left hqx).1 h0
          linarith
    · refine ⟨0, le_rfl, fun y hy => ?_⟩
      rcases lt_trichotomy y x with hyx | hyx | hxy
      · exact absurd ⟨y, Finset.mem_filter.2 ⟨hy, hyx⟩⟩ hL
      · rw [hyx]; simp
      · exact absurd ⟨y, Finset.mem_filter.2 ⟨hy, hxy⟩⟩ hR

theorem exists_chooser_of_supported {S : Finset ℝ} (hS : S.Nonempty) {f : ℝ → ℝ} (h : Supported S f) :
    ∃ φ, Chooser φ ∧ ∀ x ∈ S, φ x = f x := by
  choose! d hd0 hd using h
  let L : ℝ → ℝ → ℝ := fun x y => f x + d x * (y - x)
  refine ⟨fun y => S.inf' hS fun x => L x y, ⟨fun y y' hyy' => ?_, convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩,
    fun x hx => ?_⟩
  · refine Finset.le_inf' hS _ fun x hx => (Finset.inf'_le _ hx).trans ?_
    show f x + d x * (y - x) ≤ f x + d x * (y' - x)
    nlinarith [hd0 x hx]
  · simp only [smul_eq_mul]
    refine Finset.le_inf' hS _ fun x hx => ?_
    have h1 : S.inf' hS (fun x => L x y) ≤ L x y := Finset.inf'_le _ hx
    have h2 : S.inf' hS (fun x => L x y') ≤ L x y' := Finset.inf'_le _ hx
    have e : L x (a * y + b * y') = a * L x y + b * L x y' := by
      simp only [L]; rw [show b = 1 - a by linarith]; ring
    rw [e]
    nlinarith
  · refine le_antisymm ((Finset.inf'_le _ hx).trans (by simp [L])) (Finset.le_inf' hS _ fun x' hx' => ?_)
    exact hd x' hx' x hx

theorem exists_chooser_eqOn_iff {S : Finset ℝ} (hS : S.Nonempty) (f : ℝ → ℝ) :
    (∃ φ, Chooser φ ∧ ∀ x ∈ S, φ x = f x) ↔ Supported S f := by
  constructor
  · rintro ⟨φ, hφ, he⟩ x hx
    obtain ⟨d, hd0, hd⟩ := supported_of_chooser hφ S x hx
    exact ⟨d, hd0, fun y hy => by rw [← he y hy, ← he x hx]; exact hd y hy⟩
  · exact exists_chooser_of_supported hS

theorem Supported.monotoneOn {S : Finset ℝ} {f : ℝ → ℝ} (h : Supported S f) : MonotoneOn f S := by
  intro x hx y hy hxy
  obtain ⟨d, hd0, hd⟩ := h y hy
  have := hd x hx
  nlinarith

end Choosers

section Copies

variable {W : World} {C : Contract W}

theorem doer_sanction_paretoBetter {lD lS : C.Law} {d c : W.Being} (hdc : d ≠ c)
    (base : C.State → W.Being → ℝ) {F F₁ G : C.State → ℝ} {α β : ℝ}
    (hG : ∀ s, 0 ≤ G s) (hdeter : ∀ s, F₁ s + α * G s = F s)
    (hDd : ∀ s, C.welfare lD s d = base s d - F s) (hDc : ∀ s, C.welfare lD s c = base s c - β * F s)
    (hSd : ∀ s, C.welfare lS s d = base s d - (F₁ s + α * G s))
    (hSc : ∀ s, C.welfare lS s c = base s c - (β * F₁ s + G s))
    (hout : ∀ s b, b ≠ d → b ≠ c → C.welfare lS s b = C.welfare lD s b)
    (hstrict : α * β < 1) (hpos : ∃ s, 0 < G s) : C.ParetoBetter lD lS := by
  have key : ∀ s, β * F s ≤ β * F₁ s + G s := fun s => by
    rw [← hdeter s]; nlinarith [hG s, hstrict.le]
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = d
    · subst hb; rw [hDd, hSd, hdeter]
    · by_cases hb' : b = c
      · subst hb'; rw [hDc, hSc]; linarith [key s]
      · rw [hout s b hb hb']
  · obtain ⟨s, hs⟩ := hpos
    refine ⟨s, c, ?_⟩
    rw [hDc, hSc, ← hdeter s]
    nlinarith

theorem sibling_sanction_not_justified {lD lS : C.Law} {d c : W.Being} (hdc : d ≠ c) (hD : lD ∈ C.feasible)
    (base : C.State → W.Being → ℝ) {F F₁ G : C.State → ℝ} {α β : ℝ}
    (hG : ∀ s, 0 ≤ G s) (hdeter : ∀ s, F₁ s + α * G s = F s)
    (hDd : ∀ s, C.welfare lD s d = base s d - F s) (hDc : ∀ s, C.welfare lD s c = base s c - β * F s)
    (hSd : ∀ s, C.welfare lS s d = base s d - (F₁ s + α * G s))
    (hSc : ∀ s, C.welfare lS s c = base s c - (β * F₁ s + G s))
    (hout : ∀ s b, b ≠ d → b ≠ c → C.welfare lS s b = C.welfare lD s b)
    (hstrict : α * β < 1) (hpos : ∃ s, 0 < G s) : ¬ C.Justified lS := fun h =>
  h.2 lD hD (superior_of_paretoBetter
    (doer_sanction_paretoBetter hdc base hG hdeter hDd hDc hSd hSc hout hstrict hpos))

theorem sibling_sanction_not_justifiedAPG (cap : W.Being → Prop) {lD lS : C.Law} {d c : W.Being} (hdc : d ≠ c)
    (hD : lD ∈ C.feasible)
    (base : C.State → W.Being → ℝ) {F F₁ G : C.State → ℝ} {α β : ℝ}
    (hG : ∀ s, 0 ≤ G s) (hdeter : ∀ s, F₁ s + α * G s = F s)
    (hDd : ∀ s, C.welfare lD s d = base s d - F s) (hDc : ∀ s, C.welfare lD s c = base s c - β * F s)
    (hSd : ∀ s, C.welfare lS s d = base s d - (F₁ s + α * G s))
    (hSc : ∀ s, C.welfare lS s c = base s c - (β * F₁ s + G s))
    (hout : ∀ s b, b ≠ d → b ≠ c → C.welfare lS s b = C.welfare lD s b)
    (hstrict : α * β < 1) (hpos : ∃ s, 0 < G s) : ¬ C.JustifiedAPG cap lS := fun h =>
  h.2 lD hD (superiorAPG_of_paretoBetter cap
    (doer_sanction_paretoBetter hdc base hG hdeter hDd hDc hSd hSc hout hstrict hpos))

theorem doer_law_noFC {φ : ℝ → ℝ} (hφ : Chooser φ) {F α β : ℝ} (hF : 0 ≤ F) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : α * (1 + β) ≤ 1) : φ 0 + φ (-(F / α)) ≤ φ (-F) + φ (-(β * F)) := by
  have hFa : F * (1 + β) ≤ F / α := by
    rw [le_div_iff₀ hα]; nlinarith
  rcases le_total β 1 with hb1 | hb1
  · have hpull := SettledFamilies.concave_pull hφ.2 (a := 0) (b := -(F / α)) (d := β * F)
      (mul_nonneg hβ hF) (by nlinarith)
    have hm : φ (-(F / α) + β * F) ≤ φ (-F) := hφ.1 (by linarith)
    rw [zero_sub] at hpull
    linarith
  · have hpull := SettledFamilies.concave_pull hφ.2 (a := 0) (b := -(F / α)) (d := F) hF (by nlinarith)
    have hm : φ (-(F / α) + F) ≤ φ (-(β * F)) := hφ.1 (by nlinarith)
    rw [zero_sub] at hpull
    linarith

theorem noFC_split :
    (-2 : ℝ) + -1 < 0 + -(2 / (3 / 4)) ∧
      min (0 : ℝ) (-2) + min (-(2 / (3 / 4))) (-2) < min (-2 : ℝ) (-2) + min (-1) (-2) := by
  norm_num

theorem noFC_split_gen {F α β : ℝ} (hF : 0 < F) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β) (hαβ : α * β < 1)
    (h : 1 < α * (1 + β)) :
    -F + -(β * F) < 0 + -(F / α) ∧
      min 0 (-F) + min (-(F / α)) (-F) < min (-F) (-F) + min (-(β * F)) (-F) := by
  have h1 : F < F / α := by rw [lt_div_iff₀ hα]; nlinarith
  have h2 : β * F < F / α := by rw [lt_div_iff₀ hα]; nlinarith
  have h3 : F / α < F * (1 + β) := by rw [div_lt_iff₀ hα]; nlinarith
  refine ⟨by linarith, ?_⟩
  rw [min_eq_right (by linarith : -F ≤ 0), min_eq_left (by linarith : -(F / α) ≤ -F), min_self]
  rcases le_total β 1 with hb | hb
  · rw [min_eq_right (by nlinarith : -F ≤ -(β * F))]; linarith
  · rw [min_eq_left (by nlinarith : -(β * F) ≤ -F)]; linarith

theorem noFC_reversed {φ : ℝ → ℝ} (hφ : Chooser φ) {F β : ℝ} (hF : 0 ≤ F) (hβ : 0 ≤ β) :
    φ (-F) + φ (-(β * F)) ≤ φ 0 + φ (-(F / 1)) ∧ (0 < F → 0 < β → -F + -(β * F) < 0 + -(F / 1)) := by
  refine ⟨?_, fun hF' hβ' => by rw [div_one]; nlinarith⟩
  have := hφ.1 (show -(β * F) ≤ 0 by nlinarith)
  rw [div_one]; linarith

end Copies

end Lex.ReadingsDerived
