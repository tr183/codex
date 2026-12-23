import Lex.CoreAPG

open Finset Filter

namespace Lex.CaseLot

open Classical
open Contract

variable {W : World} (C : Contract W)

theorem valueAPG_eq_of_own {cap : W.Being → Prop} {l l' : C.Law}
    (h : ∀ (b : W.Being) (φ : ℝ → ℝ),
      ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s b) =
        ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l') s b))
    (T : ℕ) (φ : ℝ → ℝ) : C.valueAPG cap T φ l = C.valueAPG cap T φ l' := by
  unfold Contract.valueAPG
  rw [C.valueP_eq_beings, C.valueP_eq_beings]
  exact Finset.sum_congr rfl fun b _ => by rw [h b φ]

theorem own_of {cap : W.Being → Prop} {l l' : C.Law}
    (hc : ∀ b, cap b → ∀ s, C.conductPart (C.welfare l) s b = C.conductPart (C.welfare l') s b)
    (hn : ∀ b, ¬ cap b → ∀ φ : ℝ → ℝ,
      ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) = ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b))
    (b : W.Being) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l) s b) =
      ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare l') s b) := by
  by_cases hb : cap b
  · simp only [Contract.apgProfile, if_pos hb]
    exact Finset.sum_congr rfl fun s _ => by rw [hc b hb s]
  · simp only [Contract.apgProfile, if_neg hb]
    exact hn b hb φ

section Transfer

variable {C} {cap : W.Being → Prop} {l l' : C.Law}

theorem prefersAPG_left_iff (hv : ∀ T φ, C.valueAPG cap T φ l = C.valueAPG cap T φ l') (m : C.Law) :
    C.PrefersAPG cap l m ↔ C.PrefersAPG cap l' m := by
  simp only [Contract.PrefersAPG, hv]

theorem prefersAPG_right_iff (hv : ∀ T φ, C.valueAPG cap T φ l = C.valueAPG cap T φ l') (m : C.Law) :
    C.PrefersAPG cap m l ↔ C.PrefersAPG cap m l' := by
  simp only [Contract.PrefersAPG, hv]

theorem superiorAPG_left_iff (hv : ∀ T φ, C.valueAPG cap T φ l = C.valueAPG cap T φ l') (m : C.Law) :
    C.SuperiorAPG cap l m ↔ C.SuperiorAPG cap l' m := by
  simp only [Contract.SuperiorAPG, Contract.PrefersAPG, hv]

theorem superiorAPG_right_iff (hv : ∀ T φ, C.valueAPG cap T φ l = C.valueAPG cap T φ l') (m : C.Law) :
    C.SuperiorAPG cap m l ↔ C.SuperiorAPG cap m l' := by
  simp only [Contract.SuperiorAPG, Contract.PrefersAPG, hv]

end Transfer

section Lots

variable {S0 : Type}

def FairLot (β : C.State → S0) (t : ℝ) (σ : C.State → Bool) : Prop :=
  ∀ F : S0 → Bool → ℝ, ∑ s ∈ C.states, C.prob s * F (β s) (σ s) =
    ∑ s ∈ C.states, C.prob s * (t * F (β s) true + (1 - t) * F (β s) false)

def TurnsOn (β : C.State → S0) (X Y : S0 → W.Being → ℝ) (σ : W.Being → C.State → Bool) (l : C.Law) : Prop :=
  ∀ s b, C.welfare l s b = if σ b s then X (β s) b else Y (β s) b

theorem lot_sum {β : C.State → S0} {t : ℝ} {X Y : S0 → W.Being → ℝ} {σ : W.Being → C.State → Bool} {l : C.Law}
    (b : W.Being) (hσ : FairLot C β t (σ b)) (hl : TurnsOn C β X Y σ l) (H : S0 → ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * H (β s) (C.welfare l s b) =
      ∑ s ∈ C.states, C.prob s * (t * H (β s) (X (β s) b) + (1 - t) * H (β s) (Y (β s) b)) := by
  have key := hσ (fun z c => H z (if c then X z b else Y z b))
  calc ∑ s ∈ C.states, C.prob s * H (β s) (C.welfare l s b)
      = ∑ s ∈ C.states, C.prob s * (fun z (c : Bool) => H z (if c then X z b else Y z b)) (β s) (σ b s) :=
        Finset.sum_congr rfl fun s _ => by rw [hl s b]
    _ = _ := key
    _ = _ := by simp

theorem classNum_lot {β : C.State → S0} {κ : S0 → W.Being → Bool} (hκ : ∀ s, C.conduct s = κ (β s)) {t : ℝ}
    {X Y : S0 → W.Being → ℝ} {σ : W.Being → C.State → Bool} {l : C.Law} (b : W.Being)
    (hσ : FairLot C β t (σ b)) (hl : TurnsOn C β X Y σ l) (s : C.State) :
    ∑ s' ∈ C.states.filter (fun s' => C.conduct s' = C.conduct s), C.prob s' * C.welfare l s' b =
      ∑ s' ∈ C.states, C.prob s' * (t * (if κ (β s') = C.conduct s then X (β s') b else 0) +
        (1 - t) * (if κ (β s') = C.conduct s then Y (β s') b else 0)) := by
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (lot_sum C b hσ hl (fun z v => if κ z = C.conduct s then v else 0))
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [hκ s']
  split_ifs <;> simp

theorem conductPart_lots {β : C.State → S0} {κ : S0 → W.Being → Bool} (hκ : ∀ s, C.conduct s = κ (β s)) {t : ℝ}
    {X Y : S0 → W.Being → ℝ} {σ σ' : W.Being → C.State → Bool} {l l' : C.Law} (b : W.Being)
    (hσ : FairLot C β t (σ b)) (hσ' : FairLot C β t (σ' b))
    (hl : TurnsOn C β X Y σ l) (hl' : TurnsOn C β X Y σ' l') (s : C.State) :
    C.conductPart (C.welfare l) s b = C.conductPart (C.welfare l') s b := by
  unfold Contract.conductPart
  rw [classNum_lot C hκ b hσ hl s, classNum_lot C hκ b hσ' hl' s]

theorem valueAPG_lots_eq {β : C.State → S0} {κ : S0 → W.Being → Bool} (hκ : ∀ s, C.conduct s = κ (β s)) {t : ℝ}
    {X Y : S0 → W.Being → ℝ} {σ σ' : W.Being → C.State → Bool} {l l' : C.Law}
    (hσ : ∀ b, FairLot C β t (σ b)) (hσ' : ∀ b, FairLot C β t (σ' b))
    (hl : TurnsOn C β X Y σ l) (hl' : TurnsOn C β X Y σ' l') (cap : W.Being → Prop) (T : ℕ) (φ : ℝ → ℝ) :
    C.valueAPG cap T φ l = C.valueAPG cap T φ l' :=
  valueAPG_eq_of_own C (own_of C (fun b _ s => conductPart_lots C hκ b (hσ b) (hσ' b) hl hl' s)
    (fun b _ φ => (lot_sum C b (hσ b) hl fun _ v => φ v).trans (lot_sum C b (hσ' b) hl' fun _ v => φ v).symm)) T φ

theorem superiorAPG_lots_iff {β : C.State → S0} {κ : S0 → W.Being → Bool} (hκ : ∀ s, C.conduct s = κ (β s))
    {t : ℝ} {X Y : S0 → W.Being → ℝ} {σ σ' : W.Being → C.State → Bool} {l l' : C.Law}
    (hσ : ∀ b, FairLot C β t (σ b)) (hσ' : ∀ b, FairLot C β t (σ' b))
    (hl : TurnsOn C β X Y σ l) (hl' : TurnsOn C β X Y σ' l') (cap : W.Being → Prop) (m : C.Law) :
    (C.SuperiorAPG cap l m ↔ C.SuperiorAPG cap l' m) ∧ (C.SuperiorAPG cap m l ↔ C.SuperiorAPG cap m l') :=
  ⟨superiorAPG_left_iff (fun T φ => valueAPG_lots_eq C hκ hσ hσ' hl hl' cap T φ) m,
    superiorAPG_right_iff (fun T φ => valueAPG_lots_eq C hκ hσ hσ' hl hl' cap T φ) m⟩

theorem conductPart_lots_sum {K : Type} (ks : Finset K) {β : C.State → S0} {κ : S0 → W.Being → Bool}
    (hκ : ∀ s, C.conduct s = κ (β s)) {t : ℝ} {X Y : K → S0 → W.Being → ℝ}
    {σ σ' : K → W.Being → C.State → Bool} {l l' : C.Law} (b : W.Being)
    (hσ : ∀ k ∈ ks, FairLot C β t (σ k b)) (hσ' : ∀ k ∈ ks, FairLot C β t (σ' k b))
    (hl : ∀ s, C.welfare l s b = ∑ k ∈ ks, if σ k b s then X k (β s) b else Y k (β s) b)
    (hl' : ∀ s, C.welfare l' s b = ∑ k ∈ ks, if σ' k b s then X k (β s) b else Y k (β s) b) (s : C.State) :
    C.conductPart (C.welfare l) s b = C.conductPart (C.welfare l') s b := by
  unfold Contract.conductPart
  congr 1
  have one : ∀ (ρ : K → W.Being → C.State → Bool), (∀ k ∈ ks, FairLot C β t (ρ k b)) →
      ∀ k ∈ ks, ∑ s' ∈ C.states, (if C.conduct s' = C.conduct s then
          C.prob s' * (if ρ k b s' then X k (β s') b else Y k (β s') b) else 0) =
        ∑ s' ∈ C.states, C.prob s' * (t * (if κ (β s') = C.conduct s then X k (β s') b else 0) +
          (1 - t) * (if κ (β s') = C.conduct s then Y k (β s') b else 0)) := by
    intro ρ hρ k hk
    have key := hρ k hk (fun z c => if κ z = C.conduct s then (if c then X k z b else Y k z b) else 0)
    refine Eq.trans ?_ (Eq.trans key ?_)
    · refine Finset.sum_congr rfl fun s' _ => ?_
      simp only [hκ s']
      by_cases h : κ (β s') = C.conduct s <;> by_cases h2 : ρ k b s' = true <;> simp [h, h2]
    · refine Finset.sum_congr rfl fun s' _ => ?_
      by_cases h : κ (β s') = C.conduct s <;> simp [h]
  have expand : ∀ (w : C.State → ℝ) (g : K → C.State → ℝ), (∀ s', w s' = ∑ k ∈ ks, g k s') →
      ∑ s' ∈ C.states.filter (fun s' => C.conduct s' = C.conduct s), C.prob s' * w s' =
        ∑ k ∈ ks, ∑ s' ∈ C.states, (if C.conduct s' = C.conduct s then C.prob s' * g k s' else 0) := by
    intro w g hw
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hw s', Finset.mul_sum]
    split_ifs with h <;> simp [h]
  rw [expand (fun s' => C.welfare l s' b) _ hl, expand (fun s' => C.welfare l' s' b) _ hl']
  exact Finset.sum_congr rfl fun k hk => (one σ hσ k hk).trans (one σ' hσ' k hk).symm

theorem valueAPG_cases_eq {K : Type} {cap : W.Being → Prop} (ks : W.Being → Finset K) {β : C.State → S0}
    {κ : S0 → W.Being → Bool} (hκ : ∀ s, C.conduct s = κ (β s)) {t : ℝ} {X Y : K → S0 → W.Being → ℝ}
    {σ σ' : K → W.Being → C.State → Bool} {U V : S0 → W.Being → ℝ} {ρ ρ' : W.Being → C.State → Bool}
    {l l' : C.Law}
    (hσ : ∀ b, cap b → ∀ k ∈ ks b, FairLot C β t (σ k b)) (hσ' : ∀ b, cap b → ∀ k ∈ ks b, FairLot C β t (σ' k b))
    (hl : ∀ b, cap b → ∀ s, C.welfare l s b = ∑ k ∈ ks b, if σ k b s then X k (β s) b else Y k (β s) b)
    (hl' : ∀ b, cap b → ∀ s, C.welfare l' s b = ∑ k ∈ ks b, if σ' k b s then X k (β s) b else Y k (β s) b)
    (hρ : ∀ b, ¬ cap b → FairLot C β t (ρ b)) (hρ' : ∀ b, ¬ cap b → FairLot C β t (ρ' b))
    (hn : ∀ b, ¬ cap b → ∀ s, C.welfare l s b = if ρ b s then U (β s) b else V (β s) b)
    (hn' : ∀ b, ¬ cap b → ∀ s, C.welfare l' s b = if ρ' b s then U (β s) b else V (β s) b)
    (T : ℕ) (φ : ℝ → ℝ) : C.valueAPG cap T φ l = C.valueAPG cap T φ l' := by
  refine valueAPG_eq_of_own C (own_of C (fun b hb s => conductPart_lots_sum C (ks b) hκ b (hσ b hb) (hσ' b hb)
    (hl b hb) (hl' b hb) s) (fun b hb φ => ?_)) T φ
  have h1 : ∀ s, C.welfare l s b = if ρ b s then U (β s) b else V (β s) b := hn b hb
  have h2 : ∀ s, C.welfare l' s b = if ρ' b s then U (β s) b else V (β s) b := hn' b hb
  have key := hρ b hb (fun z c => φ (if c then U z b else V z b))
  have key' := hρ' b hb (fun z c => φ (if c then U z b else V z b))
  calc ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b)
      = ∑ s ∈ C.states, C.prob s * (fun z (c : Bool) => φ (if c then U z b else V z b)) (β s) (ρ b s) :=
        Finset.sum_congr rfl fun s _ => by rw [h1 s]
    _ = _ := key
    _ = _ := key'.symm
    _ = ∑ s ∈ C.states, C.prob s * φ (C.welfare l' s b) :=
        Finset.sum_congr rfl fun s _ => by rw [h2 s]

end Lots

noncomputable def common (t : ℝ) (c : Bool × Bool) : ℝ :=
  if c.1 = c.2 then (if c.1 then t else 1 - t) else 0

noncomputable def indep (t : ℝ) (c : Bool × Bool) : ℝ :=
  (if c.1 then t else 1 - t) * (if c.2 then t else 1 - t)

theorem marginal_common (t : ℝ) :
    (∑ c : Bool × Bool, common t c * (if c.1 then 1 else 0) = t) ∧
      (∑ c : Bool × Bool, common t c * (if c.2 then 1 else 0) = t) ∧ ∑ c : Bool × Bool, common t c = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [common, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem marginal_indep (t : ℝ) :
    (∑ c : Bool × Bool, indep t c * (if c.1 then 1 else 0) = t) ∧
      (∑ c : Bool × Bool, indep t c * (if c.2 then 1 else 0) = t) ∧ ∑ c : Bool × Bool, indep t c = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [indep, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem joint_lots_differ {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∑ c : Bool × Bool, common t c * (if c.1 && c.2 then 1 else 0) = t ∧
      ∑ c : Bool × Bool, indep t c * (if c.1 && c.2 then 1 else 0) = t ^ 2 ∧ t ^ 2 ≠ t := by
  refine ⟨?_, ?_, ?_⟩
  · simp [common, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp [indep, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  intro h
  nlinarith

theorem spread_differs :
    ∑ c : Bool × Bool, common (1 / 2) c *
        min ((if c.1 then (1 : ℝ) else 0) + (if c.2 then 1 else 0)) 1 = 1 / 2 ∧
      ∑ c : Bool × Bool, indep (1 / 2) c *
        min ((if c.1 then (1 : ℝ) else 0) + (if c.2 then 1 else 0)) 1 = 3 / 4 := by
  refine ⟨?_, ?_⟩ <;> simp [common, indep, Fintype.sum_prod_type, Fintype.sum_bool, min_def] <;> norm_num

noncomputable def lotPower (i : Bool) (c : Bool × Bool) : ℝ :=
  if (if i then c.1 else c.2) then 1 / 4 else 0

theorem power_alike_common {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∀ c : Bool × Bool, common t c ≠ 0 → lotPower true c = lotPower false c := by
  rintro ⟨a, b⟩ hc
  cases a <;> cases b <;> simp_all [common, lotPower]

theorem power_not_alike_indep {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ c : Bool × Bool, indep t c ≠ 0 ∧ lotPower true c ≠ lotPower false c := by
  refine ⟨(true, false), ?_, ?_⟩
  · simp only [indep, if_true, Bool.false_eq_true, if_false]
    exact mul_ne_zero h0.ne' (by linarith)
  · simp [lotPower]

section Proviso

variable {C}

theorem alike_congr {l l' : C.Law} (hp : ∀ s d x, C.power l s d x = C.power l' s d x) (b b' : W.Being) :
    C.Alike l b b' ↔ C.Alike l' b b' := by
  simp only [Contract.Alike, hp]

theorem equalRightsAlike_congr {l l' : C.Law} (hh : ∀ b r, C.holds l b r ↔ C.holds l' b r)
    (hp : ∀ s d x, C.power l s d x = C.power l' s d x) :
    C.EqualRightsAmong (C.Alike l) l ↔ C.EqualRightsAmong (C.Alike l') l' := by
  simp only [Contract.EqualRightsAmong, Contract.Alike, hp, hh]

theorem rightsAmong_congr {l l' : C.Law} (hh : ∀ b r, C.holds l b r ↔ C.holds l' b r)
    (alike : W.Being → W.Being → Prop) : C.EqualRightsAmong alike l ↔ C.EqualRightsAmong alike l' := by
  simp only [Contract.EqualRightsAmong, hh]

theorem rightsTest_of_lots {l l' : C.Law} (hh : ∀ b r, C.holds l b r ↔ C.holds l' b r)
    (hT : AlikeReading.TiedAlike C id l l') : RightsTest C l ↔ RightsTest C l' :=
  AlikeReading.rightsTestR_congr hh hT

theorem rightsTest_of_lots_uniform {l l' : C.Law} (hh : ∀ b r, C.holds l b r ↔ C.holds l' b r)
    (hu : ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r)) : RightsTest C l ↔ RightsTest C l' :=
  rightsTest_of_lots hh (AlikeReading.TiedAlike.of_uniform hu)

theorem consentExcused_congr {l l' : C.Law} (hs : ∀ s b, C.suffering l s b = C.suffering l' s b)
    (hc : ∀ s b, C.consents l s b ↔ C.consents l' s b) (m : C.Law) :
    (C.ConsentExcused l m ↔ C.ConsentExcused l' m) ∧ (C.ConsentExcused m l ↔ C.ConsentExcused m l') := by
  refine ⟨?_, ?_⟩ <;> simp only [Contract.ConsentExcused, hs, hc]

end Proviso

end Lex.CaseLot
