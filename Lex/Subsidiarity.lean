import Lex.Assemble

open Finset Filter

namespace Lex.Subsidiarity

open Contract (expect value_eq prefers_of_expect superior_of_expect prefers_trans superior_of_superior_of_prefers
  not_prefers_of_superior superior_irrefl value_congr justified_congr AsWell Capable pBad sum_ite_bad same_chance
  chord_le two_point expect_id_sub pBad_nonneg pBad_pos)

variable {W : World} {C : Contract W}

section Bridge

variable (C) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)

structure Reassign : Prop where
  feasible : ∀ l ∈ C.feasible, ∀ t j, can j t → move l t j ∈ C.feasible
  assigned : ∀ l t j, C.assigned (move l t j) t = j
  self : ∀ l t s b, C.welfare (move l t (C.assigned l t)) s b = C.welfare l s b
  twice : ∀ l t j k s b, C.welfare (move (move l t j) t k) s b = C.welfare (move l t k) s b

structure AbleReading : Prop where
  able_iff : ∀ j t, C.able j t ↔ Capable C move can j t

structure Devolution : Prop where
  gain : ∀ l ∈ C.feasible, ∀ t j k, C.smaller j k → C.able j t → can k t →
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ (move l t k) < C.value T φ (move l t j)

structure Unable : Prop where
  costly : ∀ l ∈ C.feasible, ∀ t, ¬ C.able (C.assigned l t) t → ∃ l' ∈ C.feasible, C.Superior l' l

variable {C move can}

theorem Devolution.of_pareto
    (h : ∀ l ∈ C.feasible, ∀ t j k, C.smaller j k → C.able j t → can k t →
      C.ParetoBetter (move l t j) (move l t k)) : Devolution C move can :=
  ⟨fun l hl t j k hjk hj hk => (Contract.superior_of_paretoBetter (h l hl t j k hjk hj hk)).2⟩

theorem Devolution.of_superior
    (h : ∀ l ∈ C.feasible, ∀ t j k, C.smaller j k → C.able j t → can k t →
      C.Superior (move l t j) (move l t k)) : Devolution C move can :=
  ⟨fun l hl t j k hjk hj hk => (h l hl t j k hjk hj hk).2⟩

theorem Reassign.prefers_self (hR : Reassign C move can) (l : C.Law) (t : C.Task) :
    C.Prefers (move l t (C.assigned l t)) l :=
  Contract.prefers_of_le fun s b => (hR.self l t s b).ge

theorem Justified.able_assigned {l : C.Law} (h : C.Justified l) (hU : Unable C) (t : C.Task) :
    C.able (C.assigned l t) t := by
  by_contra hn
  obtain ⟨l', hl', hs⟩ := hU.costly l h.1 t hn
  exact h.2 l' hl' hs

theorem Justified.no_smaller_able {l : C.Law} (h : C.Justified l) (hR : Reassign C move can)
    (hA : AbleReading C move can) (hH : Devolution C move can) {t : C.Task} (hk : can (C.assigned l t) t)
    {j : C.Level} (hj : C.smaller j (C.assigned l t)) : ¬ C.able j t := by
  intro hja
  obtain ⟨-, hcj, hwell⟩ := (hA.able_iff j t).1 hja
  obtain ⟨φ, hφ, hev⟩ := hH.gain l h.1 t j _ hj hja hk
  have hsup : C.Superior (move l t j) (move l t (C.assigned l t)) := ⟨hwell l h.1 _ hj hk, φ, hφ, hev⟩
  exact h.2 _ (hR.feasible l h.1 t j hcj) (superior_of_superior_of_prefers hsup (hR.prefers_self l t))

theorem Justified.subsidiary {l : C.Law} (h : C.Justified l) (hR : Reassign C move can)
    (hA : AbleReading C move can) (hH : Devolution C move can) (hU : Unable C) : C.Subsidiary l := fun t =>
  have h1 := Justified.able_assigned h hU t
  ⟨h1, fun _ hj => Justified.no_smaller_able h hR hA hH ((hA.able_iff _ t).1 h1).2.1 hj⟩

theorem Justified.move_down {l : C.Law} (h : C.Justified l) (hR : Reassign C move can)
    (hA : AbleReading C move can) {t : C.Task} {j : C.Level} (hj : C.smaller j (C.assigned l t))
    (hja : C.able j t) (hk : can (C.assigned l t) t) : C.Justified (move l t j) := by
  obtain ⟨-, hcj, hwell⟩ := (hA.able_iff j t).1 hja
  exact ⟨hR.feasible l h.1 t j hcj, fun l' hl' hs =>
    h.2 l' hl' (superior_of_superior_of_prefers hs (prefers_trans (hwell l h.1 _ hj hk) (hR.prefers_self l t)))⟩

theorem exists_subsidiary_at (hwf : WellFounded C.smaller) {l : C.Law} (h : C.Justified l)
    (hR : Reassign C move can) (hA : AbleReading C move can) (t : C.Task) (ha : C.able (C.assigned l t) t) :
    ∃ l', C.Justified l' ∧ C.able (C.assigned l' t) t ∧
      ∀ j, C.smaller j (C.assigned l' t) → ¬ C.able j t := by
  have hcan : ∀ j, C.able j t → can j t := fun j hj => ((hA.able_iff j t).1 hj).2.1
  obtain ⟨j, ⟨hja, hjJ⟩, hmin⟩ := hwf.has_min {j | C.able j t ∧ C.Justified (move l t j)}
    ⟨C.assigned l t, ha, justified_congr h (hR.feasible l h.1 t _ (hcan _ ha)) (hR.self l t)⟩
  refine ⟨move l t j, hjJ, by rw [hR.assigned]; exact hja, fun j' hj' hj'a => ?_⟩
  rw [hR.assigned] at hj'
  have hJ := Justified.move_down hjJ hR hA (t := t) (j := j') (by rwa [hR.assigned]) hj'a
    (by rw [hR.assigned]; exact hcan j hja)
  exact hmin j' ⟨hj'a, justified_congr hJ (hR.feasible l h.1 t j' (hcan j' hj'a))
    fun s b => (hR.twice l t j j' s b).symm⟩ hj'

variable (C move can)

structure DevolutionC : Prop where
  gain : ∀ l ∈ C.feasible, ∀ t j k, C.smaller j k → Capable C move can j t → can k t →
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ (move l t k) < C.value T φ (move l t j)

structure UnableC : Prop where
  costly : ∀ l ∈ C.feasible, ∀ t, ¬ Capable C move can (C.assigned l t) t → ∃ l' ∈ C.feasible, C.Superior l' l

variable {C move can}

theorem Devolution.toC (hA : AbleReading C move can) (hH : Devolution C move can) : DevolutionC C move can :=
  ⟨fun l hl t j k hjk hj hk => hH.gain l hl t j k hjk ((hA.able_iff j t).2 hj) hk⟩

theorem Unable.toC (hA : AbleReading C move can) (hU : Unable C) : UnableC C move can :=
  ⟨fun l hl t hn => hU.costly l hl t fun ha => hn ((hA.able_iff _ t).1 ha)⟩

theorem Justified.subsidiaryCapable {l : C.Law} (h : C.Justified l) (hR : Reassign C move can)
    (hH : DevolutionC C move can) (hU : UnableC C move can) : C.SubsidiaryCapable move can l := by
  intro t
  have h1 : Capable C move can (C.assigned l t) t := by
    by_contra hn
    obtain ⟨l', hl', hs⟩ := hU.costly l h.1 t hn
    exact h.2 l' hl' hs
  refine ⟨h1, fun j hj hjc => ?_⟩
  obtain ⟨φ, hφ, hev⟩ := hH.gain l h.1 t j _ hj hjc h1.2.1
  have hsup : C.Superior (move l t j) (move l t (C.assigned l t)) := ⟨hjc.2.2 l h.1 _ hj h1.2.1, φ, hφ, hev⟩
  exact h.2 _ (hR.feasible l h.1 t j hjc.2.1) (superior_of_superior_of_prefers hsup (hR.prefers_self l t))

end Bridge

theorem uniform_short {β J G : Type*} {home : β → J} {best : J → G} {u : β → G → ℝ}
    (hpeak : ∀ b g, g ≠ best (home b) → u b g < u b (best (home b))) {b₁ b₂ : β}
    (hdiff : best (home b₁) ≠ best (home b₂)) (g : G) : ∃ b, u b g < u b (best (home b)) := by
  by_cases h : g = best (home b₁)
  · exact ⟨b₂, hpeak b₂ g (h ▸ hdiff)⟩
  · exact ⟨b₁, hpeak b₁ g h⟩

theorem oates_paretoBetter {J G : Type*} {home : W.Being → J} {best : J → G} {u : C.State → W.Being → G → ℝ}
    {g : G} {lloc lcen : C.Law} (hloc : ∀ s b, C.welfare lloc s b = u s b (best (home b)))
    (hcen : ∀ s b, C.welfare lcen s b = u s b g)
    (hpeak : ∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) {b₁ b₂ : W.Being}
    (hdiff : best (home b₁) ≠ best (home b₂)) (s₀ : C.State) : C.ParetoBetter lloc lcen := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [hloc, hcen]
    by_cases hg : g = best (home b)
    · rw [hg]
    · exact (hpeak s b g hg).le
  · obtain ⟨b, hb⟩ := uniform_short (hpeak s₀) hdiff g
    exact ⟨s₀, b, by rw [hloc, hcen]; exact hb⟩

theorem oates_not_justified {J G : Type*} {home : W.Being → J} {best : J → G}
    {u : C.State → W.Being → G → ℝ} {g : G} {lloc lcen : C.Law} (hf : lloc ∈ C.feasible)
    (hloc : ∀ s b, C.welfare lloc s b = u s b (best (home b))) (hcen : ∀ s b, C.welfare lcen s b = u s b g)
    (hpeak : ∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) {b₁ b₂ : W.Being}
    (hdiff : best (home b₁) ≠ best (home b₂)) (s₀ : C.State) : ¬ C.Justified lcen :=
  fun h => h.2 lloc hf (Contract.superior_of_paretoBetter (oates_paretoBetter hloc hcen hpeak hdiff s₀))

theorem oates_sum {β J G : Type*} [DecidableEq J] (S : Finset β) (home : β → J) (c : β → ℝ)
    (u : β → G → ℝ) (loc : J → G)
    (hloc : ∀ j g, ∑ b ∈ S with home b = j, c b * u b g ≤ ∑ b ∈ S with home b = j, c b * u b (loc j))
    (g : G) : ∑ b ∈ S, c b * u b g ≤ ∑ b ∈ S, c b * u b (loc (home b)) := by
  have hm : ∀ b ∈ S, home b ∈ S.image home := fun b hb => Finset.mem_image_of_mem home hb
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_le_sum fun j _ => (hloc j g).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.1 hb).2]

section Spillover

variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def spill (σ : ℝ) (p : J → ℝ) (i : J) : ℝ :=
  p i - p i ^ 2 / 2 + σ * ∑ k ∈ Finset.univ.erase i, p k

def LocalEquilibrium (σ : ℝ) (p : J → ℝ) : Prop :=
  ∀ i x, spill σ (Function.update p i x) i ≤ spill σ p i

theorem localEquilibrium_eq_one {σ : ℝ} {p : J → ℝ} (hp : LocalEquilibrium σ p) (i : J) : p i = 1 := by
  have h := hp i 1
  have hs : ∑ k ∈ Finset.univ.erase i, Function.update p i 1 k = ∑ k ∈ Finset.univ.erase i, p k :=
    Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  simp only [spill, Function.update_self, hs] at h
  have h2 : (p i - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p i - 1)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  linarith

noncomputable def joint (σ : ℝ) : ℝ := 1 + ((Fintype.card J : ℝ) - 1) * σ

theorem sum_erase_const (i : J) (a : ℝ) :
    ∑ k ∈ Finset.univ.erase i, (fun _ : J => a) k = ((Fintype.card J : ℝ) - 1) * a := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩)]
  simp

theorem joint_best (σ : ℝ) (g : ℝ) (i : J) :
    spill σ (fun _ => g) i ≤ spill σ (fun _ => joint (J := J) σ) i := by
  simp only [spill, sum_erase_const, joint]
  nlinarith [sq_nonneg (g - (1 + ((Fintype.card J : ℝ) - 1) * σ))]

theorem spill_internalized {σ : ℝ} (hσ : σ ≠ 0) (hJ : 2 ≤ Fintype.card J) {p : J → ℝ}
    (hp : LocalEquilibrium σ p) (i : J) : spill σ p i < spill σ (fun _ => joint (J := J) σ) i := by
  have hp1 : p = fun _ => 1 := funext (localEquilibrium_eq_one hp)
  subst hp1
  simp only [spill, sum_erase_const, joint]
  have hm : (1 : ℝ) ≤ (Fintype.card J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have hpos : 0 < (((Fintype.card J : ℝ) - 1) * σ) ^ 2 := by
    have : ((Fintype.card J : ℝ) - 1) * σ ≠ 0 := mul_ne_zero (by linarith) hσ
    positivity
  nlinarith [hpos]

theorem spill_paretoBetter {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0) (hJ : 2 ≤ Fintype.card J)
    {p : J → ℝ} (hp : LocalEquilibrium σ p) {lown lint : C.Law}
    (hown : ∀ s b, C.welfare lown s b = spill σ p (home b))
    (hint : ∀ s b, C.welfare lint s b = spill σ (fun _ => joint (J := J) σ) (home b)) (s₀ : C.State)
    (b₀ : W.Being) : C.ParetoBetter lint lown :=
  ⟨fun s b => by rw [hown, hint]; exact (spill_internalized hσ hJ hp _).le,
    s₀, b₀, by rw [hown, hint]; exact spill_internalized hσ hJ hp _⟩

end Spillover

section Containment

open Classical

theorem containment_mean (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} {holder : ι → W.Being} {q : ι → ℝ} {ch : W.Being}
    (K : ℝ) (hq1 : ∑ u ∈ U, q u = 1) (hact : ∀ u ∈ U, W.actor (holder u)) (hch : W.actor ch) :
    ∑ s ∈ C.states, C.prob s * (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s ch then K else 0) := by
  calc _ = ∑ u ∈ U, q u * ∑ s ∈ C.states, C.prob s * (if C.bad s (holder u) then K else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ u ∈ U, q u * ∑ s ∈ C.states, C.prob s * (if C.bad s ch then K else 0) :=
        Finset.sum_congr rfl fun u hu => by rw [same_chance hE (hact u hu) hch]
    _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]

theorem containment_convex (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} {holder : ι → W.Being} {q : ι → ℝ} {ch : W.Being}
    (K : ℝ) {D : ℝ → ℝ} (hD : ConvexOn ℝ Set.univ D) (hq : ∀ u ∈ U, 0 ≤ q u)
    (hq1 : ∑ u ∈ U, q u = 1)
    (hact : ∀ u ∈ U, W.actor (holder u)) (hch : W.actor ch) :
    ∑ s ∈ C.states, C.prob s * D (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) ≤
      ∑ s ∈ C.states, C.prob s * D (if C.bad s ch then K else 0) := by
  calc _ ≤ ∑ s ∈ C.states, C.prob s * ∑ u ∈ U, q u * D (if C.bad s (holder u) then K else 0) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
        have := hD.map_sum_le (t := U) (w := q) (p := fun u => if C.bad s (holder u) then K else 0) hq hq1
          (fun _ _ => Set.mem_univ _)
        simpa only [smul_eq_mul] using this
    _ = ∑ u ∈ U, q u * ∑ s ∈ C.states, C.prob s * D (if C.bad s (holder u) then K else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ u ∈ U, q u * ∑ s ∈ C.states, C.prob s * D (if C.bad s ch then K else 0) :=
        Finset.sum_congr rfl fun u hu => by simp only [apply_ite D]; rw [same_chance hE (hact u hu) hch]
    _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]

theorem containment_stopLoss (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} {holder : ι → W.Being} {q : ι → ℝ} {ch : W.Being}
    (K x : ℝ) (hq : ∀ u ∈ U, 0 ≤ q u) (hq1 : ∑ u ∈ U, q u = 1) (hact : ∀ u ∈ U, W.actor (holder u))
    (hch : W.actor ch) :
    ∑ s ∈ C.states, C.prob s * max ((∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) - x) 0 ≤
      ∑ s ∈ C.states, C.prob s * max ((if C.bad s ch then K else 0) - x) 0 :=
  containment_convex (D := fun a => max (a - x) 0) hE K
    (((convexOn_id convex_univ).sub (concaveOn_const x convex_univ)).sup (convexOn_const 0 convex_univ))
    hq hq1 hact hch

theorem containment_catastrophe (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} {holder : ι → W.Being} {ch : W.Being}
    (hU : U.Nonempty) (hact : ∀ u ∈ U, W.actor (holder u)) (hch : W.actor ch) :
    ∑ s ∈ C.states with ∀ u ∈ U, C.bad s (holder u), C.prob s ≤ pBad C ch := by
  obtain ⟨u₀, hu₀⟩ := hU
  calc _ ≤ pBad C (holder u₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.monotone_filter_right _ fun s _ hs => hs u₀ hu₀) fun s _ _ => (C.prob_pos s).le
    _ = pBad C ch := hE _ _ (hact u₀ hu₀) hch

structure ContainmentSetting (C : Contract W) (lcen lloc : C.Law) {ι : Type*} (U : Finset ι)
    (holder : ι → W.Being) (unit : W.Being → ι) (q : ι → ℝ) (ch : W.Being) (K : ℝ) (D : ℝ → ℝ)
    (w hc hl : W.Being → ℝ) : Prop where
  unit_mem : ∀ b, unit b ∈ U
  q_nonneg : ∀ u ∈ U, 0 ≤ q u
  q_sum : ∑ u ∈ U, q u = 1
  holder_actor : ∀ u ∈ U, W.actor (holder u)
  ch_actor : W.actor ch
  K_nonneg : 0 ≤ K
  D_convex : ConvexOn ℝ Set.univ D
  D_mono : MonotoneOn D (Set.Icc 0 K)
  hl_nonneg : ∀ b, 0 ≤ hl b
  hl_le : ∀ b, hl b ≤ hc b
  welfare_cen : ∀ s b, C.welfare lcen s b =
    w b - (if C.bad s ch then hc b else 0) - D (if C.bad s ch then K else 0)
  welfare_loc : ∀ s b, C.welfare lloc s b =
    w b - (if C.bad s (holder (unit b)) then hl b else 0) -
      D (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0)

variable {lcen lloc : C.Law} {ι : Type*} {U : Finset ι} {holder : ι → W.Being} {unit : W.Being → ι}
  {q : ι → ℝ} {ch : W.Being} {K : ℝ} {D : ℝ → ℝ} {w hc hl : W.Being → ℝ}

theorem ContainmentSetting.harm_mem (hS : ContainmentSetting C lcen lloc U holder unit q ch K D w hc hl)
    (s : C.State) : (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) ∈ Set.Icc 0 K := by
  constructor
  · refine Finset.sum_nonneg fun u hu => mul_nonneg (hS.q_nonneg u hu) ?_
    split_ifs
    · exact hS.K_nonneg
    · exact le_rfl
  · calc _ ≤ ∑ u ∈ U, q u * K := Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (by split_ifs <;> [exact le_rfl; exact hS.K_nonneg]) (hS.q_nonneg u hu)
      _ = K := by rw [← Finset.sum_mul, hS.q_sum, one_mul]

theorem ContainmentSetting.mean_gap (hE : C.EqualBadChance) (hS : ContainmentSetting C lcen lloc U holder unit q ch K D w hc hl)
    (b : W.Being) :
    expect C id lloc b - expect C id lcen b =
      pBad C ch * (hc b - hl b) +
        (∑ s ∈ C.states, C.prob s * D (if C.bad s ch then K else 0) -
          ∑ s ∈ C.states, C.prob s * D (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0)) := by
  rw [expect_id_sub (fun s => hS.welfare_loc s b), expect_id_sub (fun s => hS.welfare_cen s b), sum_ite_bad,
    sum_ite_bad, show pBad C (holder (unit b)) = pBad C ch from
      hE _ _ (hS.holder_actor _ (hS.unit_mem b)) hS.ch_actor]
  ring

theorem ContainmentSetting.expect_le (hE : C.EqualBadChance) (hS : ContainmentSetting C lcen lloc U holder unit q ch K D w hc hl) :
    ∀ φ, Chooser φ → ∀ b, expect C φ lcen b ≤ expect C φ lloc b := by
  intro φ hφ b
  have hD0K : D 0 ≤ D K := hS.D_mono ⟨le_rfl, hS.K_nonneg⟩ ⟨hS.K_nonneg, le_rfl⟩ hS.K_nonneg
  have hc0 : 0 ≤ hc b := (hS.hl_nonneg b).trans (hS.hl_le b)
  have hmean : expect C id lcen b ≤ expect C id lloc b := by
    have hgap := hS.mean_gap hE b
    have hconv := containment_convex (C := C) hE K hS.D_convex hS.q_nonneg hS.q_sum hS.holder_actor hS.ch_actor
    nlinarith [mul_nonneg (pBad_nonneg (C := C) ch) (sub_nonneg.2 (hS.hl_le b))]
  unfold Contract.expect
  refine two_point (fun s _ => (C.prob_pos s).le) hφ (a := w b - D 0) (c := w b - hc b - D K)
    (by linarith) (fun s _ => ?_) (fun s _ => ?_) (by simpa only [Contract.expect, id] using hmean)
  · rw [hS.welfare_cen]
    split_ifs
    · right; ring
    · left; ring
  · rw [hS.welfare_loc]
    have hm := hS.harm_mem s
    have h1 : D 0 ≤ D (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) :=
      hS.D_mono ⟨le_rfl, hS.K_nonneg⟩ hm hm.1
    have h2 : D (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) ≤ D K :=
      hS.D_mono hm ⟨hS.K_nonneg, le_rfl⟩ hm.2
    have h3 : (if C.bad s (holder (unit b)) then hl b else 0) ∈ Set.Icc 0 (hc b) := by
      split_ifs
      · exact ⟨hS.hl_nonneg b, hS.hl_le b⟩
      · exact ⟨le_rfl, hc0⟩
    constructor <;> linarith [h3.1, h3.2]

theorem ContainmentSetting.prefers (hE : C.EqualBadChance) (hS : ContainmentSetting C lcen lloc U holder unit q ch K D w hc hl) :
    C.Prefers lloc lcen :=
  prefers_of_expect (hS.expect_le hE)

theorem ContainmentSetting.superior_reach (hE : C.EqualBadChance) (hS : ContainmentSetting C lcen lloc U holder unit q ch K D w hc hl)
    {b₀ : W.Being} (hb₀ : hl b₀ < hc b₀) : C.Superior lloc lcen := by
  refine superior_of_expect (hS.expect_le hE) ⟨b₀, ?_⟩
  have hgap := hS.mean_gap hE b₀
  have hconv := containment_convex (C := C) hE K hS.D_convex hS.q_nonneg hS.q_sum hS.holder_actor hS.ch_actor
  nlinarith [mul_pos (pBad_pos (C := C) hS.ch_actor) (sub_pos.2 hb₀)]

theorem containment_convex_strict (hE : C.EqualBadChance) {ι : Type*} {U : Finset ι} {holder : ι → W.Being} {q : ι → ℝ} {ch : W.Being}
    {K : ℝ} (hK : K ≠ 0) {D : ℝ → ℝ} (hD : StrictConvexOn ℝ Set.univ D) (hq : ∀ u ∈ U, 0 < q u)
    (hq1 : ∑ u ∈ U, q u = 1) (hact : ∀ u ∈ U, W.actor (holder u)) (hch : W.actor ch)
    (hmix : ∃ s, ∃ u ∈ U, ∃ u' ∈ U, C.bad s (holder u) ∧ ¬ C.bad s (holder u')) :
    ∑ s ∈ C.states, C.prob s * D (∑ u ∈ U, q u * if C.bad s (holder u) then K else 0) <
      ∑ s ∈ C.states, C.prob s * D (if C.bad s ch then K else 0) := by
  obtain ⟨s₀, u, hu, u', hu', hb, hnb⟩ := hmix
  calc _ < ∑ s ∈ C.states, C.prob s * ∑ u ∈ U, q u * D (if C.bad s (holder u) then K else 0) := by
        refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
          ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
        · have := hD.convexOn.map_sum_le (t := U) (w := q) (p := fun u => if C.bad s (holder u) then K else 0)
            (fun u hu => (hq u hu).le) hq1 (fun _ _ => Set.mem_univ _)
          simpa only [smul_eq_mul] using this
        · have := hD.map_sum_lt (t := U) (w := q) (p := fun u => if C.bad s₀ (holder u) then K else 0)
            hq hq1 (fun _ _ => Set.mem_univ _) ⟨u, hu, u', hu', by simp [hb, hnb, hK]⟩
          simpa only [smul_eq_mul] using this
    _ = ∑ u ∈ U, q u * ∑ s ∈ C.states, C.prob s * D (if C.bad s (holder u) then K else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ u ∈ U, q u * ∑ s ∈ C.states, C.prob s * D (if C.bad s ch then K else 0) :=
        Finset.sum_congr rfl fun u hu => by simp only [apply_ite D]; rw [same_chance hE (hact u hu) hch]
    _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]

theorem ContainmentSetting.superior_tail (hE : C.EqualBadChance) (hS : ContainmentSetting C lcen lloc U holder unit q ch K D w hc hl)
    (hD : StrictConvexOn ℝ Set.univ D) (hq : ∀ u ∈ U, 0 < q u) (hK : 0 < K)
    (hmix : ∃ s, ∃ u ∈ U, ∃ u' ∈ U, C.bad s (holder u) ∧ ¬ C.bad s (holder u')) :
    C.Superior lloc lcen := by
  obtain ⟨s₀, u, hu, u', hu', hb, hnb⟩ := hmix
  refine superior_of_expect (hS.expect_le hE) ⟨holder u, ?_⟩
  have hgap := hS.mean_gap hE (holder u)
  have hconv := containment_convex_strict (C := C) hE hK.ne' hD hq hS.q_sum hS.holder_actor hS.ch_actor
    ⟨s₀, u, hu, u', hu', hb, hnb⟩
  nlinarith [mul_nonneg (pBad_nonneg (C := C) ch) (sub_nonneg.2 (hS.hl_le (holder u)))]

theorem containment_neutral (hE : C.EqualBadChance) {lcen lloc : C.Law} {holder : W.Being → W.Being} {ch : W.Being}
    {w h : W.Being → ℝ} (hact : ∀ b, W.actor (holder b)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare lloc s b = w b - if C.bad s (holder b) then h b else 0) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ lloc = C.value T φ lcen := by
  rw [value_eq, value_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ x, ∑ s ∈ C.states, C.prob s * φ (w b - if C.bad s x then h b else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s x then φ (w b - h b) else φ (w b - 0)) :=
    fun x => Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
  simp only [Contract.expect, hwc, hwl]
  rw [e, e, same_chance hE (hact b) hch]

theorem containment_neutral_silent (hE : C.EqualBadChance) {lcen lloc : C.Law} {holder : W.Being → W.Being} {ch : W.Being}
    {w h : W.Being → ℝ} (hact : ∀ b, W.actor (holder b)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare lloc s b = w b - if C.bad s (holder b) then h b else 0) :
    ¬ C.Superior lloc lcen ∧ ¬ C.Superior lcen lloc := by
  have he := containment_neutral hE hact hch hwc hwl
  constructor
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [he T φ] at hT
    exact lt_irrefl _ hT
  · rintro ⟨-, φ, -, hev⟩
    obtain ⟨T, hT⟩ := hev.exists
    rw [he T φ] at hT
    exact lt_irrefl _ hT

end Containment

def lightSpeed : ℝ := 299792458

section Delay

variable (C) (can : C.Level → C.Task → Prop)

structure Delay (seat : C.Level → Place) (site : C.Task → Place) (resp : C.Task → ℝ)
    (dist : Place → Place → ℝ) : Prop where
  in_time : ∀ j t, can j t → dist (seat j) (site t) / lightSpeed ≤ resp t

variable {C can}

theorem Delay.not_able {move : C.Law → C.Task → C.Level → C.Law} {seat : C.Level → Place}
    {site : C.Task → Place} {resp : C.Task → ℝ} {dist : Place → Place → ℝ}
    (hD : Delay C can seat site resp dist) (hA : AbleReading C move can) {j : C.Level} {t : C.Task}
    (hlate : resp t < dist (seat j) (site t) / lightSpeed) : ¬ C.able j t :=
  fun h => absurd (hD.in_time j t ((hA.able_iff j t).1 h).2.1) (not_le.2 hlate)

theorem decides_at_site {move : C.Law → C.Task → C.Level → C.Law} {seat : C.Level → Place}
    {site : C.Task → Place} {resp : C.Task → ℝ} {dist : Place → Place → ℝ}
    (hD : Delay C can seat site resp dist) (hA : AbleReading C move can) {l : C.Law} (hs : C.Subsidiary l)
    {t : C.Task} (hfar : ∀ j, seat j ≠ site t → resp t < dist (seat j) (site t) / lightSpeed) :
    seat (C.assigned l t) = site t := by
  by_contra hne
  exact hD.not_able hA (hfar _ hne) (hs t).1

theorem delay_gt_180 {d : ℝ} (h : 5.46e10 ≤ d) : 180 < d / lightSpeed := by
  unfold lightSpeed
  rw [lt_div_iff₀ (by norm_num)]
  linarith

theorem mars_delay {d : ℝ} (h1 : 5.46e10 ≤ d) (h2 : d ≤ 4.01e11) :
    180 < d / lightSpeed ∧ d / lightSpeed < 1340 := by
  refine ⟨delay_gt_180 h1, ?_⟩
  unfold lightSpeed
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem mars_decides {move : C.Law → C.Task → C.Level → C.Law} {seat : C.Level → Place}
    {site : C.Task → Place} {resp : C.Task → ℝ} {dist : Place → Place → ℝ}
    (hD : Delay C can seat site resp dist) (hA : AbleReading C move can) {l : C.Law} (hs : C.Subsidiary l)
    {t : C.Task} (hseat : ∀ j, seat j = .earth ∨ seat j = site t) (hdist : 5.46e10 ≤ dist .earth (site t))
    (hresp : resp t ≤ 180) : seat (C.assigned l t) = site t :=
  decides_at_site hD hA hs fun j hj => by
    rcases hseat j with h | h
    · rw [h]; linarith [delay_gt_180 hdist]
    · exact absurd h hj

end Delay

namespace Models

def placeOf (b : Fin 2) : Place := if b = 0 then .earth else .colony 0

abbrev world : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place := placeOf
  gen b := if b = 0 then 0 else 1
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, Set.mem_univ _⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun _ h => by cases h
  earth_now := fun b hb => by fin_cases b <;> simp_all [placeOf]
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

noncomputable abbrev mk (E : Fin 2 → Fin 2 → Place → ℝ) (hE : ∀ l s p, 0 ≤ E l s p)
    (sc : Fin 2 → Set (Fin 2)) (hsc : sc 0 ⊆ sc 1) (ab : Fin 2 → Prop) : Contract world :=
  Assemble.assemble (Fin 2) Set.univ
    { State := Fin 2, states := Finset.univ, bad := fun s b => b = s, some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨1 - s, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨1 - b, by fin_cases b <;> decide⟩⟩
      standing_split := fun L => by simp, animal_lower := fun _ _ h _ => by apply le_of_lt; cases h }
    { welfare := fun l s b => 0 + E l s (placeOf b) - 0, suffering := fun _ _ _ => 0, share := fun _ _ _ => 0
      good := fun _ x e => x + e, env := fun l s p _ => E l s p, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => by simpa using h, good_mono_env := fun _ _ _ _ h => by simpa using h
      use_nonneg := fun _ _ _ _ => zero_le_one, env_nonneg := fun l s p _ => hE l s p
      regen_mono := fun _ _ _ h => by simpa using h, budget := fun _ _ _ _ _ _ => by simp }
    (N := { Office := Fin 2, checks := fun _ o' o => o' ≠ o, Level := Fin 2, smaller := fun j k => j < k
            scope := sc, affected := fun _ => sc 0, able := fun j _ => ab j, assigned := fun l _ => l
            smaller_scope := fun j k h => by
              fin_cases j <;> fin_cases k <;> first | exact hsc | exact subset_rfl | exact absurd h (by decide)
            smaller_irrefl := fun j => lt_irrefl j
            able_scope := fun j _ _ => by fin_cases j <;> first | exact subset_rfl | exact hsc })

variable {E : Fin 2 → Fin 2 → Place → ℝ} {hE : ∀ l s p, 0 ≤ E l s p} {sc : Fin 2 → Set (Fin 2)}
  {hsc : sc 0 ⊆ sc 1} {ab : Fin 2 → Prop}

theorem mk_equalBadChance (E : Fin 2 → Fin 2 → Place → ℝ) (hE : ∀ l s p, 0 ≤ E l s p)
    (sc : Fin 2 → Set (Fin 2)) (hsc : sc 0 ⊆ sc 1) (ab : Fin 2 → Prop) : (mk E hE sc hsc ab).EqualBadChance := by
  intro b b' _ _
  rw [Finset.sum_filter, Finset.sum_filter]
  fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]

def mv : Fin 2 → Unit → Fin 2 → Fin 2 := fun _ _ j => j

theorem mk_welfare (l s b : Fin 2) : (mk E hE sc hsc ab).welfare l s b = E l s (placeOf b) := by
  show 0 + E l s (placeOf b) - 0 = _
  ring

theorem lt_two {j k : Fin 2} (h : j < k) : j = 0 ∧ k = 1 := by
  revert h; revert j k; decide

theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  revert j; decide

theorem not_one_lt (k : Fin 2) : ¬ (1 : Fin 2) < k := by
  revert k; decide

theorem reassign (can : Fin 2 → Unit → Prop) : Reassign (mk E hE sc hsc ab) mv can :=
  ⟨fun _ _ _ _ _ => Set.mem_univ _, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem justified_of_max {l : Fin 2} (h : ∀ l' s b, E l' s (placeOf b) ≤ E l s (placeOf b)) :
    (mk E hE sc hsc ab).Justified l :=
  ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => by
    rw [mk_welfare, mk_welfare]; exact h l' s b⟩

noncomputable def ideal (p : Place) : ℝ := if p = .earth then 0 else 1

noncomputable def oatesE (l _s : Fin 2) (p : Place) : ℝ := 1 - ((if l = 0 then ideal p else 1 / 2) - ideal p) ^ 2

theorem oatesE_nonneg (l s : Fin 2) (p : Place) : 0 ≤ oatesE l s p := by
  unfold oatesE ideal; split_ifs <;> norm_num

noncomputable abbrev het := mk oatesE oatesE_nonneg (fun _ => Set.univ) subset_rfl (fun _ => True)

theorem het_oates : het.ParetoBetter 0 1 :=
  oates_paretoBetter (C := het) (home := placeOf) (best := ideal)
    (u := fun _ b g => 1 - (g - ideal (placeOf b)) ^ 2) (g := 1 / 2)
    (fun s b => by rw [mk_welfare]; simp [oatesE])
    (fun s b => by rw [mk_welfare]; simp [oatesE])
    (fun s b g' hg => by
      have := sq_pos_of_ne_zero (sub_ne_zero.2 hg)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      linarith)
    (b₁ := 0) (b₂ := 1) (by simp [ideal, placeOf]) 0

theorem het_premises (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign het mv can ∧ AbleReading het mv can ∧ Devolution het mv can ∧ Unable het := by
  refine ⟨reassign can,
    ⟨fun j t => ⟨fun _ => ⟨subset_rfl, hcan j t, fun l _ k hjk _ => ?_⟩, fun _ => trivial⟩⟩,
    Devolution.of_pareto fun l _ t j k hjk _ _ => ?_, ⟨fun _ _ _ h => absurd trivial h⟩⟩
  · obtain ⟨rfl, rfl⟩ := lt_two hjk
    exact (Contract.superior_of_paretoBetter het_oates).1
  · obtain ⟨rfl, rfl⟩ := lt_two hjk
    exact het_oates

theorem het_result : het.Justified 0 ∧ het.Subsidiary 0 ∧ ¬ het.Justified 1 := by
  have h0 : het.Justified 0 := justified_of_max fun l' s b => by
    unfold oatesE; simp only [Fin.isValue, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    nlinarith [sq_nonneg ((if l' = 0 then ideal (placeOf b) else 1 / 2) - ideal (placeOf b))]
  obtain ⟨hR, hA, hH, hU⟩ := het_premises (fun _ _ => True) fun _ _ => trivial
  exact ⟨h0, Justified.subsidiary h0 hR hA hH hU,
    fun h => h.2 0 (Set.mem_univ _) (Contract.superior_of_paretoBetter het_oates)⟩

theorem het_premisesC (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign het mv can ∧ DevolutionC het mv can ∧ UnableC het mv can ∧ het.SubsidiaryCapable mv can 0 := by
  obtain ⟨hR, hA, hH, hU⟩ := het_premises can hcan
  have hH' := Devolution.toC hA hH
  have hU' := Unable.toC hA hU
  exact ⟨hR, hH', hU', Justified.subsidiaryCapable het_result.1 hR hH' hU'⟩

noncomputable abbrev tie := mk (fun _ _ _ => 1) (fun _ _ _ => zero_le_one) (fun _ => Set.univ) subset_rfl
  (fun _ => True)

theorem tie_needs_devolution (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign tie mv can ∧ AbleReading tie mv can ∧ Unable tie ∧ ¬ Devolution tie mv can ∧
      tie.Justified 1 ∧ ¬ tie.Subsidiary 1 := by
  refine ⟨reassign can, ⟨fun j t => ⟨fun _ => ⟨subset_rfl, hcan j t, fun l _ k _ _ =>
      Contract.prefers_of_le fun _ _ => le_rfl⟩, fun _ => trivial⟩⟩,
    ⟨fun _ _ _ h => absurd trivial h⟩, fun hH => ?_, justified_of_max fun _ _ _ => le_rfl,
    fun h => (h ()).2 0 (by decide) trivial⟩
  obtain ⟨φ, -, hev⟩ := hH.gain 1 (Set.mem_univ _) () 0 1 (by decide) trivial (hcan 1 ())
  obtain ⟨T, hT⟩ := hev.exists
  exact lt_irrefl _ hT

noncomputable def scaleE (l _s : Fin 2) (_p : Place) : ℝ := if l = 1 then 2 else 1

theorem scaleE_nonneg (l s : Fin 2) (p : Place) : 0 ≤ scaleE l s p := by
  unfold scaleE; split_ifs <;> norm_num

noncomputable abbrev scale := mk scaleE scaleE_nonneg (fun _ => Set.univ) subset_rfl (fun j => j = 1)

noncomputable abbrev scalePlain := mk scaleE scaleE_nonneg (fun _ => Set.univ) subset_rfl (fun _ => True)

theorem scale_pareto {ab : Fin 2 → Prop} :
    (mk scaleE scaleE_nonneg (fun _ => Set.univ) subset_rfl ab).ParetoBetter 1 0 :=
  ⟨fun s b => by rw [mk_welfare, mk_welfare]; norm_num [scaleE],
    0, 0, by rw [mk_welfare, mk_welfare]; norm_num [scaleE]⟩

theorem scale_justified {ab : Fin 2 → Prop} :
    (mk scaleE scaleE_nonneg (fun _ => Set.univ) subset_rfl ab).Justified 1 :=
  justified_of_max fun l' s b => by rcases fin2_cases l' with rfl | rfl <;> norm_num [scaleE]

theorem scale_result (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign scale mv can ∧ AbleReading scale mv can ∧ Devolution scale mv can ∧ Unable scale ∧
      scale.Justified 1 ∧ scale.Subsidiary 1 ∧ ¬ scale.Justified 0 := by
  have hsup := Contract.superior_of_paretoBetter (scale_pareto (ab := fun j => j = 1))
  have hA : AbleReading scale mv can := ⟨fun j t => by
    rcases fin2_cases j with rfl | rfl
    · refine ⟨fun h => absurd (show (0 : Fin 2) = 1 from h) (by decide), fun ⟨_, _, h⟩ => ?_⟩
      exact absurd (h 0 (Set.mem_univ _) 1 (by decide) (hcan 1 t)) (not_prefers_of_superior hsup)
    · exact ⟨fun _ => ⟨subset_rfl, hcan 1 t, fun _ _ k hk _ => absurd hk (not_one_lt k)⟩,
        fun _ => rfl⟩⟩
  have hH : Devolution scale mv can := ⟨fun _ _ _ j k hjk hj _ => by
    obtain ⟨rfl, -⟩ := lt_two hjk; exact absurd (show (0 : Fin 2) = 1 from hj) (by decide)⟩
  have hU : Unable scale := ⟨fun l _ t hl => by
    rcases fin2_cases l with rfl | rfl
    · exact ⟨1, Set.mem_univ _, hsup⟩
    · exact (hl rfl).elim⟩
  exact ⟨reassign can, hA, hH, hU, scale_justified, Justified.subsidiary scale_justified (reassign can) hA hH hU,
    fun h => h.2 1 (Set.mem_univ _) hsup⟩

theorem scalePlain_conflict (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    scalePlain.Justified 1 ∧ ¬ scalePlain.Subsidiary 1 ∧ ¬ AbleReading scalePlain mv can := by
  have hsup := Contract.superior_of_paretoBetter (scale_pareto (ab := fun _ => True))
  refine ⟨scale_justified, fun h => (h ()).2 0 (by decide) trivial, fun hA => ?_⟩
  obtain ⟨_, _, h⟩ := (hA.able_iff 0 ()).1 trivial
  exact absurd (h 0 (Set.mem_univ _) 1 (by decide) (hcan 1 ())) (not_prefers_of_superior hsup)

noncomputable abbrev noLevel := mk (fun _ _ _ => 1) (fun _ _ _ => zero_le_one) (fun _ => Set.univ) subset_rfl
  (fun _ => False)

theorem noLevel_needs_unable :
    Reassign noLevel mv (fun _ _ => False) ∧ AbleReading noLevel mv (fun _ _ => False) ∧
      Devolution noLevel mv (fun _ _ => False) ∧ ¬ Unable noLevel ∧ noLevel.Justified 1 ∧ ¬ noLevel.Subsidiary 1 := by
  have hJ : noLevel.Justified 1 := justified_of_max fun _ _ _ => le_rfl
  refine ⟨reassign _, ⟨fun _ _ => ⟨fun h => h.elim, fun h => h.2.1.elim⟩⟩,
    ⟨fun _ _ _ _ _ _ h _ => h.elim⟩,
    fun hU => ?_, hJ, fun h => (h ()).1⟩
  obtain ⟨l', hl', hs⟩ := hU.costly 1 (Set.mem_univ _) () id
  exact hJ.2 l' hl' hs

noncomputable def colonyE (l _s : Fin 2) (p : Place) : ℝ := if l = 1 ∧ p ≠ .earth then 0 else 1

theorem colonyE_nonneg (l s : Fin 2) (p : Place) : 0 ≤ colonyE l s p := by
  unfold colonyE; split_ifs <;> norm_num

noncomputable abbrev colony := mk colonyE colonyE_nonneg (fun j => if j = 0 then {1} else Set.univ)
  (by simp) (fun j => j = 0)

def colonyCan (j : Fin 2) (_t : Unit) : Prop := j = 0

def seatOf (j : Fin 2) : Place := if j = 0 then .colony 0 else .earth

noncomputable def distOf (p p' : Place) : ℝ := if p = p' then 0 else 5.46e10

theorem colony_pareto : colony.ParetoBetter 0 1 :=
  ⟨fun s b => by rw [mk_welfare, mk_welfare]; unfold colonyE; split_ifs <;> simp_all,
    0, 1, by rw [mk_welfare, mk_welfare]; norm_num [colonyE, placeOf]⟩

theorem colony_result :
    Reassign colony mv colonyCan ∧ AbleReading colony mv colonyCan ∧ Devolution colony mv colonyCan ∧
      Unable colony ∧ Delay colony colonyCan seatOf (fun _ => .colony 0) (fun _ => 60) distOf ∧
      colony.Justified 0 ∧ ∀ l, colony.Justified l → seatOf (colony.assigned l ()) = .colony 0 := by
  have hsup := Contract.superior_of_paretoBetter colony_pareto
  have hA : AbleReading colony mv colonyCan := ⟨fun j t => by
    rcases fin2_cases j with rfl | rfl
    · refine ⟨fun _ => ⟨by simp, rfl, fun _ _ k hk hck => ?_⟩, fun _ => rfl⟩
      obtain ⟨-, rfl⟩ := lt_two hk
      exact absurd (show (1 : Fin 2) = 0 from hck) (by decide)
    · exact ⟨fun h => absurd (show (1 : Fin 2) = 0 from h) (by decide),
        fun h => absurd (show (1 : Fin 2) = 0 from h.2.1) (by decide)⟩⟩
  have hH : Devolution colony mv colonyCan := ⟨fun _ _ _ j k hjk _ hk => by
    obtain ⟨-, rfl⟩ := lt_two hjk; exact absurd (show (1 : Fin 2) = 0 from hk) (by decide)⟩
  have hU : Unable colony := ⟨fun l _ t hl => by
    rcases fin2_cases l with rfl | rfl
    · exact (hl rfl).elim
    · exact ⟨0, Set.mem_univ _, hsup⟩⟩
  have hD : Delay colony colonyCan seatOf (fun _ => .colony 0) (fun _ => 60) distOf := ⟨fun j t hj => by
    rw [show j = 0 from hj]; norm_num [seatOf, distOf]⟩
  have h0 : colony.Justified 0 := justified_of_max fun l' s b => by unfold colonyE; split_ifs <;> simp_all
  refine ⟨reassign _, hA, hH, hU, hD, h0, fun l hl => ?_⟩
  exact mars_decides hD hA (Justified.subsidiary hl (reassign _) hA hH hU)
    (fun j => by fin_cases j <;> simp [seatOf]) (by norm_num [distOf]) (by norm_num)

theorem mk_bad {s b : Fin 2} : (mk E hE sc hsc ab).bad s b ↔ b = s := Iff.rfl

noncomputable def containE (l s : Fin 2) (_p : Place) : ℝ := if l = 0 then 7 / 4 else if s = 0 then 1 else 2

theorem containE_nonneg (l s : Fin 2) (p : Place) : 0 ≤ containE l s p := by
  unfold containE; split_ifs <;> norm_num

noncomputable abbrev contain := mk containE containE_nonneg (fun _ => Set.univ) subset_rfl (fun _ => True)

theorem contain_setting :
    ContainmentSetting contain 1 0 (Finset.univ : Finset (Fin 2)) id id (fun _ => 1 / 2) 0 1 (fun x => x ^ 2)
      (fun _ => 2) (fun _ => 0) (fun _ => 0) where
  unit_mem := fun _ => Finset.mem_univ _
  q_nonneg := fun _ _ => by norm_num
  q_sum := by norm_num [Fin.sum_univ_two]
  holder_actor := fun _ _ => trivial
  ch_actor := trivial
  K_nonneg := zero_le_one
  D_convex := even_two.convexOn_pow
  D_mono := fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1 hxy 2
  hl_nonneg := fun _ => le_rfl
  hl_le := fun _ => le_rfl
  welfare_cen := fun s b => by
    rw [mk_welfare]; rcases fin2_cases s with rfl | rfl <;> norm_num [containE, mk_bad]
  welfare_loc := fun s b => by
    rw [mk_welfare]; rcases fin2_cases s with rfl | rfl <;> norm_num [containE, mk_bad, Fin.sum_univ_two]

theorem contain_result : contain.Superior 0 1 ∧ contain.Justified 0 ∧ ¬ contain.Justified 1 := by
  have hsup : contain.Superior 0 1 := contain_setting.superior_tail (mk_equalBadChance _ _ _ _ _) (Even.strictConvexOn_pow even_two two_ne_zero)
    (fun _ _ => by norm_num) zero_lt_one
    ⟨0, 0, Finset.mem_univ _, 1, Finset.mem_univ _, (rfl : (0 : Fin 2) = 0), (by decide : ¬ (1 : Fin 2) = 0)⟩
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, fun h => h.2 0 (Set.mem_univ _) hsup⟩
  rcases fin2_cases l' with rfl | rfl
  · exact superior_irrefl _ hs
  · exact not_prefers_of_superior hsup hs.1

theorem contain_premises (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign contain mv can ∧ AbleReading contain mv can ∧ Devolution contain mv can ∧ Unable contain ∧
      contain.Subsidiary 0 := by
  obtain ⟨hsup, h0, -⟩ := contain_result
  have hA : AbleReading contain mv can := ⟨fun j t => ⟨fun _ => ⟨subset_rfl, hcan j t, fun l _ k hjk _ => by
    obtain ⟨rfl, rfl⟩ := lt_two hjk; exact hsup.1⟩, fun _ => trivial⟩⟩
  have hH : Devolution contain mv can := Devolution.of_superior fun l _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := lt_two hjk; exact hsup
  have hU : Unable contain := ⟨fun _ _ _ h => absurd trivial h⟩
  exact ⟨reassign can, hA, hH, hU, Justified.subsidiary h0 (reassign can) hA hH hU⟩

noncomputable def neutralE (l s : Fin 2) (p : Place) : ℝ :=
  if l = 0 then (if (p = .earth ∧ s = 0) ∨ (p ≠ .earth ∧ s = 1) then 1 else 2) else (if s = 0 then 1 else 2)

theorem neutralE_nonneg (l s : Fin 2) (p : Place) : 0 ≤ neutralE l s p := by
  unfold neutralE; split_ifs <;> norm_num

noncomputable abbrev neutral := mk neutralE neutralE_nonneg (fun _ => Set.univ) subset_rfl (fun _ => True)

theorem neutral_value (T : ℕ) (φ : ℝ → ℝ) : neutral.value T φ 0 = neutral.value T φ 1 :=
  containment_neutral (C := neutral) (holder := id) (ch := 0) (w := fun _ => 2) (h := fun _ => 1)
    (mk_equalBadChance _ _ _ _ _) (fun _ => trivial) trivial
    (fun s b => by rw [mk_welfare]; rcases fin2_cases s with rfl | rfl <;> norm_num [neutralE, mk_bad])
    (fun s b => by
      rw [mk_welfare]
      rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
        norm_num [neutralE, mk_bad, placeOf])
    T φ

theorem neutral_needs_strong_containment (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign neutral mv can ∧ AbleReading neutral mv can ∧ Unable neutral ∧ ¬ Devolution neutral mv can ∧
      neutral.Justified 1 ∧ ¬ neutral.Subsidiary 1 := by
  have hpre : ∀ l l' : Fin 2, neutral.Prefers l l' := fun l l' => Eventually.of_forall fun T φ _ => by
    rcases fin2_cases l with rfl | rfl <;> rcases fin2_cases l' with rfl | rfl <;>
      simp only [neutral_value, le_refl]
  refine ⟨reassign can,
    ⟨fun j t => ⟨fun _ => ⟨subset_rfl, hcan j t, fun l _ k _ _ => hpre _ _⟩, fun _ => trivial⟩⟩,
    ⟨fun _ _ _ h => absurd trivial h⟩, fun hH => ?_, ⟨Set.mem_univ _, fun l' _ hs => ?_⟩,
    fun h => (h ()).2 0 (by decide) trivial⟩
  · obtain ⟨φ, -, hev⟩ := hH.gain 1 (Set.mem_univ _) () 0 1 (by decide) trivial (hcan 1 ())
    obtain ⟨T, hT⟩ := hev.exists
    exact absurd (neutral_value T φ) (ne_of_gt hT)
  · rcases fin2_cases l' with rfl | rfl
    · exact not_prefers_of_superior hs (hpre 1 0)
    · exact superior_irrefl _ hs

theorem upto_eq {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  ext b
  simp only [world.mem_upto, Finset.mem_univ, iff_true]
  rcases fin2_cases b with rfl | rfl <;> simp [hT]

theorem mk_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : Fin 2) :
    (mk E hE sc hsc ab).value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (E l s (placeOf b)) := by
  unfold Contract.value
  rw [upto_eq hT]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mk_welfare]
  show (1 : ℝ) * 1 * _ = _
  ring

noncomputable def mixedE (l _s : Fin 2) (p : Place) : ℝ := if l = 0 then (if p = .earth then 3 else 1 / 2) else 1

theorem mixedE_nonneg (l s : Fin 2) (p : Place) : 0 ≤ mixedE l s p := by
  unfold mixedE; split_ifs <;> norm_num

noncomputable abbrev mixed := mk mixedE mixedE_nonneg (fun _ => Set.univ) subset_rfl (fun _ => True)

theorem mixed_value {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) :
    mixed.value T φ 0 = 2 * (φ 3 + φ (1 / 2)) ∧ mixed.value T φ 1 = 4 * φ 1 := by
  rw [mk_value hT, mk_value hT]
  simp only [Fin.sum_univ_two, mixedE, placeOf]
  norm_num
  constructor <;> ring

theorem mixed_not_prefers : ¬ mixed.Prefers 0 1 := by
  intro h
  obtain ⟨T, hT, h1⟩ := ((eventually_ge_atTop 1).and (h.apply _ (chooser_min 1))).exists
  rw [(mixed_value hT _).1, (mixed_value hT _).2] at h1
  norm_num at h1

theorem mixed_needs_reading (can : Fin 2 → Unit → Prop) (hcan : ∀ j t, can j t) :
    Reassign mixed mv can ∧ Devolution mixed mv can ∧ Unable mixed ∧ ¬ AbleReading mixed mv can ∧
      mixed.Justified 1 ∧ ¬ mixed.Subsidiary 1 := by
  refine ⟨reassign can, ⟨fun l _ t j k hjk _ _ => ?_⟩, ⟨fun _ _ _ h => absurd trivial h⟩, fun hA => ?_,
    ⟨Set.mem_univ _, fun l' _ hs => ?_⟩, fun h => (h ()).2 0 (by decide) trivial⟩
  · obtain ⟨rfl, rfl⟩ := lt_two hjk
    refine ⟨id, chooser_id, (eventually_ge_atTop 1).mono fun T hT => ?_⟩
    show mixed.value T id 1 < mixed.value T id 0
    rw [(mixed_value hT _).1, (mixed_value hT _).2]
    norm_num
  · obtain ⟨-, -, h⟩ := (hA.able_iff 0 ()).1 trivial
    exact mixed_not_prefers (h 0 (Set.mem_univ _) 1 (by decide) (hcan 1 ()))
  · rcases fin2_cases l' with rfl | rfl
    · exact mixed_not_prefers hs.1
    · exact superior_irrefl _ hs

end Models

theorem localEquilibrium_one {J : Type*} [Fintype J] [DecidableEq J] (σ : ℝ) :
    LocalEquilibrium σ (fun _ : J => (1 : ℝ)) := fun i x => by
  have hs : ∑ k ∈ Finset.univ.erase i, Function.update (fun _ : J => (1 : ℝ)) i x k =
      ∑ k ∈ Finset.univ.erase i, (fun _ : J => (1 : ℝ)) k :=
    Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  simp only [spill, Function.update_self, hs]
  nlinarith [sq_nonneg (x - 1)]

end Lex.Subsidiarity
