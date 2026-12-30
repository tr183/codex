import Lex.CoreAPG
import Lex.BareAnyTwo
import Lex.Checks
import Lex.SmallTable

namespace Lex.BareAtLeast

open Contract Finset Filter

variable {W : World} {C : Contract W}

theorem prefersP_mono {u v u' v' : C.State → W.Being → ℝ} (h : PrefersP C u v) (hu : ∀ s b, u s b ≤ u' s b)
    (hv : ∀ s b, v' s b ≤ v s b) : PrefersP C u' v' :=
  h.mono fun T hT φ hφ => ((valueP_le hv hφ T).trans (hT φ hφ)).trans (valueP_le hu hφ T)
where
  valueP_le {w w' : C.State → W.Being → ℝ} (h : ∀ s b, w s b ≤ w' s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) :
      valueP C T φ w ≤ valueP C T φ w' :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (Contract.weight_pos s b).le

theorem superiorP_mono {u v u' v' : C.State → W.Being → ℝ} (h : SuperiorP C u v) (hu : ∀ s b, u s b ≤ u' s b)
    (hv : ∀ s b, v' s b ≤ v s b) : SuperiorP C u' v' := by
  obtain ⟨h1, φ, hφ, h2⟩ := h
  refine ⟨prefersP_mono h1 hu hv, φ, hφ, h2.mono fun T hT => ?_⟩
  exact ((prefersP_mono.valueP_le hv hφ T).trans_lt hT).trans_le (prefersP_mono.valueP_le hu hφ T)

theorem apgProfile_mono (cap : W.Being → Prop) {u u' : C.State → W.Being → ℝ} (h : ∀ s b, u s b ≤ u' s b) (s : C.State)
    (b : W.Being) : C.apgProfile cap u s b ≤ C.apgProfile cap u' s b := by
  unfold Contract.apgProfile
  split_ifs
  · exact conductPart_le fun x _ => h x b
  · exact h s b

section Drawn

variable (C) {ι : Type} [Fintype ι] (f : ι → C.Law) (w : ι → C.State → W.Being → ℝ)

noncomputable def depth (b : W.Being) : ℝ := ∑ i, ∑ s ∈ C.states, |w i s b + C.suffering (f i) s b|

theorem depth_le (i : ι) (s : C.State) (b : W.Being) : |w i s b + C.suffering (f i) s b| ≤ depth C f w b := by
  unfold depth
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ s ∈ C.states, |w i s b + C.suffering (f i) s b|)
    (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun s => |w i s b + C.suffering (f i) s b|) (fun _ _ => abs_nonneg _) (C.mem_states s)

noncomputable def part (i : ι) (s : C.State) (b : W.Being) : ℝ := w i s b + C.suffering (f i) s b + depth C f w b

theorem part_nonneg (i : ι) (s : C.State) (b : W.Being) : 0 ≤ part C f w i s b := by
  unfold part; linarith [neg_abs_le (w i s b + C.suffering (f i) s b), depth_le C f w i s b]

noncomputable def stock (n : ℕ) : ℝ := ∑ b ∈ W.upto n, ∑ i, ∑ s ∈ C.states, part C f w i s b

theorem inner_nonneg (b : W.Being) : 0 ≤ ∑ i, ∑ s ∈ C.states, part C f w i s b :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => part_nonneg C f w i s b

theorem stock_mono : Monotone (stock C f w) := fun _ _ hmn =>
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hmn))
    fun b _ _ => inner_nonneg C f w b

theorem stock_nonneg (n : ℕ) : 0 ≤ stock C f w n := Finset.sum_nonneg fun b _ => inner_nonneg C f w b

theorem part_le (i : ι) (s : C.State) (b : W.Being) : part C f w i s b ≤ ∑ i, ∑ s ∈ C.states, part C f w i s b := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ s ∈ C.states, part C f w i s b)
    (fun i _ => Finset.sum_nonneg fun s _ => part_nonneg C f w i s b) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun s => part C f w i s b) (fun s _ => part_nonneg C f w i s b) (C.mem_states s)

noncomputable def drawn : Contract W where
  Law := ι
  feasible := {i | f i ∈ C.feasible}
  State := C.State
  states := C.states
  mem_states := C.mem_states
  prob := C.prob
  prob_pos := C.prob_pos
  bad := C.bad
  bad_actor := C.bad_actor
  some_bad := C.some_bad
  some_good := C.some_good
  bad_possible := C.bad_possible
  chance := C.chance
  chance_pos := C.chance_pos
  standing := C.standing
  standing_split := C.standing_split
  copies_equal := C.copies_equal
  persons_equal := C.persons_equal
  animal_lower := C.animal_lower
  welfare := w
  suffering i := C.suffering (f i)
  share := part C f w
  good b x _ := x - depth C f w b
  env _ _ _ n := n
  use _ _ _ n := stock C f w n
  regen _ x := (⌊x⌋₊ : ℝ) + 1 + stock C f w ⌊x⌋₊
  suffering_nonneg i := C.suffering_nonneg (f i)
  suffering_sentient i := C.suffering_sentient (f i)
  consents i := C.consents (f i)
  consents_party i := C.consents_party (f i)
  welfare_eq i s b := by unfold part; ring
  good_mono_share _ _ _ _ h := sub_le_sub_right h _
  good_mono_env _ _ := monotone_const
  use_nonneg _ _ _ n := stock_nonneg C f w n
  env_nonneg _ _ _ n := Nat.cast_nonneg n
  env_step _ _ _ n := by rw [Nat.floor_natCast]; push_cast; ring
  regen_mono _ x y h := by
    have h1 : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono h
    have h2 : (⌊x⌋₊ : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h1
    show (⌊x⌋₊ : ℝ) + 1 + stock C f w ⌊x⌋₊ ≤ (⌊y⌋₊ : ℝ) + 1 + stock C f w ⌊y⌋₊
    linarith [stock_mono C f w h1]
  share_nonneg := part_nonneg C f w
  budget i s p n g hg := by
    refine (Finset.sum_le_sum fun b _ => part_le C f w i s b).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => W.mem_upto.2 (hg b hb).2.le) fun b _ _ => inner_nonneg C f w b
  Action := C.Action
  act i := C.act (f i)
  payoffIf i s b a := C.payoffIf (f i) s b a + (w i s b - C.welfare (f i) s b)
  malice i := C.malice (f i)
  malice_nonneg i := C.malice_nonneg (f i)
  malice_good i := C.malice_good (f i)
  payoff_act i s b := by rw [C.payoff_act]; ring
  selfish := C.selfish
  self_interest i s b hb hs a := by linarith [C.self_interest (f i) s b hb hs a]
  mostly_selfish := C.mostly_selfish
  holds i := C.holds (f i)
  free i := C.free (f i)
  Measure := C.Measure
  inForce _ _ := False
  without i _ := i
  without_feasible _ _ _ h := h.elim
  Office := C.Office
  Act := C.Act
  coercive := C.coercive
  checks i := C.checks (f i)
  needs i := C.needs (f i)
  power i := C.power (f i)
  power_nonneg i := C.power_nonneg (f i)
  power_total i := C.power_total (f i)
  Level := C.Level
  Task := C.Task
  smaller := C.smaller
  scope := C.scope
  affected := C.affected
  able := C.able
  assigned i := C.assigned (f i)
  smaller_scope := C.smaller_scope
  smaller_irrefl := C.smaller_irrefl
  able_scope := C.able_scope

theorem drawn_welfare (i : ι) (s : C.State) (b : W.Being) : (drawn C f w).welfare i s b = w i s b := rfl

noncomputable def pair (l' l : C.Law) (u v : C.State → W.Being → ℝ) : Contract W :=
  drawn C (fun i : Bool => cond i l' l) (fun i => cond i u v)

variable {C}

theorem pair_superior {l' l : C.Law} {u v : C.State → W.Being → ℝ} :
    (pair C l' l u v).Superior (true : Bool) (false : Bool) ↔ SuperiorP C u v := Iff.rfl

theorem pair_prefers {l' l : C.Law} {u v : C.State → W.Being → ℝ} :
    (pair C l' l u v).Prefers (true : Bool) (false : Bool) ↔ PrefersP C u v := Iff.rfl

theorem pair_superiorAPG {cap : W.Being → Prop} {l' l : C.Law} {u v : C.State → W.Being → ℝ} :
    (pair C l' l u v).SuperiorAPG cap (true : Bool) (false : Bool) ↔
      SuperiorP C (C.apgProfile cap u) (C.apgProfile cap v) := Iff.rfl

end Drawn

variable {l l' : C.Law} {u v : C.State → W.Being → ℝ}

theorem superior_of_case {K : (D : Contract W) → D.Law → D.Law → Prop} (hK : ∀ D a b, K D a b → D.Superior a b)
    (hc : K (pair C l' l u v) (true : Bool) (false : Bool)) (hu : ∀ s b, u s b ≤ C.welfare l' s b)
    (hv : ∀ s b, C.welfare l s b ≤ v s b) : C.Superior l' l :=
  superiorP_mono (pair_superior.1 (hK (pair C l' l u v) (true : Bool) (false : Bool) hc)) hu hv

theorem not_justified_of_case {K : (D : Contract W) → D.Law → D.Law → Prop} (hK : ∀ D a b, K D a b → D.Superior a b)
    (hc : K (pair C l' l u v) (true : Bool) (false : Bool)) (hf : l' ∈ C.feasible) (hu : ∀ s b, u s b ≤ C.welfare l' s b)
    (hv : ∀ s b, C.welfare l s b ≤ v s b) : ¬ C.Justified l :=
  not_justified_of_superior hf (superior_of_case hK hc hu hv)

theorem avg_of_case {cap : W.Being → Prop} {K : (D : Contract W) → D.Law → D.Law → Prop}
    (hK : ∀ D a b, K D a b → D.SuperiorAPG cap a b) (hc : K (pair C l' l u v) (true : Bool) (false : Bool))
    (hu : ∀ s b, u s b ≤ C.welfare l' s b) (hv : ∀ s b, C.welfare l s b ≤ v s b) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  have h : C.SuperiorAPG cap l' l := superiorAPG_iff.2 (superiorP_mono
    (pair_superiorAPG.1 (hK (pair C l' l u v) (true : Bool) (false : Bool) hc)) (apgProfile_mono cap hu)
    (apgProfile_mono cap hv))
  exact ⟨h, fun hf hj => hj.2 l' hf h⟩

theorem prefers_of_case {K : (D : Contract W) → D.Law → D.Law → Prop} (hK : ∀ D a b, K D a b → D.Prefers a b)
    (hc : K (pair C l' l u v) (true : Bool) (false : Bool)) (hu : ∀ s b, u s b ≤ C.welfare l' s b) (hv : ∀ s b, C.welfare l s b ≤ v s b) :
    C.Prefers l' l :=
  prefersP_mono (pair_prefers.1 (hK (pair C l' l u v) (true : Bool) (false : Bool) hc)) hu hv

theorem not_superior_of_case {K : (D : Contract W) → D.Law → D.Law → Prop} (hK : ∀ D a b, K D a b → ¬ D.Superior a b)
    (hc : K (pair C l' l u v) (true : Bool) (false : Bool)) (hu : ∀ s b, C.welfare l' s b ≤ u s b) (hv : ∀ s b, v s b ≤ C.welfare l s b) :
    ¬ C.Superior l' l :=
  fun h => hK (pair C l' l u v) (true : Bool) (false : Bool) hc
    (pair_superior.2 (superiorP_mono (C := C) (u := C.welfare l') (v := C.welfare l) h hu hv))

theorem justified_of_case {ι : Type} [Fintype ι] {f : ι → C.Law} {w : ι → C.State → W.Being → ℝ} {i₀ : ι}
    (hj : (drawn C f w).Justified i₀) (hl : l ∈ C.feasible) (h0 : ∀ s b, w i₀ s b ≤ C.welfare l s b)
    (hr : ∀ k ∈ C.feasible, ∃ i, f i ∈ C.feasible ∧ ∀ s b, C.welfare k s b ≤ w i s b) : C.Justified l := by
  refine ⟨hl, fun k hk h => ?_⟩
  obtain ⟨i, hi, hki⟩ := hr k hk
  exact hj.2 i hi (superiorP_mono (C := C) (u := C.welfare k) (v := C.welfare l) h hki h0)

theorem superiorP_of_bounds (P : Finset W.Being) {p q z a : C.State → W.Being → ℝ} (hz : ∀ b ∈ P, ∀ s, z s b ≤ p s b)
    (ha : ∀ b ∈ P, ∀ s, q s b ≤ a s b) (hout : ∀ b, b ∉ P → ∀ s, q s b ≤ p s b)
    (hb : ∀ b ∈ P, ∀ b' ∈ P, ∀ s s', a s b < z s b → z s' b' < a s' b' → a s b ≤ z s' b' ∧ z s b ≤ a s' b')
    (hw : 0 < ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (z s b - a s b)) : SuperiorP C p q := by
  classical
  let u : C.State → W.Being → ℝ := fun s b => if b ∈ P then z s b else q s b
  let v : C.State → W.Being → ℝ := fun s b => if b ∈ P then a s b else q s b
  have hs : SuperiorP C u v := by
    refine BareAnyTwo.superiorP_of_net (S := P) (fun s b hbP => by simp [u, v, hbP]) (fun s b s' b' h1 h2 => ?_) (Or.inl ?_)
    · have e : b ∈ P := by by_contra h; simp [u, v, h] at h1
      have e' : b' ∈ P := by by_contra h; simp [u, v, h] at h2
      simp only [u, v, e, e', ite_true] at h1 h2 ⊢
      exact hb b e b' e' s s' h1 h2
    · unfold BareAnyTwo.net
      rw [Finset.sum_product]
      refine lt_of_lt_of_eq hw (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hbP => ?_)
      simp [u, v, hbP]
  refine superiorP_mono (C := C) hs (fun s b => ?_) fun s b => ?_
  · by_cases h : b ∈ P
    · simpa [u, h] using hz b h s
    · simpa [u, h] using hout b h s
  · by_cases h : b ∈ P
    · simpa [v, h] using ha b h s
    · simp [v, h]

theorem superior_of_bounds (P : Finset W.Being) {z a : C.State → W.Being → ℝ} (hz : ∀ b ∈ P, ∀ s, z s b ≤ C.welfare l' s b)
    (ha : ∀ b ∈ P, ∀ s, C.welfare l s b ≤ a s b) (hout : ∀ b, b ∉ P → ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    (hb : ∀ b ∈ P, ∀ b' ∈ P, ∀ s s', a s b < z s b → z s' b' < a s' b' → a s b ≤ z s' b' ∧ z s b ≤ a s' b')
    (hw : 0 < ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (z s b - a s b)) : C.Superior l' l :=
  superiorP_of_bounds (C := C) P hz ha hout hb hw

open Classical in

theorem check_enough (P : Finset W.Being) (stops : C.State → Prop) (harm : W.Being → ℝ)
    (cost : C.State → W.Being → ℝ) (hh : ∀ b ∈ P, 0 ≤ harm b) (hc0 : ∀ b ∈ P, ∀ s, 0 ≤ cost s b)
    (hin : ∀ b ∈ P, ∀ s, C.welfare l s b + (if stops s then harm b else 0) - cost s b ≤ C.welfare l' s b)
    (hout : ∀ b, b ∉ P → ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    (hprog : ∀ b ∈ P, ∀ b' ∈ P, ∀ s s', stops s → 0 < harm b → 0 < cost s' b' →
      C.welfare l s b ≤ C.welfare l s' b' + (if stops s' then harm b' else 0) - cost s' b' ∧
        C.welfare l s b + harm b ≤ C.welfare l s' b' + (if stops s' then harm b' else 0))
    (hworth : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * cost s b <
      ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (if stops s then harm b else 0)) : C.Superior l' l := by
  let H : W.Being → ℝ := fun b => if b ∈ P then harm b else 0
  let K : C.State → W.Being → ℝ := fun s b => if b ∈ P then cost s b else 0
  let u : C.State → W.Being → ℝ := fun s b => C.welfare l s b + (if stops s then H b else 0) - K s b
  have HP : ∀ b ∈ P, H b = harm b := fun b hb => ite_eq_left hb
  have KP : ∀ b ∈ P, ∀ s, K s b = cost s b := fun b hb s => ite_eq_left hb
  have HO : ∀ b, b ∉ P → H b = 0 := fun b hb => ite_eq_right hb
  have KO : ∀ b, b ∉ P → ∀ s, K s b = 0 := fun b hb s => ite_eq_right hb
  let R : ChecksOrder.EventRemedy (pair C l' l u (C.welfare l)) (false : Bool) (true : Bool) :=
    { stops := stops, affected := P, harm := H, cost := K
      harm_nonneg := fun b => by
        by_cases hb : b ∈ P
        · rw [HP b hb]; exact hh b hb
        · rw [HO b hb]
      cost_nonneg := fun s b => by
        by_cases hb : b ∈ P
        · exact (KP b hb s).symm ▸ hc0 b hb s
        · exact (KO b hb s).symm ▸ le_rfl
      harm_out := HO
      cost_out := fun s b hb => KO b hb s
      welfare_eq := fun s b => rfl }
  have hprev : ∀ (s : C.State) (b : W.Being), R.prevented s b = if stops s then H b else 0 := fun _ _ => rfl
  have hp : R.Progressive := by
    intro (s : C.State) b (s' : C.State) b' h1 h2
    have h1' : 0 < (if stops s then H b else 0) := h1
    have h2' : 0 < K s' b' := h2
    have hs : stops s := by by_contra h; rw [ite_eq_right h] at h1'; exact lt_irrefl _ h1'
    rw [ite_eq_left hs] at h1'
    have hb : b ∈ P := by by_contra h; rw [HO b h] at h1'; exact lt_irrefl _ h1'
    have hb' : b' ∈ P := by by_contra h; rw [KO b' h] at h2'; exact lt_irrefl _ h2'
    rw [HP b hb] at h1'
    rw [KP b' hb'] at h2'
    have e := hprog b hb b' hb' s s' hs h1' h2'
    have g : C.welfare l s b ≤ C.welfare l s' b' + (if stops s' then H b' else 0) - K s' b' ∧
        C.welfare l s b + (if stops s then H b else 0) ≤ C.welfare l s' b' + (if stops s' then H b' else 0) := by
      rw [ite_eq_left hs, HP b hb, HP b' hb', KP b' hb']; exact e
    exact g
  have hw : R.Worth := by
    have g : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * K s b <
        ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (if stops s then H b else 0) := by
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_lt_of_eq hworth ?_)
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by rw [KP b hb]
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by rw [HP b hb]
    exact g
  refine superior_of_case (K := fun E a b => ∃ R : ChecksOrder.EventRemedy E b a, R.Progressive ∧ R.Worth)
    (fun _ _ _ ⟨R, hp, hw⟩ => R.superior hp hw) ⟨R, hp, hw⟩ (fun s b => ?_) fun _ _ => le_rfl
  show C.welfare l s b + (if stops s then H b else 0) - K s b ≤ C.welfare l' s b
  by_cases hb : b ∈ P
  · rw [HP b hb, KP b hb]; exact hin b hb s
  · rw [HO b hb, KO b hb, ite_self]; linarith [hout b hb s]

open Classical in

theorem check_rejects (hf : l' ∈ C.feasible) (P : Finset W.Being) (stops : C.State → Prop)
    (harm : W.Being → ℝ) (cost : C.State → W.Being → ℝ) (hh : ∀ b ∈ P, 0 ≤ harm b) (hc0 : ∀ b ∈ P, ∀ s, 0 ≤ cost s b)
    (hin : ∀ b ∈ P, ∀ s, C.welfare l s b + (if stops s then harm b else 0) - cost s b ≤ C.welfare l' s b)
    (hout : ∀ b, b ∉ P → ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    (hprog : ∀ b ∈ P, ∀ b' ∈ P, ∀ s s', stops s → 0 < harm b → 0 < cost s' b' →
      C.welfare l s b ≤ C.welfare l s' b' + (if stops s' then harm b' else 0) - cost s' b' ∧
        C.welfare l s b + harm b ≤ C.welfare l s' b' + (if stops s' then harm b' else 0))
    (hworth : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * cost s b <
      ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (if stops s then harm b else 0)) : ¬ C.Justified l :=
  not_justified_of_superior hf (check_enough P stops harm cost hh hc0 hin hout hprog hworth)

section Examples

open SmallTable

def w (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if s = 0 then (if l then 9 else 2) else 8)
  else if b = 1 then (if l then 9 else 10) else (if l then 10 + b.val else 10)

example : (mk w).Superior true false ∧ ¬ (mk w).Justified false := by
  have key : (mk w).Superior true false := by
    refine check_enough (C := mk w) (l := false) (l' := true) ({0, 1} : Finset (Fin 5)) (fun s : Fin 3 => s = 0)
      (fun b : Fin 5 => if b = 0 then 6 else 0) (fun _ b => if b = 1 then 3 / 2 else 0) ?_ ?_ ?_ ?_ ?_ ?_
    · intro b _; show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> norm_num
    · intro b _ s; show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> norm_num
    · intro b hb s
      show w false s b + _ - _ ≤ w true s b
      fin_cases b <;> fin_cases s <;> simp [w] at hb ⊢ <;> norm_num
    · intro b hb s
      show w false s b ≤ w true s b
      fin_cases b <;> fin_cases s <;> simp [w] at hb ⊢
    · intro b hb b' hb' s s' hs h1 h2
      have e : b = 0 := by by_contra h; simp [h] at h1
      have e' : b' = 1 := by by_contra h; simp [h] at h2
      subst e e'
      have hs' : s = 0 := hs
      subst hs'
      show w false 0 0 ≤ w false s' 1 + _ - _ ∧ w false 0 0 + _ ≤ w false s' 1 + _
      fin_cases s' <;> simp [w] <;> norm_num
    · show ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * 1 * _ <
        ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * 1 * _
      simp; norm_num
  exact ⟨key, not_justified_of_superior trivial key⟩

example : (mk w).Superior true false := by
  refine superior_of_bounds (C := mk w) (l := false) (l' := true) ({0, 1} : Finset (Fin 5))
    (z := fun s b => if b = 0 then (if s = 0 then 8 else 8) else 9)
    (a := fun s b => if b = 0 then (if s = 0 then 3 else 8) else 10) ?_ ?_ ?_ ?_ ?_
  · intro b hb s
    show _ ≤ w true s b
    fin_cases b <;> fin_cases s <;> simp [w] at hb ⊢ <;> norm_num
  · intro b hb s
    show w false s b ≤ _
    fin_cases b <;> fin_cases s <;> simp [w] at hb ⊢ <;> norm_num
  · intro b hb s
    show w false s b ≤ w true s b
    fin_cases b <;> fin_cases s <;> simp [w] at hb ⊢
  · intro b _ b' _ s s' h1 h2
    dsimp only at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> first | (norm_num; done) | (norm_num at h1; done) | (norm_num at h2; done)
  · show 0 < ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), (1 : ℝ) * 1 * _
    simp [Fin.sum_univ_three]; norm_num

end Examples

end Lex.BareAtLeast

#print axioms Lex.BareAtLeast.prefersP_mono
#print axioms Lex.BareAtLeast.superiorP_mono
#print axioms Lex.BareAtLeast.apgProfile_mono
#print axioms Lex.BareAtLeast.drawn_welfare
#print axioms Lex.BareAtLeast.superior_of_case
#print axioms Lex.BareAtLeast.not_justified_of_case
#print axioms Lex.BareAtLeast.avg_of_case
#print axioms Lex.BareAtLeast.prefers_of_case
#print axioms Lex.BareAtLeast.not_superior_of_case
#print axioms Lex.BareAtLeast.justified_of_case
#print axioms Lex.BareAtLeast.superiorP_of_bounds
#print axioms Lex.BareAtLeast.superior_of_bounds
#print axioms Lex.BareAtLeast.check_enough
#print axioms Lex.BareAtLeast.check_rejects
