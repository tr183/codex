import Lex.AlikeNature
import Lex.EqualRights

open Finset

namespace Lex

namespace AlikeAtLaw

open Contract AlikeEligible AlikeReading

variable {W : World} {C : Contract W} {X Y : Type*}

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l l' : C.Law} {b b' : W.Being}

open Classical in
theorem alikeAtO_refl (O : C.Law → C.State → W.Being → X) (hl : l ∈ C.feasible) (b : W.Being) : AlikeAtO O l b b := by
  refine ⟨rfl, fun _ => Iff.rfl, l, hl, ⟨fun s s' => if s' = s then C.prob s else 0, fun s s' => ?_, fun s => ?_,
    fun s' => ?_⟩, fun c r => by rw [Equiv.swap_self]; rfl, fun s s' h c => ?_⟩
  · split_ifs
    · exact (C.prob_pos s).le
    · exact le_rfl
  · simp [C.mem_states]
  · simp [C.mem_states]
  · have : s' = s := by by_contra hn; simp [hn] at h
    rw [this, Equiv.swap_self]; rfl

theorem not_rightsTestR (h : ¬ RightsTestAll C A l) (hl : l ∈ C.feasible) : ¬ RightsTestR C A l :=
  fun k => h (rightsTestAll_of_R k hl)

def withFeasible (C : Contract W) (F : Set C.Law) (hF : ∀ l m, l ∈ F → C.inForce l m → C.without l m ∈ F) : Contract W :=
  { C with feasible := F, without_feasible := hF }

variable {F : Set C.Law} {hF : ∀ l m, l ∈ F → C.inForce l m → C.without l m ∈ F}

theorem alikeAt_mono (h : C.feasible ⊆ F) (hal : AlikeAt C A l b b') : AlikeAt (withFeasible C F hF) A l b b' := by
  obtain ⟨h1, h2, k, hk, m, hm⟩ := hal
  exact ⟨h1, h2, k, h hk, ⟨m.γ, m.nonneg, m.left, m.right⟩, hm.holds, hm.obs⟩

theorem rightsTestR_anti (h : C.feasible ⊆ F) (hl : RightsTestR (withFeasible C F hF) A l) : RightsTestR C A l :=
  fun r b b' hb hb' hal => hl r b b' hb hb' (alikeAt_mono h hal)

theorem not_alikeAt_of_chance (h : C.chance b ≠ C.chance b') : ¬ AlikeAt C A l b b' := fun k => h k.1

theorem not_alikeAt_of_capable {r : W.Right} (h : W.capable b r) (h' : ¬ W.capable b' r) : ¬ AlikeAt C A l b b' :=
  fun k => h' ((k.2.1 r).1 h)

open Classical in

theorem not_alikeAt_of_fixed_power (pw : Domain → W.Being → ℝ)
    (hpw : ∀ k ∈ C.feasible, ∀ s d c, C.power k s d (.inl c) = pw d c) (hl : l ∈ C.feasible) [Nonempty C.State]
    (hdiff : ∃ d, pw d b ≠ pw d b') : ¬ AlikeAt C A l b b' := by
  rintro ⟨-, -, k, hk, m, hm⟩
  obtain ⟨d, hd⟩ := hdiff
  obtain ⟨s'⟩ := ‹Nonempty C.State›
  obtain ⟨s, hs⟩ := m.exists_left s'
  have := congrFun (congrArg (·.1.2) (hm.obs s s' hs b)) d
  simp only [obsE] at this
  rw [hpw k hk, hpw l hl, Equiv.swap_apply_left] at this
  exact hd this

def Averages (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : Prop :=
  ∀ u v w : C.State → W.Being → ℝ, (∀ s c, w s c = (u s c + v s c) / 2) → ∀ s c, A w s c = (A u s c + A v s c) / 2

theorem averages_id : Averages C id := fun _ _ _ h => h

open Classical in

theorem averages_apg (cap : W.Being → Prop) : Averages C (C.apgProfile cap) := fun u v w h s c => by
  unfold Contract.apgProfile
  split_ifs
  · unfold Contract.conductPart
    rw [← add_div, ← Finset.sum_add_distrib, div_right_comm]
    refine congrArg (fun x : ℝ => x / (∑ t ∈ C.states.filter (fun t => C.conduct t = C.conduct s), C.prob t)) ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h]; ring
  · exact h s c

theorem superiorP_mean {u v w : C.State → W.Being → ℝ} {N : ℕ}
    (hv : ∀ T, N ≤ T → ∀ φ : ℝ → ℝ, valueP C T φ v = valueP C T φ u) (hw : ∀ s c, w s c = (u s c + v s c) / 2)
    (hne : ∃ s c, u s c ≠ v s c) : SuperiorP C w u := by
  have val : ∀ (φ : ℝ → ℝ) (x : C.State → W.Being → ℝ) (T : ℕ), valueP C T φ x =
      ∑ s ∈ C.states, ∑ c ∈ W.upto T, C.prob s * C.chance c * φ (x s c) := fun _ _ _ => rfl
  have e : ∀ (φ : ℝ → ℝ) (T : ℕ), (valueP C T φ u + valueP C T φ v) / 2 =
      ∑ s ∈ C.states, ∑ c ∈ W.upto T, C.prob s * C.chance c * ((φ (u s c) + φ (v s c)) / 2) := fun φ T => by
    rw [val, val, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by ring
  have tl : ∀ {φ : ℝ → ℝ}, Chooser φ → ∀ s c, C.prob s * C.chance c * ((φ (u s c) + φ (v s c)) / 2) ≤
      C.prob s * C.chance c * φ (w s c) := fun hφ s c => by
    rw [hw]
    exact mul_le_mul_of_nonneg_left (EqualRights.chooser_mid hφ _ _) (mul_pos (C.prob_pos s) (C.chance_pos c)).le
  obtain ⟨s₀, c₀, hne⟩ := hne
  refine ⟨(Filter.eventually_ge_atTop N).mono fun T hT φ hφ => ?_, fun x => min x ((u s₀ c₀ + v s₀ c₀) / 2),
    chooser_min _, (Filter.eventually_ge_atTop (max N (W.gen c₀))).mono fun T hT => ?_⟩
  · have h1 : valueP C T φ u = (valueP C T φ u + valueP C T φ v) / 2 := by rw [hv T hT φ]; ring
    rw [h1, e, val]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => tl hφ s c
  · have hc : c₀ ∈ W.upto T := W.mem_upto.2 ((le_max_right _ _).trans hT)
    have h1 : ∀ φ : ℝ → ℝ, valueP C T φ u = (valueP C T φ u + valueP C T φ v) / 2 := fun φ => by
      rw [hv T ((le_max_left _ _).trans hT) φ]; ring
    rw [h1, e, val]
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun c _ => tl (chooser_min _) s c)
      ⟨s₀, C.mem_states s₀, Finset.sum_lt_sum (fun c _ => tl (chooser_min _) s₀ c) ⟨c₀, hc, ?_⟩⟩
    rw [hw]
    exact mul_lt_mul_of_pos_left (EqualRights.min_mid_strict hne) (mul_pos (C.prob_pos s₀) (C.chance_pos c₀))

abbrev judgedW (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) (s : C.State)
    (c : W.Being) : ℝ := A (C.welfare l) s c

open Classical in

theorem read_odds_eq (hA : Averages C A) (hj : JustifiedA C A l) (hc : C.chance b = C.chance b')
    (hcp : CounterpartO (judgedW C A) b b' l l')
    (hsh : ∃ h ∈ C.feasible, ∀ s c, C.welfare h s c = (C.welfare l s c + C.welfare l' s c) / 2) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (A (C.welfare l) s b) = ∑ s ∈ C.states, C.prob s * φ (A (C.welfare l) s b') := by
  obtain ⟨m, hm⟩ := hcp
  obtain ⟨h, hh, hs⟩ := hsh
  have hv : ∀ T, max (W.gen b) (W.gen b') ≤ T → ∀ φ : ℝ → ℝ,
      valueP C T φ (A (C.welfare l')) = valueP C T φ (A (C.welfare l)) := fun T hT φ =>
    valueP_of_lotteries hc (le_of_max_le_left hT) (le_of_max_le_right hT) φ fun c =>
      m.sum_eq fun s s' p => congrArg φ (hm.obs s s' p c)
  have eq : ∀ s c, A (C.welfare l) s c = A (C.welfare l') s c := by
    by_contra hne
    push Not at hne
    exact hj.2 h hh (superiorP_mean hv (hA _ _ _ hs) hne)
  symm
  refine m.sum_eq (f := fun s => φ (A (C.welfare l) s b)) (g := fun s => φ (A (C.welfare l) s b')) fun s s' p => ?_
  have := hm.obs s s' p b'
  simp only [judgedW, Equiv.swap_apply_right] at this
  show φ (A (C.welfare l) s' b') = _
  rw [eq s' b', this]

theorem rights_eq_of_decisive (hA : Averages C A) (hj : JustifiedA C A l) (hal : AlikeAt C A l b b')
    (hsh : ∀ l' ∈ C.feasible, CounterpartO (full C A) b b' l l' →
      ∃ h ∈ C.feasible, ∀ s c, C.welfare h s c = (C.welfare l s c + C.welfare l' s c) / 2) {r : W.Right}
    (hd : ¬ (C.holds l b r ↔ C.holds l b' r) → ∃ φ : ℝ → ℝ, ∑ s ∈ C.states, C.prob s * φ (A (C.welfare l) s b) ≠
      ∑ s ∈ C.states, C.prob s * φ (A (C.welfare l) s b')) : C.holds l b r ↔ C.holds l b' r := by
  by_contra hne
  obtain ⟨hc, -, k, hk, m, hm⟩ := hal
  obtain ⟨φ, hφ⟩ := hd hne
  exact hφ (read_odds_eq hA hj hc ⟨m, hm.holds, fun s s' p c => congrArg (·.2.1) (hm.obs s s' p c)⟩
    (hsh k hk ⟨m, hm⟩) φ)

theorem order_eq_orderAll {S : Set C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
    (h : ∀ l ∈ S, (RightsTestR C A l ↔ RightsTestAll C A l)) : OrderOfDecision C A S compt t = OrderAll C A S compt t :=
  NatureFreeOrder.undom_first_third_congr (fun _ _ => Iff.rfl) h

theorem order_eq_orderAll_of_same {S : Set C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
    (h : ∀ l ∈ S, ∀ r b b', W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)) :
    OrderOfDecision C A S compt t = OrderAll C A S compt t :=
  order_eq_orderAll fun l hl => iff_of_true (rightsTestR_of_same_holds (h l hl))
    fun r b b' hb hb' _ => h l hl r b b' hb hb'

namespace Third

open Lex.Checks.TwoOffices (world kindT)
open Lex.Inst.Restriction.UnequalModel (badU)

local notation "σ₀₁" => @Equiv.swap (Fin 5) (fun a b => Classical.propDecidable (a = b)) (0 : Fin 5) (1 : Fin 5)

def H (l : Fin 4) (b : Fin 5) : Prop := (l = 0 → b ≠ 1) ∧ (l = 1 → b ≠ 0)

noncomputable abbrev mk (loss pw : Fin 4 → Fin 5 → ℝ) (h0 : ∀ l b, 0 ≤ loss l b) (p0 : ∀ l b, 0 ≤ pw l b)
    (p1 : ∀ l, ∑ b, pw l b ≤ 1) : Contract world :=
  { mkS (fun _ : Fin 3 => 1) (fun _ => one_pos) badU
      (fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩)
      (fun s => ⟨if s = 0 then 1 else 0, by fin_cases s <;> decide⟩)
      (fun b => by fin_cases b <;> decide) (Fin 4) (fun l _ b => loss l b) (fun l _ b => h0 l b) H with
    power := fun l _ _ h => Sum.elim (pw l) (fun _ => 0) h
    power_nonneg := fun l _ _ h => by cases h; exacts [p0 l _, le_rfl]
    power_total := fun l _ _ F => by
      classical
      have e : ∑ h ∈ F, Sum.elim (pw l) (fun _ => (0 : ℝ)) h = ∑ b ∈ F.toLeft, pw l b := by
        conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := F), Finset.sum_disjSum]
        simp
      exact e.trans_le ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => p0 l b).trans (p1 l)) }

variable {loss pw : Fin 4 → Fin 5 → ℝ} {h0 : ∀ l b, 0 ≤ loss l b} {p0 : ∀ l b, 0 ≤ pw l b} {p1 : ∀ l, ∑ b, pw l b ≤ 1}

def LeavesSure (C : Contract world) (A : (C.State → world.Being → ℝ) → C.State → world.Being → ℝ) : Prop :=
  ∀ v : Fin 5 → ℝ, A (fun _ b => v b) = fun _ b => v b

theorem leavesSure_id (C : Contract world) : LeavesSure C id := fun _ => rfl

theorem leavesSure_apg (C : Contract world) (cap : world.Being → Prop) : LeavesSure C (C.apgProfile cap) := fun v => by
  funext s b
  unfold Contract.apgProfile
  split_ifs
  · exact Contract.conductPart_of_const (w := fun (_ : C.State) (b : world.Being) => v b) (fun _ _ _ => rfl) s
  · rfl

variable {A : ((mk loss pw h0 p0 p1).State → world.Being → ℝ) → (mk loss pw h0 p0 p1).State → world.Being → ℝ}

theorem full_eq (hA : LeavesSure (mk loss pw h0 p0 p1) A) (l : Fin 4) (s : Fin 3) (c : Fin 5) :
    full (mk loss pw h0 p0 p1) A l s c = (((0 - loss l c, loss l c), fun _ => pw l c), (0 - loss l c, -loss l c)) := by
  have e1 : A ((mk loss pw h0 p0 p1).welfare l) = fun _ b => 0 - loss l b := hA fun b => 0 - loss l b
  have e2 : A (negS (mk loss pw h0 p0 p1) l) = fun _ b => -loss l b := hA fun b => -loss l b
  unfold full obsJ
  rw [e1, e2]; rfl

def Sw (loss pw : Fin 4 → Fin 5 → ℝ) (b b' : Fin 5) (l k : Fin 4) : Prop :=
  ∀ c : Fin 5, (H k c ↔ H l (Equiv.swap b b' c)) ∧ loss k c = loss l (Equiv.swap b b' c) ∧
    pw k c = pw l (Equiv.swap b b' c)

theorem swap_eq (b b' c : Fin 5) :
    @Equiv.swap (Fin 5) (fun a b => Classical.propDecidable (a = b)) b b' c = Equiv.swap b b' c := by
  congr!

noncomputable def same : Coupling (mk loss pw h0 p0 p1) where
  γ := fun (s s' : Fin 3) => if s' = s then 1 else 0
  nonneg s s' := by split_ifs <;> norm_num
  left s := by show ∑ s' : Fin 3, (if s' = s then (1 : ℝ) else 0) = 1; simp
  right s' := by show ∑ s : Fin 3, (if s' = s then (1 : ℝ) else 0) = 1; simp

theorem alikeAt_iff (hA : LeavesSure (mk loss pw h0 p0 p1) A) (l : Fin 4) (b b' : Fin 5) :
    AlikeAt (mk loss pw h0 p0 p1) A l b b' ↔ ∃ k, Sw loss pw b b' l k := by
  constructor
  · rintro ⟨-, -, k, -, m, hm⟩
    refine ⟨k, fun c => ?_⟩
    obtain ⟨s, hs⟩ := m.exists_left (0 : Fin 3)
    have h1 := hm.holds c ()
    have h2 : full (mk loss pw h0 p0 p1) A k (0 : Fin 3) c = full (mk loss pw h0 p0 p1) A l s _ := hm.obs s _ hs c
    rw [full_eq hA, full_eq hA] at h2
    rw [← swap_eq]
    exact ⟨h1, congrArg (·.1.1.2) h2, congrFun (congrArg (·.1.2) h2) .economic⟩
  · rintro ⟨k, hk⟩
    refine ⟨rfl, fun _ => Iff.rfl, k, Set.mem_univ _, same, fun c r => ?_, fun s s' _ c => ?_⟩
    · have := (hk c).1; rw [← swap_eq] at this; exact this
    · have := hk c; rw [← swap_eq] at this
      show full (mk loss pw h0 p0 p1) A k s' c = full (mk loss pw h0 p0 p1) A l s _
      rw [full_eq hA, full_eq hA, this.2.1, this.2.2]

theorem alikeR_iff (hA : LeavesSure (mk loss pw h0 p0 p1) A) (b b' : Fin 5) :
    AlikeR (mk loss pw h0 p0 p1) A b b' ↔ ∀ l, ∃ k, Sw loss pw b b' l k := by
  constructor
  · exact fun h l => (alikeAt_iff hA l b b').1 (h.alikeAt (Set.mem_univ _))
  · intro h
    have key : ∀ l k : Fin 4, Sw loss pw b b' l k →
        ObsLaw (full (mk loss pw h0 p0 p1) A) (full (mk loss pw h0 p0 p1) A)
          (@Equiv.swap (Fin 5) (fun a b => Classical.propDecidable (a = b)) b b') (same (h0 := h0) (p0 := p0) (p1 := p1)).γ l k :=
      fun l k hk => ⟨fun c r => by have := (hk c).1; rw [← swap_eq] at this; exact this, fun s s' _ c => by
        have := hk c; rw [← swap_eq] at this
        rw [full_eq hA, full_eq hA, this.2.1, this.2.2]⟩
    have inv : ∀ l k : Fin 4, Sw loss pw b b' l k → Sw loss pw b b' k l := fun l k hk c => by
      have := hk (Equiv.swap b b' c)
      rw [Equiv.swap_apply_self] at this
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    exact ⟨rfl, fun _ => Iff.rfl, ⟨⟨same.γ, same.nonneg, same.left, same.right,
      fun l _ => (h l).imp fun k hk => ⟨Set.mem_univ _, key l k hk⟩,
      fun l _ => (h l).imp fun k hk => ⟨Set.mem_univ _, key k l (inv l k hk)⟩⟩⟩⟩

abbrev levels (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (l : C.Law) (s : C.State)
    (c : W.Being) := (((C.welfare l s c, C.suffering l s c), obsJ C A l s c) : (ℝ × ℝ) × (ℝ × ℝ))

noncomputable def pwT (l : Fin 4) (b : Fin 5) : ℝ := if l = 3 then ![3 / 4, 1 / 4, 0, 0, 0] b else 0

noncomputable def pwF (_ : Fin 4) (b : Fin 5) : ℝ := ![3 / 4, 1 / 4, 0, 0, 0] b

noncomputable def lossT (l : Fin 4) (b : Fin 5) : ℝ := if l = 3 then ![1, 2, 1, 1, 1] b else 0

theorem lossT_nonneg (l : Fin 4) (b : Fin 5) : 0 ≤ lossT l b := by
  unfold lossT; split_ifs
  · fin_cases b <;> norm_num
  · exact le_rfl

theorem pwF_nonneg (l : Fin 4) (b : Fin 5) : 0 ≤ pwF l b := by unfold pwF; fin_cases b <;> norm_num
theorem pwF_sum (l : Fin 4) : ∑ b, pwF l b ≤ 1 := by
  simp only [pwF, Fin.sum_univ_five]; norm_num [Matrix.cons_val]
theorem pwT_nonneg (l : Fin 4) (b : Fin 5) : 0 ≤ pwT l b := by
  unfold pwT; split_ifs
  · exact pwF_nonneg l b
  · exact le_rfl
theorem pwT_sum (l : Fin 4) : ∑ b, pwT l b ≤ 1 := by
  unfold pwT; split_ifs
  · exact pwF_sum l
  · simp

theorem pwT_ne (k : Fin 4) (b : Fin 5) (hb : b ≠ 1) : pwT k b ≠ pwT 3 1 := by
  fin_cases k <;> fin_cases b <;> first | exact absurd rfl hb | norm_num [pwT]
theorem lossT_ne (k : Fin 4) (b : Fin 5) (hb : b ≠ 1) : lossT k b ≠ lossT 3 1 := by
  fin_cases k <;> fin_cases b <;> first | exact absurd rfl hb | norm_num [lossT]

noncomputable abbrev plain : Contract world :=
  mk (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => by simp)

noncomputable abbrev power : Contract world := mk (fun _ _ => 0) pwT (fun _ _ => le_rfl) pwT_nonneg pwT_sum

noncomputable abbrev cost : Contract world := mk lossT (fun _ _ => 0) lossT_nonneg (fun _ _ => le_rfl) (fun _ => by simp)

noncomputable abbrev fixed : Contract world := mk (fun _ _ => 0) pwF (fun _ _ => le_rfl) pwF_nonneg pwF_sum

theorem sw01 (h : ∀ c, loss 0 c = 0 ∧ loss 1 c = 0 ∧ pw 0 c = 0 ∧ pw 1 c = 0) : Sw loss pw 0 1 0 1 := fun c => by
  refine ⟨?_, by rw [(h c).2.1, (h _).1], by rw [(h c).2.2.2, (h _).2.2.1]⟩
  fin_cases c <;> simp [H, Equiv.swap_apply_def]

theorem law0_fails (hA : LeavesSure (mk loss pw h0 p0 p1) A)
    (h : ∀ c, loss 0 c = 0 ∧ loss 1 c = 0 ∧ pw 0 c = 0 ∧ pw 1 c = 0) :
    ¬ RightsTestR (mk loss pw h0 p0 p1) A (0 : Fin 4) :=
  not_rightsTestR_of_alike (r := ()) ((alikeAt_iff hA 0 0 1).2 ⟨1, sw01 h⟩) trivial trivial
    (show H 0 0 by simp [H]) (show ¬ H 0 1 by simp [H])

theorem law0_passes (h : ∀ b : Fin 5, b ≠ 1 → ¬ AlikeR (mk loss pw h0 p0 p1) A (1 : Fin 5) b) :
    RightsTestAll (mk loss pw h0 p0 p1) A (0 : Fin 4) := fun r b b' _ _ hal => by
  by_cases h1 : b = 1
  · subst h1
    by_cases h2 : b' = 1
    · subst h2; exact Iff.rfl
    · exact absurd hal (h b' h2)
  · by_cases h2 : b' = 1
    · subst h2; exact absurd ((alikeR_equivalence _ _).symm hal) (h b h1)
    · exact iff_of_true (show H 0 b from ⟨fun _ => h1, fun e => absurd e (by decide)⟩)
        (show H 0 b' from ⟨fun _ => h2, fun e => absurd e (by decide)⟩)

theorem third_law {A₀ A₁} (hA₀ : LeavesSure plain A₀) (hA₁ : LeavesSure power A₁) :
    (AlikeR plain A₀ (0 : Fin 5) (1 : Fin 5) ∧ ¬ RightsTestAll plain A₀ (0 : Fin 4)) ∧
    (¬ AlikeR power A₁ (0 : Fin 5) (1 : Fin 5) ∧ RightsTestAll power A₁ (0 : Fin 4)) ∧
    ¬ RightsTestR power A₁ (0 : Fin 4) := by
  have a : AlikeR plain A₀ (0 : Fin 5) (1 : Fin 5) := (alikeR_iff hA₀ 0 1).2 fun l => by
    refine ⟨![1, 0, 2, 3] l, fun c => ⟨?_, rfl, rfl⟩⟩
    fin_cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
  have n : ∀ b : Fin 5, b ≠ 1 → ¬ AlikeR power A₁ (1 : Fin 5) b := fun b hb h => by
    obtain ⟨k, hk⟩ := (alikeR_iff hA₁ 1 b).1 h 3
    have := (hk b).2.2
    rw [Equiv.swap_apply_right] at this
    exact pwT_ne k b hb this
  exact ⟨⟨a, fun k => (show ¬ H 0 1 by simp [H]) ((k () 0 1 trivial trivial a).1 (show H 0 0 by simp [H]))⟩,
    ⟨fun h => n 0 (by decide) ((alikeR_equivalence _ _).symm h), law0_passes n⟩,
    law0_fails hA₁ fun c => ⟨rfl, rfl, by simp [pwT], by simp [pwT]⟩⟩

theorem third_law_levels {A₁} (hA₁ : LeavesSure cost A₁) :
    (∀ s b, cost.welfare (3 : Fin 4) s b < cost.welfare (2 : Fin 4) s b) ∧
    RightsTestAll cost A₁ (0 : Fin 4) ∧ ¬ RightsTestR cost A₁ (0 : Fin 4) := by
  have n : ∀ b : Fin 5, b ≠ 1 → ¬ AlikeR cost A₁ (1 : Fin 5) b := fun b hb h => by
    obtain ⟨k, hk⟩ := (alikeR_iff hA₁ 1 b).1 h 3
    have := (hk b).2.1
    rw [Equiv.swap_apply_right] at this
    exact lossT_ne k b hb this
  refine ⟨fun s b => ?_, law0_passes n, law0_fails hA₁ fun c => ⟨by simp [lossT], by simp [lossT], rfl, rfl⟩⟩
  show 0 - lossT 3 b < 0 - lossT 2 b
  change Fin 5 at b
  fin_cases b <;> norm_num [lossT]

theorem levels_only {A₁ A₂} (hA₁ : LeavesSure cost A₁) (hA₂ : LeavesSure fixed A₂) :
    ¬ AlikeO (levels cost A₁) (0 : Fin 5) (1 : Fin 5) ∧
    AlikeO (levels fixed A₂) (0 : Fin 5) (1 : Fin 5) ∧ ∀ l : Fin 4, ¬ AlikeAt fixed A₂ l (0 : Fin 5) (1 : Fin 5) := by
  classical
  refine ⟨?_, ?_, fun l h => ?_⟩
  · rintro ⟨-, -, ⟨m⟩⟩
    obtain ⟨k, -, h⟩ := m.fwd (3 : Fin 4) (Set.mem_univ _)
    obtain ⟨s, hs⟩ := m.exists_left (0 : Fin 3)
    exact lossT_ne k 0 (by decide) ((congrArg (·.1.2) (h.obs s _ hs (0 : Fin 5))).trans
      (congrArg (lossT 3) ((swap_eq 0 1 0).trans (by decide))))
  · have k : ∀ l l' : Fin 4, (∀ c, H l' c ↔ H l (Equiv.swap 0 1 c)) →
        ObsLaw (levels fixed A₂) (levels fixed A₂) σ₀₁ (fun (s s' : Fin 3) => if s' = s then 1 else 0) l l' :=
      fun l l' hH => ⟨fun c _ => by have := hH c; rw [← swap_eq] at this; exact this, fun s s' _ c => by
        have e : ∀ (j : Fin 4) (t : Fin 3) (d : Fin 5), levels fixed A₂ j t d = ((0 - 0, 0), (0 - 0, -0)) := fun j t d => by
          have e1 : A₂ (fixed.welfare j) = fun _ _ => 0 - 0 := hA₂ fun _ => 0 - 0
          have e2 : A₂ (negS fixed j) = fun _ _ => -0 := hA₂ fun _ => -0
          unfold levels obsJ
          rw [e1, e2]
        exact (e l' s' c).trans (e l s _).symm⟩
    have hsw : ∀ l : Fin 4, ∀ c, H (![1, 0, 2, 3] l) c ↔ H l (Equiv.swap 0 1 c) := fun l c => by
      fin_cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
    have hsw' : ∀ l : Fin 4, ∀ c, H l c ↔ H (![1, 0, 2, 3] l) (Equiv.swap 0 1 c) := fun l c => by
      fin_cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
    exact ⟨rfl, fun _ => Iff.rfl, ⟨⟨fun (s s' : Fin 3) => if s' = s then 1 else 0,
      fun s s' => by split_ifs <;> norm_num,
      fun s => by show ∑ s' : Fin 3, (if s' = s then (1 : ℝ) else 0) = 1; simp,
      fun s' => by show ∑ s : Fin 3, (if s' = s then (1 : ℝ) else 0) = 1; simp,
      fun l _ => ⟨_, Set.mem_univ _, k l _ (hsw l)⟩, fun l _ => ⟨_, Set.mem_univ _, k _ l (hsw' l)⟩⟩⟩⟩
  · obtain ⟨k, hk⟩ := (alikeAt_iff hA₂ l 0 1).1 h
    have := (hk 0).2.2
    norm_num [pwF] at this

end Third

end AlikeAtLaw

end Lex

#print axioms Lex.AlikeAtLaw.Third.third_law
#print axioms Lex.AlikeAtLaw.rights_eq_of_decisive
