import Lex.Supermajority
import Lex.Assemble
import Lex.General.Shared

open Finset

namespace Lex.WeightedSupermajority

open Contract (felt felt_id felt_nonneg felt_ratio felt_min turnout sfor wcost sfor_not)

theorem felt_below {φ : ℝ → ℝ} (hφ : Chooser φ) {a b W f : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hf : 0 ≤ f)
    (h : (a + b) * f ≤ a * W) : felt φ b * f ≤ felt φ a * (W - f) := by
  rcases eq_or_lt_of_le (hb.trans hba) with h0 | ha
  · have hb0 : b = 0 := le_antisymm (by linarith) hb
    subst hb0
    rw [← h0]
    simp [felt]
  · have hr := felt_ratio hφ hb hba
    have hA := felt_nonneg hφ.1 (hb.trans hba)
    have k1 : a * felt φ b * f ≤ b * felt φ a * f := mul_le_mul_of_nonneg_right hr hf
    have k2 : felt φ a * (b * f) ≤ felt φ a * (a * (W - f)) := mul_le_mul_of_nonneg_left (by linarith) hA
    have k3 : a * (felt φ b * f) ≤ a * (felt φ a * (W - f)) := by linarith
    exact le_of_mul_le_mul_left k3 ha

theorem felt_above {φ : ℝ → ℝ} (hφ : Chooser φ) {a b W f : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hfW : f ≤ W)
    (h : a * W ≤ (a + b) * f) : felt φ a * (W - f) ≤ felt φ b * f := by
  rcases eq_or_lt_of_le (ha.trans hab) with h0 | hb
  · have ha0 : a = 0 := le_antisymm (by linarith) ha
    subst ha0
    rw [← h0]
    simp [felt]
  · have hr := felt_ratio hφ ha hab
    have hB := felt_nonneg hφ.1 (ha.trans hab)
    have k1 : b * felt φ a * (W - f) ≤ a * felt φ b * (W - f) :=
      mul_le_mul_of_nonneg_right hr (by linarith)
    have k2 : felt φ b * (a * (W - f)) ≤ felt φ b * (b * f) := mul_le_mul_of_nonneg_left (by linarith) hB
    have k3 : b * (felt φ a * (W - f)) ≤ b * (felt φ b * f) := by linarith
    exact le_of_mul_le_mul_left k3 hb

section Relabel

variable {ι σ : Type*} (w : ι → ℝ) (E : Finset ι) (S : Finset σ) (pr : σ → ℝ) (fav : σ → ι → Prop)

theorem cost_relabel (a b e : ℝ) (pass : σ → Prop) :
    wcost w E S pr fav a b e pass =
      e * ∑ s ∈ S, pr s + wcost w E S pr (fun s i => ¬ fav s i) b a (-e) (fun s => ¬ pass s) := by
  classical
  unfold wcost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sfor_not]
  by_cases h : pass s
  · simp only [h, not_true_eq_false, ↓reduceIte]
    ring
  · simp only [h, not_false_eq_true, ↓reduceIte]
    ring

theorem quota_relabel (θ : ℝ) (s : σ) :
    ¬ θ * turnout w E ≤ sfor w E fav s ↔ (1 - θ) * turnout w E < sfor w E (fun s i => ¬ fav s i) s := by
  rw [sfor_not, not_le]
  constructor <;> intro h <;> linarith

theorem threshold_relabel (a b e : ℝ) (s : σ) :
    ¬ a * turnout w E + e ≤ (a + b) * sfor w E fav s ↔
      b * turnout w E + -e < (b + a) * sfor w E (fun s i => ¬ fav s i) s := by
  rw [sfor_not, not_le]
  constructor <;> intro h <;> linarith

end Relabel

section Vote

open Classical

variable {W : World}

noncomputable def total (C : Contract W) (E : Finset W.Being) : ℝ := ∑ v ∈ E, C.chance v

noncomputable def pro (C : Contract W) (E : Finset W.Being) (fav : C.State → W.Being → Prop) (s : C.State) : ℝ :=
  ∑ v ∈ E.filter (fav s), C.chance v

structure WVote (C : Contract W) where
  voters : Finset W.Being
  others : Finset W.Being
  disjoint : Disjoint voters others
  favours : C.State → W.Being → Prop
  law : ℝ → C.Law
  a : ℝ
  b : ℝ
  F₁ : ℝ
  F₂ : ℝ
  welfare_voter : ∀ θ s v, v ∈ voters → C.welfare (law θ) s v =
    if θ * total C voters ≤ pro C voters favours s then (if favours s v then 0 else -a)
    else (if favours s v then -b else 0)
  welfare_other : ∀ θ s v, v ∈ others → C.welfare (law θ) s v =
    if θ * total C voters ≤ pro C voters favours s then -F₁ else -F₂
  welfare_rest : ∀ θ s v, v ∉ voters → v ∉ others → C.welfare (law θ) s v = C.welfare (law 0) s v

namespace WVote

variable {C : Contract W} (Q : WVote C)

noncomputable def tot : ℝ := total C Q.voters

noncomputable def fv (s : C.State) : ℝ := pro C Q.voters Q.favours s

def pass (θ : ℝ) (s : C.State) : Prop := θ * Q.tot ≤ Q.fv s

noncomputable def m : ℝ := ∑ o ∈ Q.others, C.chance o

noncomputable def E (φ : ℝ → ℝ) : ℝ := Q.m * (φ (-Q.F₂) - φ (-Q.F₁))

noncomputable def sc (φ : ℝ → ℝ) (θ : ℝ) (s : C.State) : ℝ :=
  if Q.pass θ s then felt φ Q.a * (Q.tot - Q.fv s) + Q.E φ else felt φ Q.b * Q.fv s

noncomputable def costφ (φ : ℝ → ℝ) (θ : ℝ) : ℝ := ∑ s ∈ C.states, C.prob s * Q.sc φ θ s

theorem sc_pass {φ : ℝ → ℝ} {θ : ℝ} {s : C.State} (h : Q.pass θ s) :
    Q.sc φ θ s = felt φ Q.a * (Q.tot - Q.fv s) + Q.E φ := by
  rw [sc, ite_eq_left h]

theorem sc_fail {φ : ℝ → ℝ} {θ : ℝ} {s : C.State} (h : ¬ Q.pass θ s) : Q.sc φ θ s = felt φ Q.b * Q.fv s := by
  rw [sc, ite_eq_right h]

theorem sc_congr {φ : ℝ → ℝ} {θ θ' : ℝ} {s : C.State} (h : Q.pass θ' s ↔ Q.pass θ s) : Q.sc φ θ' s = Q.sc φ θ s := by
  by_cases hp : Q.pass θ s
  · rw [Q.sc_pass (h.2 hp), Q.sc_pass hp]
  · rw [Q.sc_fail (mt h.1 hp), Q.sc_fail hp]

theorem fv_eq (s : C.State) : Q.fv s = ∑ v ∈ Q.voters, if Q.favours s v then C.chance v else 0 := by
  rw [fv, pro, Finset.sum_filter]

theorem tot_nonneg : 0 ≤ Q.tot := Finset.sum_nonneg fun v _ => (C.chance_pos v).le

theorem fv_nonneg (s : C.State) : 0 ≤ Q.fv s := Finset.sum_nonneg fun v _ => (C.chance_pos v).le

theorem fv_le (s : C.State) : Q.fv s ≤ Q.tot :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => (C.chance_pos v).le

theorem m_nonneg : 0 ≤ Q.m := Finset.sum_nonneg fun v _ => (C.chance_pos v).le

theorem pass_mono {θ θ' : ℝ} (hle : θ' ≤ θ) {s : C.State} (h : Q.pass θ s) : Q.pass θ' s :=
  (mul_le_mul_of_nonneg_right hle Q.tot_nonneg).trans h

theorem pass_one_iff (s : C.State) : Q.pass 1 s ↔ Q.fv s = Q.tot := by
  unfold pass
  rw [one_mul]
  exact ⟨fun h => le_antisymm (Q.fv_le s) h, fun h => h.ge⟩

theorem pass_zero (s : C.State) : Q.pass 0 s := by
  unfold pass
  rw [zero_mul]
  exact Q.fv_nonneg s

theorem not_pass_of_gt (hW : 0 < Q.tot) {θ : ℝ} (hθ : 1 < θ) (s : C.State) : ¬ Q.pass θ s := by
  unfold pass
  have := Q.fv_le s
  nlinarith

theorem pass_max {θ θ' : ℝ} {s : C.State} : Q.pass (max θ θ') s ↔ Q.pass θ s ∧ Q.pass θ' s := by
  unfold pass
  rw [max_mul_of_nonneg _ _ Q.tot_nonneg, max_le_iff]

theorem pass_min {θ θ' : ℝ} {s : C.State} : Q.pass (min θ θ') s ↔ Q.pass θ s ∨ Q.pass θ' s := by
  unfold pass
  rw [min_mul_of_nonneg _ _ Q.tot_nonneg, min_le_iff]

theorem exists_quota_gt (hW : 0 < Q.tot) (t : ℝ) : ∃ θ₂, ∀ s, Q.pass θ₂ s ↔ t * Q.tot < Q.fv s := by
  by_cases hU : (C.states.filter fun s => t * Q.tot < Q.fv s).Nonempty
  · obtain ⟨s₁, hs₁, hmin⟩ := (C.states.filter fun s => t * Q.tot < Q.fv s).exists_min_image Q.fv hU
    have h1 := (Finset.mem_filter.1 hs₁).2
    refine ⟨Q.fv s₁ / Q.tot, fun s => ?_⟩
    unfold pass
    rw [div_mul_cancel₀ _ hW.ne']
    constructor
    · intro h
      linarith
    · intro h
      exact hmin s (Finset.mem_filter.2 ⟨C.mem_states s, h⟩)
  · refine ⟨2, fun s => ⟨fun h => absurd h (Q.not_pass_of_gt hW (by norm_num) s), fun h => ?_⟩⟩
    exact absurd ⟨s, Finset.mem_filter.2 ⟨C.mem_states s, h⟩⟩ hU

theorem fv_of_all {s : C.State} (h : ∀ v ∈ Q.voters, Q.favours s v) : Q.fv s = Q.tot := by
  rw [fv, pro, Finset.filter_true_of_mem h]
  rfl

theorem fv_of_none {s : C.State} (h : ∀ v ∈ Q.voters, ¬ Q.favours s v) : Q.fv s = 0 := by
  rw [fv, pro, Finset.filter_false_of_mem h, Finset.sum_empty]

theorem fv_add_le {s : C.State} {v : W.Being} (hv : v ∈ Q.voters) (hf : ¬ Q.favours s v) :
    Q.fv s + C.chance v ≤ Q.tot := by
  have hnot : v ∉ Q.voters.filter (Q.favours s) := fun h => hf (Finset.mem_filter.1 h).2
  have hsub : insert v (Q.voters.filter (Q.favours s)) ⊆ Q.voters :=
    Finset.insert_subset hv (Finset.filter_subset _ _)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (C.chance_pos u).le
  rw [Finset.sum_insert hnot] at h
  unfold fv pro tot total
  linarith

theorem le_fv {s : C.State} {v : W.Being} (hv : v ∈ Q.voters) (hf : Q.favours s v) : C.chance v ≤ Q.fv s :=
  Finset.single_le_sum (f := C.chance) (fun u _ => (C.chance_pos u).le) (Finset.mem_filter.2 ⟨hv, hf⟩)

theorem fv_all_but {s : C.State} {v₀ : W.Being} (hv₀ : v₀ ∈ Q.voters)
    (h : ∀ v ∈ Q.voters, Q.favours s v ↔ v ≠ v₀) : Q.fv s + C.chance v₀ = Q.tot := by
  have hset : Q.voters.filter (Q.favours s) = Q.voters.erase v₀ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hf⟩
      exact ⟨(h v hv).1 hf, hv⟩
    · rintro ⟨hne, hv⟩
      exact ⟨hv, (h v hv).2 hne⟩
  rw [fv, pro, hset, tot, total]
  exact Finset.sum_erase_add _ _ hv₀

def MinDissent (w₀ : ℝ) : Prop := ∀ s, Q.fv s < Q.tot → Q.fv s + w₀ ≤ Q.tot

def MinAssent (w₀ : ℝ) : Prop := ∀ s, 0 < Q.fv s → w₀ ≤ Q.fv s

theorem minDissent_of_le {w₀ : ℝ} (h : ∀ v ∈ Q.voters, w₀ ≤ C.chance v) : Q.MinDissent w₀ := by
  intro s hs
  by_cases hall : ∀ v ∈ Q.voters, Q.favours s v
  · exact absurd (Q.fv_of_all hall) hs.ne
  · push Not at hall
    obtain ⟨v, hv, hf⟩ := hall
    linarith [Q.fv_add_le hv hf, h v hv]

theorem minAssent_of_le {w₀ : ℝ} (h : ∀ v ∈ Q.voters, w₀ ≤ C.chance v) : Q.MinAssent w₀ := by
  intro s hs
  by_cases hnone : ∀ v ∈ Q.voters, ¬ Q.favours s v
  · exact absurd (Q.fv_of_none hnone) hs.ne'
  · push Not at hnone
    obtain ⟨v, hv, hf⟩ := hnone
    exact (h v hv).trans (Q.le_fv hv hf)

noncomputable def base (T : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ C.states, (C.prob s * (Q.tot * φ 0 + Q.m * φ (-Q.F₂)) +
    ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v))

theorem state_eq {T : ℕ} (hT : Q.voters ∪ Q.others ⊆ W.upto T) (φ : ℝ → ℝ) (θ : ℝ) (s : C.State) :
    ∑ v ∈ W.upto T, C.prob s * C.chance v * φ (C.welfare (Q.law θ) s v) =
      (C.prob s * (Q.tot * φ 0 + Q.m * φ (-Q.F₂)) +
        ∑ v ∈ W.upto T \ (Q.voters ∪ Q.others), C.prob s * C.chance v * φ (C.welfare (Q.law 0) s v)) -
      C.prob s * Q.sc φ θ s := by
  have h := Lex.Supermajority.vote_state_eq Q.disjoint hT φ (L₀ := Q.law 0) (pass := Q.pass θ s) (fav := Q.favours s)
    (Q.welfare_voter θ s) (Q.welfare_other θ s) (Q.welfare_rest θ s)
  rw [h]
  rfl

theorem value_eq {T : ℕ} (hT : Q.voters ∪ Q.others ⊆ W.upto T) (φ : ℝ → ℝ) (θ : ℝ) :
    C.value T φ (Q.law θ) = Q.base T φ - Q.costφ φ θ := by
  unfold Contract.value base costφ
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => Q.state_eq hT φ θ s

theorem eventually_covers : ∀ᶠ T in Filter.atTop, Q.voters ∪ Q.others ⊆ W.upto T :=
  General.Shared.eventually_subset_upto _

theorem superior_of_sc {θ θ' : ℝ} (h : ∀ φ, Chooser φ → ∀ s, Q.sc φ θ' s ≤ Q.sc φ θ s)
    (hs : ∃ φ, Chooser φ ∧ ∃ s, Q.sc φ θ' s < Q.sc φ θ s) : C.Superior (Q.law θ') (Q.law θ) := by
  obtain ⟨ψ, hψ, s₀, hs₀⟩ := hs
  have hle : ∀ φ, Chooser φ → Q.costφ φ θ' ≤ Q.costφ φ θ := fun φ hφ =>
    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h φ hφ s) (C.prob_pos s).le
  have hlt : Q.costφ ψ θ' < Q.costφ ψ θ :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h ψ hψ s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left hs₀ (C.prob_pos s₀)⟩
  refine ⟨Q.eventually_covers.mono fun T hT φ hφ => ?_, ψ, hψ, Q.eventually_covers.mono fun T hT => ?_⟩
  · rw [Q.value_eq hT, Q.value_eq hT]
    linarith [hle φ hφ]
  · rw [Q.value_eq hT, Q.value_eq hT]
    linarith

theorem not_superior_of_sc {φ : ℝ → ℝ} (hφ : Chooser φ) {θ θ' : ℝ} (h : ∀ s, Q.sc φ θ s ≤ Q.sc φ θ' s)
    {s₀ : C.State} (h₀ : Q.sc φ θ s₀ < Q.sc φ θ' s₀) : ¬ C.Superior (Q.law θ') (Q.law θ) := by
  have hlt : Q.costφ φ θ < Q.costφ φ θ' :=
    Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩
  rintro ⟨hp, -⟩
  obtain ⟨T, hT, hT'⟩ := ((hp.apply φ hφ).and Q.eventually_covers).exists
  rw [Q.value_eq hT', Q.value_eq hT'] at hT
  linarith

theorem not_superior_of_agree {θ θ' : ℝ} (h : ∀ s, Q.pass θ' s ↔ Q.pass θ s) :
    ¬ C.Superior (Q.law θ') (Q.law θ) := by
  rintro ⟨-, φ, -, hs⟩
  obtain ⟨T, hT, hT'⟩ := (hs.and Q.eventually_covers).exists
  rw [Q.value_eq hT', Q.value_eq hT'] at hT
  have : Q.costφ φ θ' = Q.costφ φ θ := Finset.sum_congr rfl fun s _ => by rw [Q.sc_congr (h s)]
  linarith

theorem E_eq_zero (hF : Q.F₁ = Q.F₂) (φ : ℝ → ℝ) : Q.E φ = 0 := by
  rw [E, hF, sub_self, mul_zero]

theorem pass_threshold_iff (hab : 0 < Q.a + Q.b) (s : C.State) :
    Q.pass (Q.a / (Q.a + Q.b)) s ↔ Q.a * Q.tot ≤ (Q.a + Q.b) * Q.fv s := by
  unfold pass
  rw [div_mul_eq_mul_div, div_le_iff₀ hab, mul_comm (Q.fv s)]

theorem justified_of_band (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ : ℝ} (hfeas : Q.law θ ∈ C.feasible)
    (habove : ∀ s, Q.pass θ s → Q.a * Q.tot < (Q.a + Q.b) * Q.fv s)
    (hunan : ∀ s, Q.fv s = Q.tot → Q.pass θ s) : C.Justified (Q.law θ) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∀ s, Q.pass θ' s ↔ Q.pass θ s
  · exact Q.not_superior_of_agree hd hsup
  obtain ⟨s₀, hs₀⟩ := not_forall.1 hd
  rcases le_total θ' θ with hle | hle
  · obtain ⟨h1, h2⟩ := felt_min hb hab.le
    have key : ∀ s, Q.pass θ' s → ¬ Q.pass θ s →
        Q.sc (fun x => min x (-Q.b)) θ s = 0 ∧ 0 < Q.sc (fun x => min x (-Q.b)) θ' s := by
      intro s hp' hp
      have hlt : Q.fv s < Q.tot := lt_of_le_of_ne (Q.fv_le s) fun h => hp (hunan s h)
      rw [Q.sc_fail hp, Q.sc_pass hp', h1, h2, Q.E_eq_zero hF]
      have := mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)
      constructor
      · ring
      · linarith
    refine Q.not_superior_of_sc (chooser_min (-Q.b)) (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp : Q.pass θ s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩).ge
      · by_cases hp' : Q.pass θ' s
        · obtain ⟨k1, k2⟩ := key s hp' hp
          linarith
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp : ¬ Q.pass θ s₀ := fun hp => hs₀ ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩
      have hp' : Q.pass θ' s₀ := by
        by_contra hp'
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      obtain ⟨k1, k2⟩ := key s₀ hp' hp
      linarith
  · have key : ∀ s, Q.pass θ s → ¬ Q.pass θ' s → Q.sc id θ s < Q.sc id θ' s := by
      intro s hp hp'
      rw [Q.sc_pass hp, Q.sc_fail hp', Q.E_eq_zero hF]
      simp only [felt_id]
      have := habove s hp
      linarith
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp' : Q.pass θ' s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩).ge
      · by_cases hp : Q.pass θ s
        · exact (key s hp hp').le
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp' : ¬ Q.pass θ' s₀ := fun hp' => hs₀ ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩
      have hp : Q.pass θ s₀ := by
        by_contra hp
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      exact key s₀ hp hp'

theorem justified_of_gt (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ : ℝ} (hfeas : Q.law θ ∈ C.feasible)
    (hlo : Q.a / (Q.a + Q.b) < θ) (hhi : θ ≤ 1) : C.Justified (Q.law θ) := by
  have hab' : 0 < Q.a + Q.b := by linarith
  have hlo' : Q.a < θ * (Q.a + Q.b) := (div_lt_iff₀ hab').1 hlo
  refine Q.justified_of_band hF hb hab honly hfeas (fun s hp => ?_) (fun s h => ?_)
  · have hp' : θ * Q.tot ≤ Q.fv s := hp
    nlinarith [mul_lt_mul_of_pos_right hlo' hW, mul_le_mul_of_nonneg_left hp' hab'.le]
  · show θ * Q.tot ≤ Q.fv s
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hhi Q.tot_nonneg]

theorem justified_above (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (hfeas : ∀ θ, Q.law θ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) {s : C.State}
    (hp : Q.pass θ s) : Q.a * Q.tot < (Q.a + Q.b) * Q.fv s := by
  by_contra hle
  push Not at hle
  have hab' : 0 < Q.a + Q.b := by linarith
  obtain ⟨θ₂, hθ₂⟩ := Q.exists_quota_gt hW (Q.a / (Q.a + Q.b))
  have habove : ∀ s, Q.pass θ₂ s ↔ Q.a * Q.tot < (Q.a + Q.b) * Q.fv s := fun s => by
    rw [hθ₂, div_mul_eq_mul_div, div_lt_iff₀ hab', mul_comm (Q.fv s)]
  refine hJ.2 _ (hfeas (max θ θ₂)) (Q.superior_of_sc (fun φ hφ s' => ?_) ?_)
  · by_cases h : Q.pass (max θ θ₂) s' ↔ Q.pass θ s'
    · exact (Q.sc_congr h).le
    · have hp1 : Q.pass θ s' := by
        by_contra hn
        exact h ⟨fun h' => (Q.pass_max.1 h').1, fun h' => absurd h' hn⟩
      have hn2 : ¬ Q.pass (max θ θ₂) s' := fun h' => h ⟨fun _ => hp1, fun _ => h'⟩
      have hn3 : ¬ Q.pass θ₂ s' := fun h' => hn2 (Q.pass_max.2 ⟨hp1, h'⟩)
      have hle' : (Q.a + Q.b) * Q.fv s' ≤ Q.a * Q.tot := not_lt.1 fun h' => hn3 ((habove s').2 h')
      rw [Q.sc_fail hn2, Q.sc_pass hp1, Q.E_eq_zero hF, add_zero]
      exact felt_below hφ hb.le hab.le (Q.fv_nonneg s') hle'
  · refine ⟨fun x => min x (-Q.b), chooser_min (-Q.b), s, ?_⟩
    obtain ⟨h1, h2⟩ := felt_min hb.le hab.le
    have hn3 : ¬ Q.pass θ₂ s := fun h' => absurd ((habove s).1 h') (not_lt.2 hle)
    have hn2 : ¬ Q.pass (max θ θ₂) s := fun h' => hn3 (Q.pass_max.1 h').2
    have hlt : Q.fv s < Q.tot := by
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_left hc hab'.le
      nlinarith [mul_pos hb hW]
    rw [Q.sc_fail hn2, Q.sc_pass hp, h1, h2, Q.E_eq_zero hF]
    have := mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)
    linarith

theorem justified_unanimous (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hW : 0 < Q.tot) {θ : ℝ}
    (hfeas : Q.law (min θ 1) ∈ C.feasible) (hJ : C.Justified (Q.law θ)) {s : C.State}
    (hs : Q.fv s = Q.tot) : Q.pass θ s := by
  by_contra hn
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_) ⟨id, chooser_id, s, ?_⟩)
  · by_cases h : Q.pass (min θ 1) s' ↔ Q.pass θ s'
    · exact (Q.sc_congr h).le
    · have hn' : ¬ Q.pass θ s' := fun h' => h ⟨fun _ => h', fun _ => Q.pass_min.2 (Or.inl h')⟩
      have h1 : Q.pass 1 s' := by
        by_contra h1
        exact h ⟨fun h' => absurd ((Q.pass_min.1 h').resolve_right h1) hn', fun h' => absurd h' hn'⟩
      have hm : Q.pass (min θ 1) s' := Q.pass_min.2 (Or.inr h1)
      rw [Q.sc_pass hm, Q.sc_fail hn', Q.E_eq_zero hF, (Q.pass_one_iff s').1 h1, sub_self, mul_zero, add_zero]
      exact mul_nonneg (felt_nonneg hφ.1 hb.le) Q.tot_nonneg
  · have hm : Q.pass (min θ 1) s := Q.pass_min.2 (Or.inr ((Q.pass_one_iff s).2 hs))
    rw [Q.sc_pass hm, Q.sc_fail hn, Q.E_eq_zero hF, hs, sub_self, mul_zero, add_zero]
    simp only [felt_id]
    exact mul_pos hb hW

theorem justified_iff (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') (hfeas : ∀ θ, Q.law θ ∈ C.feasible) (θ : ℝ) :
    C.Justified (Q.law θ) ↔
      (∀ s, Q.pass θ s → Q.a * Q.tot < (Q.a + Q.b) * Q.fv s) ∧ (∀ s, Q.fv s = Q.tot → Q.pass θ s) :=
  ⟨fun hJ => ⟨fun _ hp => Q.justified_above hF hb hab hW hfeas hJ hp,
    fun _ hs => Q.justified_unanimous hF hb hW (hfeas _) hJ hs⟩,
   fun h => Q.justified_of_band hF hb.le hab honly (hfeas θ) h.1 h.2⟩

theorem threshold_rejected (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot)
    (hfeas : ∀ θ, Q.law θ ∈ C.feasible) {s : C.State} (htie : (Q.a + Q.b) * Q.fv s = Q.a * Q.tot) :
    ¬ C.Justified (Q.law (Q.a / (Q.a + Q.b))) := by
  intro hJ
  have hp := (Q.pass_threshold_iff (by linarith) s).2 htie.ge
  have := Q.justified_above hF hb hab hW hfeas hJ hp
  linarith

theorem entrenchment (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) (hW : 0 < Q.tot) {w₀ : ℝ}
    (hmin : Q.MinDissent w₀) (hcond : Q.b * (Q.tot - w₀) ≤ Q.a * w₀) (hfeas : Q.law 1 ∈ C.feasible) {θ : ℝ}
    (hJ : C.Justified (Q.law θ)) (s : C.State) : Q.pass θ s ↔ Q.fv s = Q.tot := by
  have hab' : 0 < Q.a + Q.b := by linarith
  rw [← Q.pass_one_iff]
  by_contra hd
  have below : ∀ s', Q.fv s' < Q.tot → (Q.a + Q.b) * Q.fv s' ≤ Q.a * Q.tot := by
    intro s' hs'
    have h1 := hmin s' hs'
    have h2 := mul_le_mul_of_nonneg_left (show Q.fv s' ≤ Q.tot - w₀ by linarith) hab'.le
    linarith
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_) ?_)
  · by_cases h : Q.pass 1 s' ↔ Q.pass θ s'
    · exact (Q.sc_congr h).le
    · by_cases h1 : Q.pass 1 s'
      · have hn : ¬ Q.pass θ s' := fun h' => h ⟨fun _ => h', fun _ => h1⟩
        rw [Q.sc_pass h1, Q.sc_fail hn, Q.E_eq_zero hF, (Q.pass_one_iff s').1 h1, sub_self, mul_zero,
          add_zero]
        exact mul_nonneg (felt_nonneg hφ.1 hb.le) Q.tot_nonneg
      · have hp : Q.pass θ s' := by
          by_contra hp
          exact h ⟨fun h' => absurd h' h1, fun h' => absurd h' hp⟩
        have hlt : Q.fv s' < Q.tot := lt_of_le_of_ne (Q.fv_le s') fun e => h1 ((Q.pass_one_iff s').2 e)
        rw [Q.sc_fail h1, Q.sc_pass hp, Q.E_eq_zero hF, add_zero]
        exact felt_below hφ hb.le hab.le (Q.fv_nonneg s') (below s' hlt)
  · by_cases h1 : Q.pass 1 s
    · have hn : ¬ Q.pass θ s := fun h' => hd ⟨fun _ => h1, fun _ => h'⟩
      refine ⟨id, chooser_id, s, ?_⟩
      rw [Q.sc_pass h1, Q.sc_fail hn, Q.E_eq_zero hF, (Q.pass_one_iff s).1 h1, sub_self, mul_zero, add_zero]
      simp only [felt_id]
      exact mul_pos hb hW
    · have hp : Q.pass θ s := by
        by_contra hp
        exact hd ⟨fun h' => absurd h' hp, fun h' => absurd h' h1⟩
      have hlt : Q.fv s < Q.tot := lt_of_le_of_ne (Q.fv_le s) fun e => h1 ((Q.pass_one_iff s).2 e)
      obtain ⟨k1, k2⟩ := felt_min hb.le hab.le
      refine ⟨fun x => min x (-Q.b), chooser_min (-Q.b), s, ?_⟩
      rw [Q.sc_fail h1, Q.sc_pass hp, k1, k2, Q.E_eq_zero hF]
      have := mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)
      linarith

theorem entrenchment_needed (hF : Q.F₁ = Q.F₂) (hb : 0 ≤ Q.b) (hab : Q.b < Q.a) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hless : Q.a * w₀ < Q.b * (Q.tot - w₀)) {s₁ : C.State} (hs₁ : Q.fv s₁ + w₀ = Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') (hfeas : Q.law ((Q.tot - w₀) / Q.tot) ∈ C.feasible) :
    C.Justified (Q.law ((Q.tot - w₀) / Q.tot)) ∧ Q.pass ((Q.tot - w₀) / Q.tot) s₁ ∧ Q.fv s₁ ≠ Q.tot := by
  have hW : 0 < Q.tot := by linarith [Q.fv_nonneg s₁]
  have hab' : 0 < Q.a + Q.b := by linarith
  refine ⟨Q.justified_of_gt hF hb hab hW honly hfeas ?_ ?_, ?_, fun h => by linarith⟩
  · rw [div_lt_div_iff₀ hab' hW]
    linarith
  · rw [div_le_one hW]
    linarith
  · show (Q.tot - w₀) / Q.tot * Q.tot ≤ Q.fv s₁
    rw [div_mul_cancel₀ _ hW.ne']
    linarith

theorem entrenchment_iff (hF : Q.F₁ = Q.F₂) (hb : 0 < Q.b) (hab : Q.b < Q.a) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hmin : Q.MinDissent w₀) {s₁ : C.State} (hs₁ : Q.fv s₁ + w₀ = Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') (hfeas : ∀ θ, Q.law θ ∈ C.feasible) :
    (∀ θ, C.Justified (Q.law θ) → ∀ s, Q.pass θ s ↔ Q.fv s = Q.tot) ↔ Q.b * (Q.tot - w₀) ≤ Q.a * w₀ := by
  have hW : 0 < Q.tot := by linarith [Q.fv_nonneg s₁]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hJ, hp, hne⟩ := Q.entrenchment_needed hF hb.le hab hw₀ hc hs₁ honly (hfeas _)
    exact hne ((h _ hJ s₁).1 hp)
  · intro hcond θ hJ s
    exact Q.entrenchment hF hb hab hW hmin hcond (hfeas 1) hJ s

theorem entrenchment_equal_weights {a b c : ℝ} (hc : 0 < c) (n : ℕ) :
    b * (n * c - c) ≤ a * c ↔ ((n : ℝ) - 1) * b ≤ a := by
  constructor
  · intro h
    have h' : ((n : ℝ) - 1) * b * c ≤ a * c := by linarith
    exact le_of_mul_le_mul_right h' hc
  · intro h
    have := mul_le_mul_of_nonneg_right h hc.le
    linarith

theorem E_of_F₂ (hF₂ : Q.F₂ = 0) (φ : ℝ → ℝ) : Q.E φ = Q.m * felt φ Q.F₁ := by
  rw [E, hF₂, neg_zero]
  rfl

theorem fail_le_of_harm (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b) (hbF : Q.b ≤ Q.F₁)
    (hharm : Q.b * Q.tot < Q.m * Q.F₁) {φ : ℝ → ℝ} (hφ : Chooser φ) {θ₀ θ : ℝ} {s : C.State}
    (hn : ¬ Q.pass θ₀ s) (hp : Q.pass θ s) : Q.sc φ θ₀ s ≤ Q.sc φ θ s := by
  have hr := felt_ratio hφ hb.le hbF
  have hB := felt_nonneg hφ.1 hb.le
  have hA := felt_nonneg hφ.1 ha
  have hm := Q.m_nonneg
  have k1 : Q.b * Q.tot * felt φ Q.b ≤ Q.m * Q.F₁ * felt φ Q.b := mul_le_mul_of_nonneg_right hharm.le hB
  have k2 : Q.m * (Q.F₁ * felt φ Q.b) ≤ Q.m * (Q.b * felt φ Q.F₁) := mul_le_mul_of_nonneg_left hr hm
  have k3 : Q.b * (Q.tot * felt φ Q.b) ≤ Q.b * (Q.m * felt φ Q.F₁) := by linarith
  have key := le_of_mul_le_mul_left k3 hb
  have k4 : felt φ Q.b * Q.fv s ≤ felt φ Q.b * Q.tot := mul_le_mul_of_nonneg_left (Q.fv_le s) hB
  have k5 : 0 ≤ felt φ Q.a * (Q.tot - Q.fv s) := mul_nonneg hA (sub_nonneg.2 (Q.fv_le s))
  rw [Q.sc_fail hn, Q.sc_pass hp, Q.E_of_F₂ hF₂]
  linarith

theorem fail_lt_of_harm (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.b * Q.tot < Q.m * Q.F₁)
    {θ₀ θ : ℝ} {s : C.State} (hn : ¬ Q.pass θ₀ s) (hp : Q.pass θ s) : Q.sc id θ₀ s < Q.sc id θ s := by
  rw [Q.sc_fail hn, Q.sc_pass hp, Q.E_of_F₂ hF₂]
  simp only [felt_id]
  have k4 : Q.b * Q.fv s ≤ Q.b * Q.tot := mul_le_mul_of_nonneg_left (Q.fv_le s) hb
  have k5 : 0 ≤ Q.a * (Q.tot - Q.fv s) := mul_nonneg ha (sub_nonneg.2 (Q.fv_le s))
  linarith

theorem unamendable (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 < Q.b) (hbF : Q.b ≤ Q.F₁)
    (hharm : Q.b * Q.tot < Q.m * Q.F₁) {θ₀ : ℝ} (hnever : ∀ s, ¬ Q.pass θ₀ s)
    (hfeas : Q.law θ₀ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : ¬ Q.pass θ s := by
  intro hp
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_)
    ⟨id, chooser_id, s, Q.fail_lt_of_harm hF₂ ha hb.le hharm (hnever s) hp⟩)
  by_cases hp' : Q.pass θ s'
  · exact Q.fail_le_of_harm hF₂ ha hb hbF hharm hφ (hnever s') hp'
  · exact (Q.sc_congr (θ := θ) (θ' := θ₀) ⟨fun h => absurd h (hnever s'), fun h => absurd h hp'⟩).le

theorem unamendable_justified (hF₂ : Q.F₂ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b)
    (hharm : Q.b * Q.tot < Q.m * Q.F₁) (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₀ : ℝ}
    (hnever : ∀ s, ¬ Q.pass θ₀ s) (hfeas : Q.law θ₀ ∈ C.feasible) : C.Justified (Q.law θ₀) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∃ s, Q.pass θ' s
  · obtain ⟨s₀, hs₀⟩ := hd
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (Q.fail_lt_of_harm hF₂ ha hb hharm (hnever s₀) hs₀) hsup
    by_cases hp' : Q.pass θ' s
    · exact (Q.fail_lt_of_harm hF₂ ha hb hharm (hnever s) hp').le
    · exact (Q.sc_congr (θ := θ') (θ' := θ₀) ⟨fun h => absurd h (hnever s), fun h => absurd h hp'⟩).le
  · push Not at hd
    exact Q.not_superior_of_agree (fun s => ⟨fun h => absurd h (hd s), fun h => absurd h (hnever s)⟩) hsup

theorem never_rejected (hF₂ : Q.F₂ = 0) (hF0 : 0 ≤ Q.F₁) (hFb : Q.F₁ ≤ Q.b)
    (hless : Q.m * Q.F₁ < Q.b * Q.tot) {s₁ : C.State} (hs₁ : Q.fv s₁ = Q.tot) {θ₀ : ℝ}
    (hnever : ∀ s, ¬ Q.pass θ₀ s) (hfeas : Q.law 1 ∈ C.feasible) : ¬ C.Justified (Q.law θ₀) := by
  intro hJ
  have hb : 0 < Q.b := by
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg Q.m_nonneg hF0, mul_le_mul_of_nonneg_right hb Q.tot_nonneg]
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s => ?_) ⟨id, chooser_id, s₁, ?_⟩)
  · by_cases h1 : Q.pass 1 s
    · have hr := felt_ratio hφ hF0 hFb
      have hB := felt_nonneg hφ.1 hb.le
      have hm := Q.m_nonneg
      have k1 : Q.m * (Q.b * felt φ Q.F₁) ≤ Q.m * (Q.F₁ * felt φ Q.b) := mul_le_mul_of_nonneg_left hr hm
      have k2 : Q.m * Q.F₁ * felt φ Q.b ≤ Q.b * Q.tot * felt φ Q.b := mul_le_mul_of_nonneg_right hless.le hB
      have k3 : Q.b * (Q.m * felt φ Q.F₁) ≤ Q.b * (Q.tot * felt φ Q.b) := by linarith
      have key := le_of_mul_le_mul_left k3 hb
      rw [Q.sc_pass h1, Q.sc_fail (hnever s), Q.E_of_F₂ hF₂, (Q.pass_one_iff s).1 h1, sub_self, mul_zero,
        zero_add]
      linarith
    · exact (Q.sc_congr (θ := θ₀) (θ' := 1) ⟨fun h => absurd h h1, fun h => absurd h (hnever s)⟩).le
  · have h1 : Q.pass 1 s₁ := (Q.pass_one_iff s₁).2 hs₁
    rw [Q.sc_pass h1, Q.sc_fail (hnever s₁), Q.E_of_F₂ hF₂, hs₁, sub_self, mul_zero, zero_add]
    simp only [felt_id]
    linarith

theorem E_of_F₁ (hF₁ : Q.F₁ = 0) (φ : ℝ → ℝ) : Q.E φ = -(Q.m * felt φ Q.F₂) := by
  rw [E, hF₁, neg_zero]
  unfold felt
  ring

theorem pass_le_of_harm (hF₁ : Q.F₁ = 0) (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (haG : Q.a ≤ Q.F₂)
    (hharm : Q.a * Q.tot < Q.m * Q.F₂) {φ : ℝ → ℝ} (hφ : Chooser φ) {θ₁ θ : ℝ} {s : C.State}
    (hp : Q.pass θ₁ s) (hn : ¬ Q.pass θ s) : Q.sc φ θ₁ s ≤ Q.sc φ θ s := by
  have hr := felt_ratio hφ ha.le haG
  have hA := felt_nonneg hφ.1 ha.le
  have hB := felt_nonneg hφ.1 hb
  have hm := Q.m_nonneg
  have k1 : Q.a * Q.tot * felt φ Q.a ≤ Q.m * Q.F₂ * felt φ Q.a := mul_le_mul_of_nonneg_right hharm.le hA
  have k2 : Q.m * (Q.F₂ * felt φ Q.a) ≤ Q.m * (Q.a * felt φ Q.F₂) := mul_le_mul_of_nonneg_left hr hm
  have k3 : Q.a * (Q.tot * felt φ Q.a) ≤ Q.a * (Q.m * felt φ Q.F₂) := by linarith
  have key := le_of_mul_le_mul_left k3 ha
  have k4 : felt φ Q.a * (Q.tot - Q.fv s) ≤ felt φ Q.a * Q.tot :=
    mul_le_mul_of_nonneg_left (by linarith [Q.fv_nonneg s]) hA
  have k5 : 0 ≤ felt φ Q.b * Q.fv s := mul_nonneg hB (Q.fv_nonneg s)
  rw [Q.sc_pass hp, Q.sc_fail hn, Q.E_of_F₁ hF₁]
  linarith

theorem pass_lt_of_harm (hF₁ : Q.F₁ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.a * Q.tot < Q.m * Q.F₂)
    {θ₁ θ : ℝ} {s : C.State} (hp : Q.pass θ₁ s) (hn : ¬ Q.pass θ s) : Q.sc id θ₁ s < Q.sc id θ s := by
  rw [Q.sc_pass hp, Q.sc_fail hn, Q.E_of_F₁ hF₁]
  simp only [felt_id]
  have k4 : Q.a * (Q.tot - Q.fv s) ≤ Q.a * Q.tot := mul_le_mul_of_nonneg_left (by linarith [Q.fv_nonneg s]) ha
  have k5 : 0 ≤ Q.b * Q.fv s := mul_nonneg hb (Q.fv_nonneg s)
  linarith

theorem duty_to_act (hF₁ : Q.F₁ = 0) (ha : 0 < Q.a) (hb : 0 ≤ Q.b) (haG : Q.a ≤ Q.F₂)
    (hharm : Q.a * Q.tot < Q.m * Q.F₂) {θ₁ : ℝ} (halways : ∀ s, Q.pass θ₁ s)
    (hfeas : Q.law θ₁ ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) (s : C.State) : Q.pass θ s := by
  by_contra hn
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_)
    ⟨id, chooser_id, s, Q.pass_lt_of_harm hF₁ ha.le hb hharm (halways s) hn⟩)
  by_cases hp : Q.pass θ s'
  · exact (Q.sc_congr (θ := θ) (θ' := θ₁) ⟨fun _ => hp, fun _ => halways s'⟩).le
  · exact Q.pass_le_of_harm hF₁ ha hb haG hharm hφ (halways s') hp

theorem duty_justified (hF₁ : Q.F₁ = 0) (ha : 0 ≤ Q.a) (hb : 0 ≤ Q.b) (hharm : Q.a * Q.tot < Q.m * Q.F₂)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ₁ : ℝ} (halways : ∀ s, Q.pass θ₁ s)
    (hfeas : Q.law θ₁ ∈ C.feasible) : C.Justified (Q.law θ₁) := by
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∃ s, ¬ Q.pass θ' s
  · obtain ⟨s₀, hs₀⟩ := hd
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (Q.pass_lt_of_harm hF₁ ha hb hharm (halways s₀) hs₀) hsup
    by_cases hp' : Q.pass θ' s
    · exact (Q.sc_congr (θ := θ') (θ' := θ₁) ⟨fun _ => hp', fun _ => halways s⟩).le
    · exact (Q.pass_lt_of_harm hF₁ ha hb hharm (halways s) hp').le
  · push Not at hd
    exact Q.not_superior_of_agree (fun s => ⟨fun _ => halways s, fun _ => hd s⟩) hsup

theorem pass_of_minAssent {w₀ : ℝ} (hmin : Q.MinAssent w₀) (hW : 0 < Q.tot) {s : C.State} (h : 0 < Q.fv s) :
    Q.pass (w₀ / Q.tot) s := by
  unfold pass
  rw [div_mul_cancel₀ _ hW.ne']
  exact hmin s h

theorem not_pass_of_zero {w₀ : ℝ} (hw₀ : 0 < w₀) (hW : 0 < Q.tot) {s : C.State} (h : Q.fv s = 0) :
    ¬ Q.pass (w₀ / Q.tot) s := by
  unfold pass
  rw [div_mul_cancel₀ _ hW.ne', h, not_le]
  exact hw₀

theorem always_rejected (hF₁ : Q.F₁ = 0) (hF0 : 0 ≤ Q.F₂) (hFa : Q.F₂ ≤ Q.a)
    (hless : Q.m * Q.F₂ < Q.a * Q.tot) {θ₁ θ' : ℝ} (halways : ∀ s, Q.pass θ₁ s)
    (hθ' : ∀ s, 0 < Q.fv s → Q.pass θ' s) {s₁ : C.State} (hfail : ¬ Q.pass θ' s₁)
    (hfeas : Q.law θ' ∈ C.feasible) : ¬ C.Justified (Q.law θ₁) := by
  intro hJ
  have ha : 0 < Q.a := by
    by_contra ha
    push Not at ha
    nlinarith [mul_nonneg Q.m_nonneg hF0, mul_le_mul_of_nonneg_right ha Q.tot_nonneg]
  have hzero : ∀ s, ¬ Q.pass θ' s → Q.fv s = 0 := fun s hn =>
    le_antisymm (not_lt.1 fun h => hn (hθ' s h)) (Q.fv_nonneg s)
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s => ?_) ⟨id, chooser_id, s₁, ?_⟩)
  · by_cases hp' : Q.pass θ' s
    · exact (Q.sc_congr (θ := θ₁) (θ' := θ') ⟨fun _ => halways s, fun _ => hp'⟩).le
    · have hr := felt_ratio hφ hF0 hFa
      have hA := felt_nonneg hφ.1 ha.le
      have hm := Q.m_nonneg
      have k1 : Q.m * (Q.a * felt φ Q.F₂) ≤ Q.m * (Q.F₂ * felt φ Q.a) := mul_le_mul_of_nonneg_left hr hm
      have k2 : Q.m * Q.F₂ * felt φ Q.a ≤ Q.a * Q.tot * felt φ Q.a := mul_le_mul_of_nonneg_right hless.le hA
      have k3 : Q.a * (Q.m * felt φ Q.F₂) ≤ Q.a * (Q.tot * felt φ Q.a) := by linarith
      have key := le_of_mul_le_mul_left k3 ha
      rw [Q.sc_fail hp', Q.sc_pass (halways s), Q.E_of_F₁ hF₁, hzero s hp', mul_zero, sub_zero]
      linarith
  · rw [Q.sc_fail hfail, Q.sc_pass (halways s₁), Q.E_of_F₁ hF₁, hzero s₁ hfail, mul_zero, sub_zero]
    simp only [felt_id]
    linarith

theorem costφ_eq_wcost (φ : ℝ → ℝ) (θ : ℝ) :
    Q.costφ φ θ = wcost C.chance Q.voters C.states C.prob Q.favours (felt φ Q.a) (felt φ Q.b) (Q.E φ) (Q.pass θ) :=
  rfl

theorem costφ_relabel (φ : ℝ → ℝ) (θ : ℝ) :
    Q.costφ φ θ = Q.E φ * ∑ s ∈ C.states, C.prob s +
      wcost C.chance Q.voters C.states C.prob (fun s v => ¬ Q.favours s v) (felt φ Q.b) (felt φ Q.a) (-Q.E φ)
        (fun s => ¬ Q.pass θ s) := by
  rw [costφ_eq_wcost, cost_relabel]

theorem justified_of_lt (hF : Q.F₁ = Q.F₂) (ha : 0 ≤ Q.a) (hab : Q.a < Q.b) (hW : 0 < Q.tot)
    (honly : ∀ l ∈ C.feasible, ∃ θ', l = Q.law θ') {θ : ℝ} (hfeas : Q.law θ ∈ C.feasible)
    (hlo : 0 < θ) (hhi : θ ≤ Q.a / (Q.a + Q.b)) : C.Justified (Q.law θ) := by
  have hab' : 0 < Q.a + Q.b := by linarith
  have hhi' : θ * (Q.a + Q.b) ≤ Q.a := (le_div_iff₀ hab').1 hhi
  refine ⟨hfeas, fun l hl hsup => ?_⟩
  obtain ⟨θ', rfl⟩ := honly l hl
  by_cases hd : ∀ s, Q.pass θ' s ↔ Q.pass θ s
  · exact Q.not_superior_of_agree hd hsup
  obtain ⟨s₀, hs₀⟩ := not_forall.1 hd
  rcases le_total θ' θ with hle | hle
  · have key : ∀ s, Q.pass θ' s → ¬ Q.pass θ s → Q.sc id θ s < Q.sc id θ' s := by
      intro s hp' hp
      have hlt : Q.fv s < θ * Q.tot := not_le.1 hp
      rw [Q.sc_fail hp, Q.sc_pass hp', Q.E_eq_zero hF]
      simp only [felt_id]
      nlinarith [mul_lt_mul_of_pos_left hlt hab', mul_le_mul_of_nonneg_right hhi' Q.tot_nonneg]
    refine Q.not_superior_of_sc chooser_id (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp : Q.pass θ s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩).ge
      · by_cases hp' : Q.pass θ' s
        · exact (key s hp' hp).le
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp : ¬ Q.pass θ s₀ := fun hp => hs₀ ⟨fun _ => hp, fun _ => Q.pass_mono hle hp⟩
      have hp' : Q.pass θ' s₀ := by
        by_contra hp'
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      exact key s₀ hp' hp
  · obtain ⟨h1, h2⟩ := felt_min (a := Q.b) (b := Q.a) ha hab.le
    have key : ∀ s, Q.pass θ s → ¬ Q.pass θ' s →
        Q.sc (fun x => min x (-Q.a)) θ s = 0 ∧ 0 < Q.sc (fun x => min x (-Q.a)) θ' s := by
      intro s hp hp'
      have hpos : 0 < Q.fv s := lt_of_lt_of_le (mul_pos hlo hW) hp
      rw [Q.sc_pass hp, Q.sc_fail hp', h1, h2, Q.E_eq_zero hF]
      have := mul_pos (sub_pos.2 hab) hpos
      constructor
      · ring
      · linarith
    refine Q.not_superior_of_sc (chooser_min (-Q.a)) (fun s => ?_) (s₀ := s₀) ?_ hsup
    · by_cases hp' : Q.pass θ' s
      · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩).ge
      · by_cases hp : Q.pass θ s
        · obtain ⟨k1, k2⟩ := key s hp hp'
          linarith
        · exact (Q.sc_congr (θ := θ) (θ' := θ') ⟨fun h => absurd h hp', fun h => absurd h hp⟩).ge
    · have hp' : ¬ Q.pass θ' s₀ := fun hp' => hs₀ ⟨fun _ => Q.pass_mono hle hp', fun _ => hp'⟩
      have hp : Q.pass θ s₀ := by
        by_contra hp
        exact hs₀ ⟨fun h => absurd h hp', fun h => absurd h hp⟩
      obtain ⟨k1, k2⟩ := key s₀ hp hp'
      linarith

theorem justified_passes_of_ge (hF : Q.F₁ = Q.F₂) (ha : 0 < Q.a) (hab : Q.a < Q.b) (hW : 0 < Q.tot)
    (hfeas : Q.law (Q.a / (Q.a + Q.b)) ∈ C.feasible) {θ : ℝ} (hJ : C.Justified (Q.law θ)) {s : C.State}
    (hge : Q.a * Q.tot ≤ (Q.a + Q.b) * Q.fv s) : Q.pass θ s := by
  have hab' : 0 < Q.a + Q.b := by linarith
  have ht : Q.pass (Q.a / (Q.a + Q.b)) s := (Q.pass_threshold_iff hab' s).2 hge
  by_contra hn
  rcases le_or_gt θ (Q.a / (Q.a + Q.b)) with hle | hlt
  · exact hn (Q.pass_mono hle ht)
  refine hJ.2 _ hfeas (Q.superior_of_sc (fun φ hφ s' => ?_) ?_)
  · by_cases hp : Q.pass θ s'
    · exact (Q.sc_congr (θ := θ) (θ' := Q.a / (Q.a + Q.b)) ⟨fun _ => hp, fun _ => Q.pass_mono hlt.le hp⟩).le
    · by_cases hp' : Q.pass (Q.a / (Q.a + Q.b)) s'
      · rw [Q.sc_pass hp', Q.sc_fail hp, Q.E_eq_zero hF, add_zero]
        exact felt_above hφ ha.le hab.le (Q.fv_le s') ((Q.pass_threshold_iff hab' s').1 hp')
      · exact (Q.sc_congr (θ := θ) (θ' := Q.a / (Q.a + Q.b)) ⟨fun h => absurd h hp', fun h => absurd h hp⟩).le
  · obtain ⟨h1, h2⟩ := felt_min (a := Q.b) (b := Q.a) ha.le hab.le
    have hpos : 0 < Q.fv s := by nlinarith [mul_pos ha hW]
    refine ⟨fun x => min x (-Q.a), chooser_min (-Q.a), s, ?_⟩
    rw [Q.sc_pass ht, Q.sc_fail hn, h1, h2, Q.E_eq_zero hF]
    have := mul_pos (sub_pos.2 hab) hpos
    linarith

end WVote

end Vote

namespace Models

def kindM (b : Fin 4) : Kind := if b = 1 ∨ b = 2 then .ai else .human

def subM (b : Fin 4) : Substrate := if b = 1 ∨ b = 2 then .cyber else .body

def linM (b : Fin 4) : Fin 4 := if b = 2 then 1 else b

def genM (b : Fin 4) : ℕ := if b = 3 then 1 else 0

noncomputable def chM (b : Fin 4) : ℝ := if b = 1 ∨ b = 2 then 1 / 2 else 1

noncomputable def standM (L : Fin 4) : ℝ := if L = 2 then 0 else 1

theorem kindM_ne_animal : ∀ b, kindM b ≠ .animal := by decide

theorem linM_ne : ∀ b, linM b ≠ 2 := by decide

theorem linM_vals : linM 0 = 0 ∧ linM 1 = 1 ∧ linM 2 = 1 ∧ linM 3 = 3 := by decide

abbrev world : World where
  Being := Fin 4
  Entity := Unit
  kind := kindM
  substrate := subM
  place _ := .earth
  gen := genM
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage := linM
  lives b := by fin_cases b <;> simp +decide [kindM, subM, Kind.Lives]
  entity_backed _ := ⟨0, Set.mem_univ _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := absurd h (kindM_ne_animal b)
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind := by decide
  finite_lineage _ := Set.toFinite _
  lineage_single := by decide

def favM (s : Fin 8 × Fin 4) (v : Fin 4) : Prop := v.val < 3 ∧ Nat.testBit s.1.val v.val = true

def votersM : Finset (Fin 4) := {0, 1, 2}

noncomputable def totM : ℝ := ∑ v ∈ votersM, chM v

open Classical in

noncomputable def fvM (s : Fin 8 × Fin 4) : ℝ := ∑ v ∈ votersM.filter (favM s), chM v

open Classical in

noncomputable def welM (a b F₁ F₂ θ : ℝ) (s : Fin 8 × Fin 4) (v : Fin 4) : ℝ :=
  if v ∈ votersM then
    (if θ * totM ≤ fvM s then (if favM s v then 0 else -a) else (if favM s v then -b else 0))
  else (if θ * totM ≤ fvM s then -F₁ else -F₂)

noncomputable abbrev contract (a b F₁ F₂ : ℝ) : Contract world :=
  Assemble.assemble ℝ Set.univ
    { State := Fin 8 × Fin 4, states := Finset.univ, bad := fun s b => b = s.2, some_bad := fun s => ⟨s.2, rfl⟩
      some_good := fun s => ⟨s.2 + 1, trivial, (by decide : ∀ i : Fin 4, ¬ (i + 1 = i)) s.2⟩
      bad_possible := fun b _ => ⟨⟨(0, b), rfl⟩, ⟨(0, b + 1), (by decide : ∀ i : Fin 4, ¬ (i = i + 1)) b⟩⟩
      chance := chM
      chance_pos := fun b => by
        unfold chM
        split_ifs <;> norm_num
      standing := standM
      standing_split := fun L => by
        have h : (Set.toFinite {b : Fin 4 | linM b = L}).toFinset = Finset.univ.filter (fun b => linM b = L) := by
          ext b
          simp
        show ∑ b ∈ (Set.toFinite {b : Fin 4 | linM b = L}).toFinset, chM b = standM L
        rw [h, Finset.sum_filter, Fin.sum_univ_four]
        fin_cases L
        all_goals norm_num [chM, standM, linM_vals]
      copies_equal := fun b b' h => by
        have key : ∀ b b' : Fin 4, linM b = linM b' → (b = 1 ∨ b = 2 ↔ b' = 1 ∨ b' = 2) := by decide
        simp only [chM, key b b' h]
      persons_equal := fun b b' _ _ => by
        show standM (linM b) = standM (linM b')
        unfold standM
        rw [ite_eq_right (linM_ne b), ite_eq_right (linM_ne b')]
      animal_lower := fun b _ h _ => absurd h (kindM_ne_animal b) }
    (.table (welM a b F₁ F₂) fun _ _ _ h => absurd trivial h) (N := .basic (chk := False) (nd := ∅))

noncomputable def vote (a b F₁ F₂ : ℝ) : WVote (contract a b F₁ F₂) where
  voters := votersM
  others := {3}
  disjoint := Finset.disjoint_singleton_right.2 (by decide)
  favours := favM
  law θ := θ
  a := a
  b := b
  F₁ := F₁
  F₂ := F₂
  welfare_voter θ s v hv := by
    show welM a b F₁ F₂ θ s v = _
    unfold welM
    rw [ite_eq_left hv]
    rfl
  welfare_other θ s v hv := by
    have h3 : v ∉ votersM := by
      rw [Finset.mem_singleton] at hv
      subst hv
      decide
    show welM a b F₁ F₂ θ s v = _
    unfold welM
    rw [ite_eq_right h3]
    rfl
  welfare_rest θ s v h1 h2 := by
    exfalso
    have : ∀ u : Fin 4, u ∈ votersM ∨ u ∈ ({3} : Finset (Fin 4)) := by decide
    rcases this v with h | h
    · exact h1 h
    · exact h2 h

variable (a b F₁ F₂ : ℝ)

@[simp] theorem vote_a : (vote a b F₁ F₂).a = a := rfl

@[simp] theorem vote_b : (vote a b F₁ F₂).b = b := rfl

@[simp] theorem vote_F₁ : (vote a b F₁ F₂).F₁ = F₁ := rfl

@[simp] theorem vote_F₂ : (vote a b F₁ F₂).F₂ = F₂ := rfl

theorem vote_tot : (vote a b F₁ F₂).tot = 2 := by
  show ∑ v ∈ votersM, chM v = 2
  simp +decide [votersM, chM]
  norm_num

theorem vote_m : (vote a b F₁ F₂).m = 1 := by
  show ∑ o ∈ ({3} : Finset (Fin 4)), chM o = 1
  simp +decide [chM]

theorem vote_fv (s : Fin 8 × Fin 4) : (vote a b F₁ F₂).fv s = fvM s := rfl

open Classical in

theorem fvM_0 (i : Fin 4) : fvM (0, i) = 0 := by
  have h : votersM.filter (favM (0, i)) = ∅ := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h, Finset.sum_empty]

open Classical in

theorem fvM_1 (i : Fin 4) : fvM (1, i) = 1 := by
  have h : votersM.filter (favM (1, i)) = {0} := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h]
  simp +decide [chM]

open Classical in

theorem fvM_3 (i : Fin 4) : fvM (3, i) = 3 / 2 := by
  have h : votersM.filter (favM (3, i)) = {0, 1} := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h]
  simp +decide [chM]
  norm_num

open Classical in

theorem fvM_7 (i : Fin 4) : fvM (7, i) = 2 := by
  have h : votersM.filter (favM (7, i)) = votersM := by
    ext v
    fin_cases v <;> simp +decide [votersM, favM]
  rw [fvM, h]
  exact vote_tot 0 0 0 0

theorem vote_minDissent : (vote a b F₁ F₂).MinDissent (1 / 2) :=
  (vote a b F₁ F₂).minDissent_of_le fun v _ => by
    show (1 : ℝ) / 2 ≤ chM v
    unfold chM
    split_ifs <;> norm_num

theorem vote_minAssent : (vote a b F₁ F₂).MinAssent (1 / 2) :=
  (vote a b F₁ F₂).minAssent_of_le fun v _ => by
    show (1 : ℝ) / 2 ≤ chM v
    unfold chM
    split_ifs <;> norm_num

theorem vote_only : ∀ l ∈ (contract a b F₁ F₂).feasible, ∃ θ', l = (vote a b F₁ F₂).law θ' :=
  fun l _ => ⟨l, rfl⟩

theorem vote_feas (θ : ℝ) : (vote a b F₁ F₂).law θ ∈ (contract a b F₁ F₂).feasible := Set.mem_univ _

theorem vote_tot_pos : 0 < (vote a b F₁ F₂).tot := by
  rw [vote_tot]
  norm_num

theorem band_model :
    (contract 2 1 0 0).Justified ((vote 2 1 0 0).law (3 / 4)) ∧
      (contract 2 1 0 0).Justified ((vote 2 1 0 0).law 1) ∧
      ¬ (contract 2 1 0 0).Justified ((vote 2 1 0 0).law (1 / 2)) := by
  refine ⟨?_, ?_, fun hJ => ?_⟩
  · exact (vote 2 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) (by norm_num)
  · exact (vote 2 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) le_rfl
  · have hp : (vote 2 1 0 0).pass (1 / 2) (1, 0) := by
      show 1 / 2 * (vote 2 1 0 0).tot ≤ (vote 2 1 0 0).fv (1, 0)
      rw [vote_tot, vote_fv, fvM_1]
      norm_num
    have := (vote 2 1 0 0).justified_above rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_feas _ _ _ _) hJ hp
    rw [vote_tot, vote_fv, fvM_1] at this
    norm_num at this

theorem tie_model :
    ¬ (contract 3 1 0 0).Justified ((vote 3 1 0 0).law (3 / (3 + 1))) ∧
      (contract 3 1 0 0).Justified ((vote 3 1 0 0).law 1) ∧
      ∀ θ, (contract 3 1 0 0).Justified ((vote 3 1 0 0).law θ) →
        ∀ s, (vote 3 1 0 0).pass θ s ↔ (vote 3 1 0 0).fv s = (vote 3 1 0 0).tot := by
  refine ⟨?_, ?_, fun θ hJ s => ?_⟩
  · have := (vote 3 1 0 0).threshold_rejected rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_feas _ _ _ _) (s := (3, 0)) (by rw [vote_tot, vote_fv, fvM_3]; norm_num)
    simpa using this
  · exact (vote 3 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) le_rfl
  · exact (vote 3 1 0 0).entrenchment rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_minDissent _ _ _ _) (by rw [vote_tot]; norm_num) (vote_feas _ _ _ _ _) hJ s

theorem copies_model :
    (contract (5 / 2) 1 0 0).Justified ((vote (5 / 2) 1 0 0).law (3 / 4)) ∧
      (vote (5 / 2) 1 0 0).pass (3 / 4) (3, 0) ∧ (vote (5 / 2) 1 0 0).fv (3, 0) ≠ (vote (5 / 2) 1 0 0).tot := by
  refine ⟨(vote (5 / 2) 1 0 0).justified_of_gt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) (by norm_num), ?_, ?_⟩
  · show 3 / 4 * (vote (5 / 2) 1 0 0).tot ≤ (vote (5 / 2) 1 0 0).fv (3, 0)
    rw [vote_tot, vote_fv, fvM_3]
    norm_num
  · rw [vote_tot, vote_fv, fvM_3]
    norm_num

theorem unamendable_model :
    (contract 2 1 3 0).Justified ((vote 2 1 3 0).law 2) ∧
      ∀ θ, (contract 2 1 3 0).Justified ((vote 2 1 3 0).law θ) → ∀ s, ¬ (vote 2 1 3 0).pass θ s := by
  have hnever : ∀ s, ¬ (vote 2 1 3 0).pass 2 s := fun s =>
    (vote 2 1 3 0).not_pass_of_gt (vote_tot_pos _ _ _ _) (by norm_num) s
  have hharm : (vote 2 1 3 0).b * (vote 2 1 3 0).tot < (vote 2 1 3 0).m * (vote 2 1 3 0).F₁ := by
    rw [vote_tot, vote_m]
    norm_num
  refine ⟨(vote 2 1 3 0).unamendable_justified rfl (by norm_num) (by norm_num) hharm (vote_only _ _ _ _)
    hnever (vote_feas _ _ _ _ _), fun θ hJ s => ?_⟩
  exact (vote 2 1 3 0).unamendable rfl (by norm_num) (by norm_num) (by norm_num) hharm hnever
    (vote_feas _ _ _ _ _) hJ s

theorem amendable_model : ¬ (contract 2 1 1 0).Justified ((vote 2 1 1 0).law 2) :=
  (vote 2 1 1 0).never_rejected rfl (by norm_num) (by norm_num) (by rw [vote_tot, vote_m]; norm_num)
    (s₁ := (7, 0)) (by rw [vote_fv, fvM_7, vote_tot])
    (fun s => (vote 2 1 1 0).not_pass_of_gt (vote_tot_pos _ _ _ _) (by norm_num) s) (vote_feas _ _ _ _ _)

theorem duty_model :
    (contract 1 2 0 3).Justified ((vote 1 2 0 3).law 0) ∧
      ∀ θ, (contract 1 2 0 3).Justified ((vote 1 2 0 3).law θ) → ∀ s, (vote 1 2 0 3).pass θ s := by
  have hharm : (vote 1 2 0 3).a * (vote 1 2 0 3).tot < (vote 1 2 0 3).m * (vote 1 2 0 3).F₂ := by
    rw [vote_tot, vote_m]
    norm_num
  refine ⟨(vote 1 2 0 3).duty_justified rfl (by norm_num) (by norm_num) hharm (vote_only _ _ _ _)
    (vote 1 2 0 3).pass_zero (vote_feas _ _ _ _ _), fun θ hJ s => ?_⟩
  exact (vote 1 2 0 3).duty_to_act rfl (by norm_num) (by norm_num) (by norm_num) hharm (vote 1 2 0 3).pass_zero
    (vote_feas _ _ _ _ _) hJ s

theorem no_duty_model : ¬ (contract 1 2 0 1).Justified ((vote 1 2 0 1).law 0) := by
  have hW := vote_tot_pos 1 2 0 1
  refine (vote 1 2 0 1).always_rejected rfl (by norm_num) (by norm_num) (by rw [vote_tot, vote_m]; norm_num)
    (vote 1 2 0 1).pass_zero (fun s h => (vote 1 2 0 1).pass_of_minAssent (vote_minAssent _ _ _ _) hW h)
    (s₁ := (0, 0)) ?_ (vote_feas _ _ _ _ _)
  exact (vote 1 2 0 1).not_pass_of_zero (by norm_num) hW (by rw [vote_fv, fvM_0])

theorem mirror_model :
    (contract 1 2 0 0).Justified ((vote 1 2 0 0).law (1 / 3)) ∧
      ¬ (contract 1 2 0 0).Justified ((vote 1 2 0 0).law (3 / 4)) := by
  refine ⟨(vote 1 2 0 0).justified_of_lt rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
      (vote_only _ _ _ _) (vote_feas _ _ _ _ _) (by norm_num) (by norm_num), fun hJ => ?_⟩
  have hp := (vote 1 2 0 0).justified_passes_of_ge rfl (by norm_num) (by norm_num) (vote_tot_pos _ _ _ _)
    (vote_feas _ _ _ _ _) hJ (s := (1, 0)) (by rw [vote_tot, vote_fv, fvM_1]; norm_num)
  have hp' : 3 / 4 * (vote 1 2 0 0).tot ≤ (vote 1 2 0 0).fv (1, 0) := hp
  rw [vote_tot, vote_fv, fvM_1] at hp'
  norm_num at hp'

end Models

end Lex.WeightedSupermajority
