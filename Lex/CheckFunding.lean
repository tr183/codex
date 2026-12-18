import Lex.IntlDecisionOrder
import Lex.QuorumOperators

namespace Lex.CheckFunding

open Contract MinCascade

section Pairs

theorem sum_le_of_pairs {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} (hφ : Chooser φ) (w w' : ι → ℝ)
    (hsum : ∑ i, w i ≤ ∑ i, w' i)
    (hpair : ∀ i j, w i < w' i → w' j < w j → w i ≤ w' j ∧ w' i ≤ w j) :
    ∑ i, φ (w i) ≤ ∑ i, φ (w' i) := by
  have e : ∀ i, w i + max (w' i - w i) 0 - max (w i - w' i) 0 = w' i := by
    intro i
    rcases le_total (w' i) (w i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have key := Checks.transfer Finset.univ hφ (fun _ => (1 : ℝ)) w (fun i => max (w' i - w i) 0)
    (fun i => max (w i - w' i) 0) (fun _ _ => zero_le_one) (fun i _ => le_max_right _ _)
    (fun i _ => le_max_right _ _) ?_ ?_
  · have e' : ∀ i, φ (w i + max (w' i - w i) 0 - max (w i - w' i) 0) = φ (w' i) := fun i => by rw [e i]
    simp only [one_mul, e'] at key
    exact key
  · have d : ∀ i, (1 : ℝ) * max (w i - w' i) 0 = 1 * max (w' i - w i) 0 - (w' i - w i) := by
      intro i
      rcases le_total (w' i) (w i) with h | h
      · rw [max_eq_right (by linarith : w' i - w i ≤ 0), max_eq_left (by linarith : 0 ≤ w i - w' i)]; ring
      · rw [max_eq_left (by linarith : 0 ≤ w' i - w i), max_eq_right (by linarith : w i - w' i ≤ 0)]; ring
    rw [Finset.sum_congr rfl (fun i _ => d i), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  · intro i _ j _ hg hd
    have hi : w i < w' i := by
      by_contra h
      rw [max_eq_right (by linarith [not_lt.1 h])] at hg
      exact lt_irrefl _ hg
    have hj : w' j < w j := by
      by_contra h
      rw [max_eq_right (by linarith [not_lt.1 h])] at hd
      exact lt_irrefl _ hd
    obtain ⟨h1, h2⟩ := hpair i j hi hj
    rw [max_eq_right (by linarith : w' j - w j ≤ 0), max_eq_left (by linarith : 0 ≤ w' i - w i),
      max_eq_left (by linarith : 0 ≤ w j - w' j)]
    exact ⟨by linarith, by linarith⟩

theorem pairs_of_bounds {ι : Type*} {w w' : ι → ℝ} (a b : ℝ)
    (hg : ∀ i, w i < w' i → w i ≤ a ∧ w' i ≤ b) (hl : ∀ j, w' j < w j → a ≤ w' j ∧ b ≤ w j) :
    ∀ i j, w i < w' i → w' j < w j → w i ≤ w' j ∧ w' i ≤ w j :=
  fun i j hi hj => ⟨(hg i hi).1.trans (hl j hj).1, (hg i hi).2.trans (hl j hj).2⟩

theorem undom_eq_singleton {α : Type*} (Ps : List (α → Prop)) (S : Set α) (a : α) (ha : a ∈ S)
    (hall : ∀ P ∈ Ps, P a) (hfail : ∀ b ∈ S, b ≠ a → ∃ P ∈ Ps, ¬ P b) : undom Ps S = {a} := by
  ext b
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hb, hnd⟩
    by_contra hne
    obtain ⟨P, hP, hPb⟩ := hfail b hb hne
    exact hnd a ha ⟨fun Q hQ _ => hall Q hQ, P, hP, hall P hP, hPb⟩
  · rintro rfl
    exact ⟨ha, fun c _ ⟨_, P, hP, _, hn⟩ => hn (hall P hP)⟩

theorem undom_singleton {α : Type*} (Ps : List (α → Prop)) (a : α) : undom Ps {a} = {a} := by
  ext b
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, fun c hc => ?_⟩
    rw [Set.mem_singleton_iff.1 hc]
    exact fun ⟨_, P, _, h1, h2⟩ => h2 h1

end Pairs

section General

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem spares_of_worth (R : ChecksOrder.EventRemedy C l l') (hw : R.Worth) : ∃ s b, 0 < R.prevented s b := by
  by_contra hn
  have h : ∀ s b, R.prevented s b ≤ 0 := fun s b => not_lt.1 fun hp => hn ⟨s, b, hp⟩
  have hg : R.gain ≤ 0 := Finset.sum_nonpos fun s _ => Finset.sum_nonpos fun b _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (C.prob_pos s).le (C.chance_pos b).le) (h s b)
  have hb : 0 ≤ R.burden := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (C.prob_pos s).le (C.chance_pos b).le) (R.cost_nonneg s b)
  unfold ChecksOrder.EventRemedy.Worth at hw
  linarith

theorem floor_of_progressive (R : ChecksOrder.EventRemedy C l l') (hp : R.Progressive)
    (hs : ∃ s b, 0 < R.prevented s b) {t : ℝ} (hf : Floor C t l) : Floor C t l' := by
  obtain ⟨s₀, b₀, h₀⟩ := hs
  intro s b
  rcases (R.cost_nonneg s b).eq_or_lt with h | h
  · rw [R.welfare_eq', ← h]
    linarith [hf s b, R.prevented_nonneg s b]
  · exact (hf s₀ b₀).trans (hp s₀ b₀ s b h₀ h).1

theorem unchecked_not_justified (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible) (hp : R.Progressive)
    (hw : R.Worth) : ¬ C.Justified l :=
  fun h => h.2 l' hf (R.superior hp hw)

theorem unchecked_not_kept (R : ChecksOrder.EventRemedy C l l') (hf : l' ∈ C.feasible) (hp : R.Progressive)
    (hw : R.Worth) {S : Set C.Law} (hS : ∀ m ∈ S, C.Justified m)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) : l ∉ OrderOfDecision C A S compt lift t :=
  fun h => unchecked_not_justified R hf hp hw (hS l h.1)

theorem unchecked_not_kept_remedy {holder : C.Office → W.Being} (R : Checks.Remedy C holder l l')
    (hf : l' ∈ C.feasible) (hp : R.Progressive) (hw : R.Worth) {S : Set C.Law} (hS : ∀ m ∈ S, C.Justified m)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) : l ∉ OrderOfDecision C A S compt lift t :=
  unchecked_not_kept R.toEvent hf (R.toEvent_progressive hp) ((R.toEvent_worth).2 hw) hS A compt lift t

end General

section Sure

theorem sure_cost_iff {p v H c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ φ, Chooser φ → (1 - p) * φ v + p * φ (v - H) ≤ φ (v - c)) ↔ c ≤ p * H := by
  have e : (1 - p) * v + p * (v - H) = v - p * H := by ring
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro hc φ hφ
    have h1 := hφ.2.2 (Set.mem_univ v) (Set.mem_univ (v - H)) (by linarith : (0 : ℝ) ≤ 1 - p) hp0 (by ring)
    simp only [smul_eq_mul] at h1
    rw [e] at h1
    exact h1.trans (hφ.1 (by linarith))

theorem sure_cost_util_iff {p v H c : ℝ} : (1 - p) * v + p * (v - H) < v - c ↔ c < p * H := by
  constructor <;> intro h <;> nlinarith

end Sure

section Model

open Checks.TwoOffices

abbrev LawI := S × Bool

noncomputable abbrev cmI (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) : Contract world :=
  Assemble.assemble LawI Set.univ
    { State := S, states := Finset.univ, bad := badT
      some_bad := fun s => ⟨if s.1 then 0 else 2, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
      some_good := fun s => ⟨if s.1 then 2 else 0, trivial, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb }
    { welfare := fun L s b => shareT b + 1 - sufferingT H c L.2 L.1 s b
      suffering := fun L s b => sufferingT H c L.2 L.1 s b
      share := fun _ _ b => shareT b, good := fun _ x e => x + e, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := fun L s b => by unfold sufferingT; split_ifs <;> linarith
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, regen_mono := fun _ _ _ h => by simpa using h
      share_nonneg := fun _ _ b => shareT_nonneg b
      budget := fun _ _ _ _ g _ => by
        calc ∑ b ∈ g, shareT b ≤ ∑ b, shareT b := Finset.sum_le_univ_sum_of_nonneg shareT_nonneg
          _ = 1 := by simp [shareT] }
    (N := { Office := Fin 2, Act := Fin 2, coercive := fun _ => True
            checks := fun L o' o => o' ≠ o ∧ checkedT L.1 o = true
            needs := fun L a => if checkedT L.1 a = true then Set.univ else {a} })

abbrev rev : LawI := ((true, true), false)

abbrev prot : LawI := ((true, true), true)

abbrev unchecked (r : Bool) : LawI := ((false, false), r)

variable {H c : ℝ} {hH : 0 ≤ H} {hc : 0 ≤ c}

theorem welfareI (L : LawI) (s : S) (b : B) :
    (cmI H c hH hc).welfare L s b = shareT b + 1 - sufferingT H c L.2 L.1 s b := rfl

theorem prefersP_of_prefers {W : World} {C : Contract W} {l l' : C.Law} (h : C.Prefers l l') :
    PrefersP C (C.welfare l) (C.welfare l') := h

theorem value_cmI (T : ℕ) (φ : ℝ → ℝ) (L : LawI) :
    (cmI H c hH hc).value T φ L = ∑ s : S, ∑ b : B, φ ((cmI H c hH hc).welfare L s b) := by
  unfold Contract.value
  rw [upto_eq]
  simp

theorem valueP_cmI (T : ℕ) (φ : ℝ → ℝ) (w : S → B → ℝ) :
    valueP (cmI H c hH hc) T φ w = ∑ s : S, ∑ b : B, φ (w s b) := by
  unfold valueP
  rw [upto_eq]
  simp

theorem totalS (r : Bool) (l : S) :
    ∑ s : S, ∑ b : B, sufferingT H c r l s b = 4 * H - (H - 4 * c) * nChecks l := by
  rcases l with ⟨_ | _, _ | _⟩ <;> cases r <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_five, sufferingT, payT, harmed0, harmed1, nChecks] <;> ring

theorem value_idI (T : ℕ) (L : LawI) :
    (cmI H c hH hc).value T id L = 24 - 4 * H + (H - 4 * c) * nChecks L.1 := by
  rw [value_cmI]
  simp only [id]
  have e : ∀ s : S, ∑ b : B, (shareT b + 1 - sufferingT H c L.2 L.1 s b) =
      ∑ b : B, (shareT b + 1) - ∑ b : B, sufferingT H c L.2 L.1 s b := fun s => by
    rw [Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, totalS]
  simp [shareT, Fin.sum_univ_five]
  ring

theorem w_le_one (L : LawI) (s : S) (b : B) (hb : b ≠ 4) : (cmI H c hH hc).welfare L s b ≤ 1 := by
  rw [welfareI]
  have h0 : 0 ≤ sufferingT H c L.2 L.1 s b := (cmI H c hH hc).suffering_nonneg L s b
  have h1 : shareT b = 0 := by simp [shareT, hb]
  linarith

theorem w_le_rev (L : LawI) (s : S) (b : B) (hb : b ≠ 4) :
    (cmI H c hH hc).welfare L s b ≤ (cmI H c hH hc).welfare rev s b := by
  rw [welfareI, welfareI]
  rcases L with ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;>
    simp [sufferingT, payT, harmed0, harmed1] at hb ⊢ <;> linarith

theorem w4_ge (L : LawI) (s : S) : 2 - 2 * c ≤ (cmI H c hH hc).welfare L s 4 := by
  rw [welfareI]
  rcases L with ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> rcases s with ⟨_ | _, _ | _⟩ <;>
    simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

theorem w4_rev (s : S) : (cmI H c hH hc).welfare rev s 4 = 2 - 2 * c := by
  rw [welfareI]
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [sufferingT, shareT, payT, harmed0, harmed1] <;> ring

theorem sum_le_rev (h4 : 4 * c ≤ H) (L : LawI) :
    ∑ s : S, ∑ b : B, (cmI H c hH hc).welfare L s b ≤ ∑ s : S, ∑ b : B, (cmI H c hH hc).welfare rev s b := by
  have h1 := (value_cmI (hH := hH) (hc := hc) 0 id L).symm.trans (value_idI 0 L)
  have h2 := (value_cmI (hH := hH) (hc := hc) 0 id rev).symm.trans (value_idI 0 rev)
  simp only [id] at h1 h2
  rw [h1, h2]
  have hn : nChecks L.1 ≤ 2 := by
    rcases L with ⟨⟨_ | _, _ | _⟩, _⟩ <;> simp [nChecks]; norm_num
  have : nChecks rev.1 = 2 := by simp [nChecks]; norm_num
  rw [this]
  nlinarith

theorem gain_le_one (L : LawI) (s : S) (b : B)
    (h : (cmI H c hH hc).welfare L s b < (cmI H c hH hc).welfare rev s b) :
    (cmI H c hH hc).welfare L s b ≤ 1 ∧ (cmI H c hH hc).welfare rev s b ≤ 1 := by
  by_cases hb : b = 4
  · subst hb
    have h1 := w4_ge (hH := hH) (hc := hc) L s
    have h2 := w4_rev (hH := hH) (hc := hc) s
    exact absurd h (by linarith)
  · exact ⟨w_le_one L s b hb, w_le_one rev s b hb⟩

theorem loss_ge_one (hc2 : c ≤ 1 / 2) (L : LawI) (s : S) (b : B)
    (h : (cmI H c hH hc).welfare rev s b < (cmI H c hH hc).welfare L s b) :
    1 ≤ (cmI H c hH hc).welfare rev s b ∧ 1 ≤ (cmI H c hH hc).welfare L s b := by
  by_cases hb : b = 4
  · subst hb
    have h1 := w4_ge (hH := hH) (hc := hc) L s
    have h2 := w4_rev (hH := hH) (hc := hc) s
    exact ⟨by linarith, by linarith⟩
  · exact absurd h (not_lt.2 (w_le_rev L s b hb))

theorem prefers_rev (hc2 : c ≤ 1 / 2) (h4 : 4 * c ≤ H) (L : LawI) : (cmI H c hH hc).Prefers rev L := by
  refine Prefers.of_forall fun T φ hφ => ?_
  rw [value_cmI, value_cmI, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  have hs := sum_le_rev (hH := hH) (hc := hc) h4 L
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type'] at hs
  exact sum_le_of_pairs (ι := S × B) (φ := φ) hφ (fun i : S × B => (cmI H c hH hc).welfare L i.1 i.2)
    (fun i : S × B => (cmI H c hH hc).welfare rev i.1 i.2) hs
    (pairs_of_bounds 1 1 (fun i h => gain_le_one L i.1 i.2 h) (fun j h => loss_ge_one hc2 L j.1 j.2 h))

theorem min_prefers_rev (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (T : ℕ) :
    (cmI H c hH hc).value T (fun x => min x 1) prot < (cmI H c hH hc).value T (fun x => min x 1) rev := by
  rw [value_cmI, value_cmI]
  have hle : ∀ s b, min ((cmI H c hH hc).welfare prot s b) 1 ≤ min ((cmI H c hH hc).welfare rev s b) 1 := by
    intro s b
    by_cases hb : b = 4
    · subst hb
      have h1 := w4_ge (hH := hH) (hc := hc) prot s
      have h2 := w4_rev (hH := hH) (hc := hc) s
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    · exact min_le_min_right 1 (w_le_rev prot s b hb)
  apply Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => hle s b)
  refine ⟨(false, false), Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => hle _ b) ⟨2, Finset.mem_univ _, ?_⟩⟩
  rw [welfareI, welfareI]
  simp [sufferingT, shareT, payT, harmed0, harmed1]
  linarith

theorem rev_superior (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (h4 : 4 * c < H) (L : LawI) (hL : L ≠ rev) :
    (cmI H c hH hc).Superior rev L := by
  refine ⟨prefers_rev hc2 h4.le L, ?_⟩
  by_cases hT : L.1 = (true, true)
  · have hp : L = prot := by
      rcases L with ⟨l, _ | _⟩
      · exact absurd (by simp only at hT; rw [hT]) hL
      · simp only at hT; rw [hT]
    subst hp
    exact ⟨_, chooser_min 1, Filter.Eventually.of_forall fun T => min_prefers_rev hc0 hc2 T⟩
  · refine ⟨id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
    rw [value_idI, value_idI]
    have hn : nChecks L.1 ≤ 1 := by
      rcases L with ⟨⟨_ | _, _ | _⟩, _⟩ <;> simp [nChecks] at hT ⊢
    have : nChecks rev.1 = 2 := by simp [nChecks]; norm_num
    rw [this]
    nlinarith

theorem justified_iff (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (h4 : 4 * c < H) (L : LawI) :
    (cmI H c hH hc).Justified L ↔ L = rev := by
  constructor
  · intro hJ
    by_contra hne
    exact hJ.2 rev (Set.mem_univ _) (rev_superior hc0 hc2 h4 L hne)
  · rintro rfl
    refine ⟨Set.mem_univ _, fun L' _ hs => ?_⟩
    by_cases h : L' = rev
    · subst h; exact superior_irrefl _ hs
    · exact superior_asymm (rev_superior hc0 hc2 h4 L' h) hs

theorem od_justified (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (h4 : 4 * c < H)
    (A : ((cmI H c hH hc).State → world.Being → ℝ) → (cmI H c hH hc).State → world.Being → ℝ)
    (compt : (cmI H c hH hc).State → world.Being → Prop)
    (lift : (cmI H c hH hc).Law → world.Being → world.Liberty → (cmI H c hH hc).Law) (t : ℝ) :
    OrderOfDecision (cmI H c hH hc) A {L | (cmI H c hH hc).Justified L} compt lift t = {rev} := by
  have : {L | (cmI H c hH hc).Justified L} = ({rev} : Set LawI) := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; exact justified_iff hc0 hc2 h4 L
  rw [this]
  exact undom_singleton _ _

theorem w_both_bad_le (L : LawI) : (cmI H c hH hc).welfare L (true, true) 2 ≤ 1 - H := by
  rw [welfareI]
  rcases L with ⟨⟨_ | _, _ | _⟩, _ | _⟩ <;> simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

theorem rev_floor (hc2 : c ≤ 1 / 2) : Floor (cmI H c hH hc) (1 - H) rev := by
  intro s b
  rw [welfareI]
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;> simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

theorem sustainableI (hc2 : c ≤ 1 / 2) : Sustainable.SustainableLevel (cmI H c hH hc) (1 - H) :=
  ⟨⟨rev, Set.mem_univ _, rev_floor hc2⟩, fun L _ _ hf => (hf (true, true) 2).trans (w_both_bad_le L)⟩

theorem prot_floor_fails (hc0 : 0 < c) : ¬ Floor (cmI H c hH hc) (1 - H) prot := by
  intro hf
  have h := hf (true, true) 2
  change 1 - H ≤ (cmI H c hH hc).welfare prot (true, true) 2 at h
  rw [welfareI] at h
  simp [sufferingT, shareT, payT, harmed0, harmed1] at h
  linarith

theorem rev_suffering_superior (hc0 : 0 < c) (h4 : 4 * c < H) (r : Bool) :
    SuperiorP (cmI H c hH hc) (negS (cmI H c hH hc) rev) (negS (cmI H c hH hc) (unchecked r)) := by
  have ns : ∀ L s b, negS (cmI H c hH hc) L s b = - sufferingT H c L.2 L.1 s b := fun _ _ _ => rfl
  refine ⟨PrefersP.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [valueP_cmI, valueP_cmI, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine sum_le_of_pairs (ι := S × B) (φ := φ) hφ
      (fun i : S × B => negS (cmI H c hH hc) (unchecked r) i.1 i.2)
      (fun i : S × B => negS (cmI H c hH hc) rev i.1 i.2) ?_ (pairs_of_bounds (-2 * c) 0 ?_ ?_)
    · have hs : ∑ s : S, ∑ b : B, negS (cmI H c hH hc) (unchecked r) s b ≤
          ∑ s : S, ∑ b : B, negS (cmI H c hH hc) rev s b := by
        simp only [ns, Finset.sum_neg_distrib]
        rw [totalS, totalS]
        simp [nChecks]
        nlinarith
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type'] at hs
      exact hs
    · rintro ⟨⟨_ | _, _ | _⟩, b⟩ h <;> fin_cases b <;> cases r <;>
        simp [ns, sufferingT, payT, harmed0, harmed1] at h ⊢ <;>
        first | exact ⟨by linarith, by linarith⟩ | linarith
    · rintro ⟨⟨_ | _, _ | _⟩, b⟩ h <;> fin_cases b <;> cases r <;>
        simp [ns, sufferingT, payT, harmed0, harmed1] at h ⊢ <;>
        first | exact ⟨by linarith, by linarith⟩ | linarith
  · rw [valueP_cmI, valueP_cmI]
    simp only [id, ns, Finset.sum_neg_distrib]
    rw [totalS, totalS]
    simp [nChecks]
    nlinarith

theorem od_menu3 (hc0 : 0 < c) (hc2 : c ≤ 1 / 2) (h4 : 4 * c < H) (r : Bool)
    {compt : (cmI H c hH hc).State → world.Being → Prop}
    {lift : (cmI H c hH hc).Law → world.Being → world.Liberty → (cmI H c hH hc).Law} :
    OrderOfDecision (cmI H c hH hc) id {unchecked r, prot, rev} compt lift (1 - H) = {rev} := by
  have hsuff : SufferingTest (cmI H c hH hc) id {unchecked r, prot, rev} rev :=
    fun l' _ _ => prefersP_of_prefers (prefers_rev hc2 h4.le l')
  refine undom_eq_singleton _ _ rev (by simp) ?_ ?_
  · intro P hP
    rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
    · exact hsuff
    · exact PairModels.freedom_free compt lift fun _ _ => trivial
    · exact PairModels.rights_all fun _ _ => trivial
    · exact rev_floor hc2
  · intro b hb hne
    rcases hb with rfl | rfl | rfl
    · refine ⟨SufferingTest (cmI H c hH hc) id {unchecked r, prot, rev}, by simp [odTests], fun h => ?_⟩
      have hx := h rev (by simp) (rev_suffering_superior hc0 h4 r)
      refine PairModels.not_excused_of_util (Filter.Eventually.of_forall fun T => ?_) hx
      rw [value_idI, value_idI]
      simp [nChecks]
      nlinarith
    · exact ⟨Floor (cmI H c hH hc) (1 - H), by simp [odTests], prot_floor_fails hc0⟩
    · exact absurd rfl hne

end Model

section Quorum

open Concentration QuorumOperators

variable {W : World} {C : Contract W}

theorem quorum_refund_superior (E₁ E₃ : Exposure C) {l₁ l₃ : C.Law} {v H c p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₃ : E₃.Gives l₃ (v - c / (1 - capture p)) (v - H)) (hp₁ : E₁.p = p)
    (hp₃ : E₃.p = capture p) (hr : capture p < 1) (hc0 : 0 ≤ c) (hcH : c / (1 - capture p) ≤ H)
    (hw : c < p * (1 - p) * (1 - 2 * p) * H) : C.Superior l₃ l₁ := by
  have hpos : 0 < 1 - capture p := by linarith
  refine quorum_superior E₁ E₃ h₁ h₃ hp₁ hp₃ (div_nonneg hc0 hpos.le) hcH ?_
  have e : (1 - capture p) * (c / (1 - capture p)) = c := by field_simp
  rw [e]
  exact hw

theorem refund_superior_regressive (E E' : Exposure C) {l l' : C.Law} {v H c r : ℝ}
    (hl : E.Gives l (v - c) (v - c - H)) (hl' : E'.Gives l' (v - c / (1 - r)) (v - H))
    (hp : E.p = r) (hp' : E'.p = r) (hr0 : 0 < r) (hr1 : r < 1) (hc0 : 0 < c) (hcH : c / (1 - r) ≤ H) :
    C.Superior l' l := by
  have hpos : 0 < 1 - r := by linarith
  have hm : (1 - r) * (c / (1 - r)) = c := by field_simp
  have hc' : c ≤ c / (1 - r) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  have e2 : (1 - r) * (v - c / (1 - r)) = (1 - r) * v - c := by rw [mul_sub, hm]
  rw [Bottlenecks.superior_iff₂ E' E hl' hl, hp, hp']
  refine ⟨fun φ hφ => Bottlenecks.lv_le_of_within₂ hφ hr0.le hr1.le (by linarith) (by linarith) (by linarith)
    (by linarith) (by nlinarith [e2]), fun x => min x (v - c / (1 - r)), chooser_min _, ?_⟩
  unfold lv
  simp only []
  rw [min_eq_right (by linarith : v - c / (1 - r) ≤ v - c), min_eq_left (by linarith : v - c - H ≤ v - c / (1 - r)),
    min_self]
  have h1 : v - c - H < min (v - H) (v - c / (1 - r)) := lt_min (by linarith) (by linarith)
  nlinarith

end Quorum

end Lex.CheckFunding
