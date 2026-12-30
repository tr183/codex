import Lex.OwnRiskByRisk
import Lex.TestsOnEachAccount

namespace Lex.WorthOnAverage

open Finset Filter Contract MinCascade FiniteLots FromTheWorstUp OrderInForce VeilAsPrinted OwnRiskByRisk BareOrderDoubt TestsOnEachAccount

section OneTest

variable {α Θ : Type*} {n : ℕ} {t : Fin n → α → Prop} {tests : Θ → Fin n → α → Prop} {A : Set Θ} {S : Set α} {l k : α} {θ : Θ}

theorem not_outdone (i : Fin n) (h1 : t i l) (h2 : ¬ t i k) : ¬ Dom (List.ofFn t) l k := fun hd => h2 ((dom_iff.1 hd).1 i h1)

theorem stays_iff : l ∈ keptOnEach (fun θ => List.ofFn (tests θ)) A S ↔
    l ∈ S ∧ ∃ θ ∈ A, ∀ k ∈ S, (∃ i, tests θ i l ∧ ¬ tests θ i k) ∨ ∀ i, tests θ i k → tests θ i l := by
  rw [mem_keptOnEach]
  constructor
  · rintro ⟨θ, hθ, hl, h⟩
    refine ⟨hl, θ, hθ, fun k hk => ?_⟩
    by_contra hc
    simp only [not_or, not_exists, not_and, not_not, not_forall] at hc
    obtain ⟨h1, i, h2, h3⟩ := hc
    exact h k hk (dom_iff.2 ⟨h1, i, h2, h3⟩)
  · rintro ⟨hl, θ, hθ, h⟩
    refine ⟨θ, hθ, hl, fun k hk hd => ?_⟩
    obtain ⟨h1, i, h2, h3⟩ := dom_iff.1 hd
    rcases h k hk with ⟨j, h4, h5⟩ | h4
    · exact h5 (h1 j h4)
    · exact h3 (h4 i h2)

theorem stays_of_test (hθ : θ ∈ A) (hl : l ∈ S) (h : ∀ k ∈ S, k ≠ l → ∃ i, tests θ i l ∧ ¬ tests θ i k) :
    l ∈ keptOnEach (fun θ => List.ofFn (tests θ)) A S :=
  stays_iff.2 ⟨hl, θ, hθ, fun k hk => by
    by_cases e : k = l
    · subst e; exact Or.inr fun _ h => h
    · exact Or.inl (h k hk e)⟩

end OneTest

section OnThePage

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {N : ∀ θ, Risks (M.C θ)} {m : ∀ θ, (M.C θ).Law → W.Being → (N θ).R → Prop}
  {compt : ∀ θ, (M.C θ).State → W.Being → Prop} {t : ℝ} {l k : L} {θ : Θ}

theorem unfree_never_outdoes (S : Set (M.C θ).Law) (c : ℝ) (h1 : StruckLift.FreedomTestS (M.C θ) (compt θ) (M.law θ l)) (h2 : ¬ StruckLift.FreedomTestS (M.C θ) (compt θ) (M.law θ k)) :
    ¬ Dom (List.ofFn fun i l => testsBy (N θ) (m θ) S (compt θ) c i (M.law θ l)) l k :=
  not_outdone (t := fun i l => testsBy (N θ) (m θ) S (compt θ) c i (M.law θ l)) 1 h1 h2

theorem stays_by_freedom (hl : l ∈ pageLeft M A N m) (hθ : θ ∈ A) (h1 : StruckLift.FreedomTestS (M.C θ) (compt θ) (M.law θ l))
    (h2 : ∀ k ∈ pageLeft M A N m, k ≠ l → ¬ StruckLift.FreedomTestS (M.C θ) (compt θ) (M.law θ k)) : l ∈ pageOrder M A N m compt t :=
  stays_of_test (tests := pageTests M A N m compt t) hθ hl fun k hk e => ⟨1, h1, h2 k hk e⟩

theorem stays_by_floor (hl : l ∈ pageLeft M A N m) (hA : A.Nonempty) (h1 : M.FloorAll A t l) (h2 : ∀ k ∈ pageLeft M A N m, k ≠ l → ¬ M.FloorAll A t k) : l ∈ pageOrder M A N m compt t := by
  obtain ⟨θ, hθ⟩ := hA
  exact stays_of_test (tests := pageTests M A N m compt t) hθ hl fun k hk e => ⟨3, h1, h2 k hk e⟩

theorem alone_by_floor (hl : l ∈ pageLeft M A N m) (hA : A.Nonempty) (h1 : M.FloorAll A t l) (h2 : ∀ k ∈ pageLeft M A N m, k ≠ l → ¬ M.FloorAll A t k)
    (h : ∀ θ ∈ A, ∀ k ∈ pageLeft M A N m, ∀ i, i ≠ 3 → pageTests M A N m compt t θ i k → pageTests M A N m compt t θ i l) : pageOrder M A N m compt t = {l} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨stays_by_floor hl hA h1 h2, fun k hk => ?_⟩
  by_contra e
  refine hk.2 fun θ hθ => ⟨l, hl, dom_iff.2 ⟨fun i hi => ?_, 3, h1, h2 k hk.1 e⟩⟩
  by_cases h3 : i = 3
  · subst h3; exact h1
  · exact h θ hθ k hk.1 i h3 hi

end OnThePage

section Worth

variable {W : World} {C : Contract W}

theorem not_prefers_of_lowest {u v : C.State → W.Being → ℝ} (h : ∃ s b, v s b < u s b ∧ ∀ s' b', u s' b' < v s' b' → v s b < u s' b') : ¬ PrefersP C v u := fun hp => by
  classical
  obtain ⟨s, b, h1, h2⟩ := h
  obtain ⟨T, h3, hT⟩ := (hp.and (eventually_ge_atTop (W.gen b))).exists
  have key : ∀ P : Finset (C.State × W.Being), ∃ c, v s b < c ∧ ∀ q ∈ P, u q.1 q.2 < v q.1 q.2 → c ≤ u q.1 q.2 := fun P => by
    induction P using Finset.induction_on with
    | empty => exact ⟨v s b + 1, by linarith, fun q hq => absurd hq (notMem_empty q)⟩
    | insert a P _ ih =>
      obtain ⟨c, hc, h⟩ := ih
      by_cases ha : u a.1 a.2 < v a.1 a.2
      · refine ⟨min c (u a.1 a.2), lt_min hc (h2 _ _ ha), fun q hq hl => ?_⟩
        rcases mem_insert.1 hq with rfl | hq
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h q hq hl)
      · refine ⟨c, hc, fun q hq hl => ?_⟩
        rcases mem_insert.1 hq with rfl | hq
        · exact absurd hl ha
        · exact h q hq hl
  obtain ⟨c, hc, hk⟩ := key (C.states ×ˢ W.upto T)
  have le : ∀ s' ∈ C.states, ∀ b' ∈ W.upto T, C.prob s' * C.chance b' * min (v s' b') c ≤ C.prob s' * C.chance b' * min (u s' b') c := fun s' hs' b' hb' => by
    refine mul_le_mul_of_nonneg_left ?_ (C.weight_pos s' b').le
    rcases lt_or_ge (u s' b') (v s' b') with h4 | h4
    · have := hk (s', b') (mem_product.2 ⟨hs', hb'⟩) h4
      exact (min_le_right _ _).trans (le_min this le_rfl)
    · exact min_le_min_right c h4
  refine absurd (h3 _ (chooser_min c)) (not_le.2 ?_)
  unfold valueP
  refine sum_lt_sum (fun s' hs' => sum_le_sum (le s' hs')) ⟨s, C.mem_states s, sum_lt_sum (le s (C.mem_states s)) ⟨b, W.mem_upto.2 hT, ?_⟩⟩
  refine mul_lt_mul_of_pos_left ?_ (C.weight_pos s b)
  show min (v s b) c < min (u s b) c
  rw [min_eq_left hc.le]
  exact lt_min h1 hc

def BanWorth (C : Contract W) (compt : C.State → W.Being → Prop) (l : C.Law) (b : W.Being) (x : W.Liberty) : Prop :=
  ∀ l' ∈ C.feasible, StruckLift.LiftS C l b x l' → ∀ᶠ T in atTop, valueP C T id (judged C compt l l' b) < C.value T id l

theorem freedom_iff {compt : C.State → W.Being → Prop} {l : C.Law} : StruckLift.FreedomTestS C compt l ↔ ∀ b x, ¬ C.free l b x → BanWorth C compt l b x := Iff.rfl

structure AlikeElse (C : Contract W) (r : W.Being → W.Liberty → Prop) (withR without : C.Law) : Prop where

  bans : ∀ b x, ¬ C.free withR b x ↔ ¬ C.free without b x ∨ r b x

  new : ∀ b x, r b x → C.free without b x

structure Worth (C : Contract W) (N : Risks C) (m : C.Law → W.Being → N.R → Prop) (compt : C.State → W.Being → Prop) (r : W.Being → W.Liberty → Prop) (withR without : C.Law) : Prop where

  spares_more : ∀ b x, r b x → BanWorth C compt withR b x

  others_keep : ∀ b x, ¬ C.free without b x → BanWorth C compt without b x → BanWorth C compt withR b x

  like_rights : ∀ S, testsBy N m S compt 0 2 without → testsBy N m S compt 0 2 withR

  less_suffering : SuperiorP C (sufferingBy N m withR) (sufferingBy N m without)

  lowest_spared : ∃ s b, welfareBy N m without s b < welfareBy N m withR s b ∧
    ∀ s' b', welfareBy N m withR s' b' < welfareBy N m without s' b' → welfareBy N m without s b < welfareBy N m withR s' b'

variable {N : Risks C} {m : C.Law → W.Being → N.R → Prop} {compt : C.State → W.Being → Prop} {c : ℝ} {r : W.Being → W.Liberty → Prop} {withR without : C.Law}

theorem Worth.freedom (h : Worth C N m compt r withR without) (e : AlikeElse C r withR without) (hF : StruckLift.FreedomTestS C compt without) :
    StruckLift.FreedomTestS C compt withR := freedom_iff.2 fun b x hx => by
  rcases (e.bans b x).1 hx with h1 | h1
  · exact h.others_keep b x h1 (freedom_iff.1 hF b x h1)
  · exact h.spares_more b x h1

theorem Worth.fails (h : Worth C N m compt r withR without) {S : Set C.Law} (hS : withR ∈ S) : ¬ testsBy N m S compt c 0 without := fun h0 =>
  not_prefers_of_lowest h.lowest_spared (h0 withR hS h.less_suffering).1

theorem Worth.passes (h : Worth C N m compt r withR without) {S : Set C.Law} (hS' : ∀ k ∈ S, k = withR ∨ k = without) : testsBy N m S compt c 0 withR := fun k hk hs => by
  rcases hS' k hk with rfl | rfl
  · exact (CoreOD.superiorP_irrefl _ hs).elim
  · exact (CoreOD.superiorP_irrefl _ (CoreOD.superiorP_trans hs h.less_suffering)).elim

theorem floor_of_outcomes (h : ∃ s b, C.welfare without s b < C.welfare withR s b ∧ ∀ s' b', C.welfare withR s' b' < C.welfare without s' b' → C.welfare without s b < C.welfare withR s' b')
    (hf : Floor C c without) : Floor C c withR := fun s' b' => by
  obtain ⟨s, b, -, h2⟩ := h
  rcases lt_or_ge (C.welfare withR s' b') (C.welfare without s' b') with h3 | h3
  · exact (hf s b).trans (h2 s' b' h3).le
  · exact (hf s' b').trans h3

theorem floor_of_unmarked (hm : ∀ l b x, ¬ m l b x) (h : ∃ s b, welfareBy N m without s b < welfareBy N m withR s b ∧
    ∀ s' b', welfareBy N m withR s' b' < welfareBy N m without s' b' → welfareBy N m without s b < welfareBy N m withR s' b') (hf : Floor C c without) : Floor C c withR := by
  have e : ∀ l, welfareBy N m l = C.welfare l := fun l => byRisk_of_none (hm l)
  rw [e, e] at h
  exact floor_of_outcomes h hf

end Worth

section WorthPage

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {N : ∀ θ, Risks (M.C θ)} {m : ∀ θ, (M.C θ).Law → W.Being → (N θ).R → Prop}
  {compt : ∀ θ, (M.C θ).State → W.Being → Prop} {t : ℝ} {r : W.Being → W.Liberty → Prop} {withR without : L}

theorem only_with (hA : A.Nonempty) (hF : M.F = {withR, without}) (e : ∀ θ ∈ A, AlikeElse (M.C θ) r (M.law θ withR) (M.law θ without))
    (h : ∀ θ ∈ A, Worth (M.C θ) (N θ) (m θ) (compt θ) r (M.law θ withR) (M.law θ without)) (hf : M.FloorAll A t without → M.FloorAll A t withR) : pageOrder M A N m compt t = {withR} := by
  have left : withR ∈ pageLeft M A N m := by
    refine ⟨by rw [hF]; exact Or.inl rfl, fun k hk hb => ?_⟩
    rw [hF] at hk
    rcases hk with rfl | hk
    · exact Family.Beats.irrefl hb
    · rw [Set.mem_singleton_iff.1 hk] at hb
      obtain ⟨θ, hθ⟩ := hA
      exact not_prefers_of_lowest (h θ hθ).lowest_spared (hb.1 θ hθ)
  have d : ∀ θ ∈ A, Dom (List.ofFn (pageTests M A N m compt t θ)) without withR := fun θ hθ => by
    have fails := (h θ hθ).fails (c := t) (S := M.law θ '' pageLeft M A N m) ⟨_, left, rfl⟩
    have passes := (h θ hθ).passes (c := t) (S := M.law θ '' pageLeft M A N m)
    refine dom_iff.2 ⟨fun i => ?_, 0, passes ?_, fails⟩
    · fin_cases i
      exacts [fun h0 => absurd h0 fails, (h θ hθ).freedom (e θ hθ), (h θ hθ).like_rights (M.law θ '' pageLeft M A N m), hf]
    · rintro _ ⟨k, hk, rfl⟩
      have hk' := hk.1
      rw [hF] at hk'
      rcases hk' with rfl | hk'
      · exact Or.inl rfl
      · exact Or.inr (by rw [Set.mem_singleton_iff.1 hk'])
  refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun k hk => ?_⟩
  · obtain ⟨θ, hθ⟩ := hA
    refine mem_keptOnEach.2 ⟨θ, hθ, left, fun k hk hd => ?_⟩
    have hk' := hk.1
    rw [hF] at hk'
    rcases hk' with rfl | hk'
    · exact not_dom_self hd
    · rw [Set.mem_singleton_iff.1 hk'] at hd
      exact dom_asymm (d θ hθ) hd
  · have hk' := hk.1.1
    rw [hF] at hk'
    rcases hk' with rfl | hk'
    · rfl
    · rw [Set.mem_singleton_iff.1 hk'] at hk
      exact absurd (fun θ hθ => ⟨withR, left, d θ hθ⟩) hk.2

theorem only_with_no_ban (hA : A.Nonempty) (hF : M.F = {withR, without}) (e : ∀ θ ∈ A, ∀ b x, (M.C θ).free (M.law θ withR) b x ↔ (M.C θ).free (M.law θ without) b x)
    (h1 : ∀ θ ∈ A, ∀ b x, ¬ (M.C θ).free (M.law θ without) b x → BanWorth (M.C θ) (compt θ) (M.law θ without) b x → BanWorth (M.C θ) (compt θ) (M.law θ withR) b x)
    (h2 : ∀ θ ∈ A, ∀ S, testsBy (N θ) (m θ) S (compt θ) 0 2 (M.law θ without) → testsBy (N θ) (m θ) S (compt θ) 0 2 (M.law θ withR))
    (h3 : ∀ θ ∈ A, SuperiorP (M.C θ) (sufferingBy (N θ) (m θ) (M.law θ withR)) (sufferingBy (N θ) (m θ) (M.law θ without)))
    (h4 : ∀ θ ∈ A, ∃ s b, welfareBy (N θ) (m θ) (M.law θ without) s b < welfareBy (N θ) (m θ) (M.law θ withR) s b ∧
      ∀ s' b', welfareBy (N θ) (m θ) (M.law θ withR) s' b' < welfareBy (N θ) (m θ) (M.law θ without) s' b' → welfareBy (N θ) (m θ) (M.law θ without) s b < welfareBy (N θ) (m θ) (M.law θ withR) s' b')
    (h5 : M.FloorAll A t without → M.FloorAll A t withR) : pageOrder M A N m compt t = {withR} :=
  only_with (r := fun _ _ => False) hA hF (fun θ hθ => ⟨fun b x => by rw [e θ hθ b x, or_false], fun _ _ h => h.elim⟩)
    (fun θ hθ => ⟨fun _ _ h => h.elim, h1 θ hθ, h2 θ hθ, h3 θ hθ, h4 θ hθ⟩) h5

end WorthPage

section Pairing

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {a : ι → ι → ℝ}

open Classical in

structure Pairs (P : Finset ι) (w x y : ι → ℝ) (a : ι → ι → ℝ) : Prop where

  nonneg : ∀ i ∈ P, x i < y i → ∀ j ∈ P, 0 ≤ a i j

  gain : ∀ i ∈ P, x i < y i → ∀ j ∈ P, a i j ≠ 0 → y j ≤ x j

  start : ∀ i ∈ P, x i < y i → ∀ j ∈ P, a i j ≠ 0 → y j ≤ x i

  own : ∀ j ∈ P, ∑ i ∈ P with x i < y i, a i j ≤ w j

  enough : ∀ i ∈ P, x i < y i → w i * (y i - x i) ≤ ∑ j ∈ P, a i j * min (x j - y j) (y i - x i)

open Classical in
theorem sum_split (g : ι → ℝ) : ∑ i ∈ P, w i * g i = ∑ i ∈ P with x i < y i, (w i * g i + ∑ j ∈ P, a i j * g j) +
    ∑ j ∈ P, ((if x j < y j then 0 else w j * g j) - (∑ i ∈ P with x i < y i, a i j) * g j) := by
  rw [sum_add_distrib, sum_sub_distrib, sum_comm (s := P.filter fun i => x i < y i)]
  simp only [sum_mul]
  rw [sum_filter]
  have : ∑ i ∈ P, w i * g i = ∑ i ∈ P, (if x i < y i then w i * g i else 0) + ∑ i ∈ P, (if x i < y i then 0 else w i * g i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [this]
  ring

theorem capped {D r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) (hl : u ≤ D) : u * min r D ≤ D * min r u := by
  rcases le_total r u with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hl)]; nlinarith
  · rw [min_eq_right h]
    nlinarith [min_le_right r D]

theorem Pairs.up_to (h : Pairs P w x y a) (k : ℝ) {i : ι} (hi : i ∈ P) (hl : x i < y i) :
    0 ≤ w i * (min (x i) k - min (y i) k) + ∑ j ∈ P, a i j * (min (x j) k - min (y j) k) := by
  have g0 : ∀ j ∈ P, 0 ≤ a i j * (min (x j) k - min (y j) k) := fun j hj => by
    by_cases ha : a i j = 0
    · rw [ha, zero_mul]
    · exact mul_nonneg (h.nonneg i hi hl j hj) (sub_nonneg.2 (min_le_min_right k (h.gain i hi hl j hj ha)))
  rcases le_or_gt k (x i) with hk | hk
  · rw [min_eq_right hk, min_eq_right (hk.trans hl.le), sub_self, mul_zero, zero_add]
    exact sum_nonneg g0
  · have hD : 0 < y i - x i := by linarith
    have hu : 0 < min (y i - x i) (k - x i) := lt_min hD (by linarith)
    have e : min (x i) k - min (y i) k = -min (y i - x i) (k - x i) := by
      rw [min_eq_left hk.le, min_sub_sub_right]; ring

    have each : ∀ j ∈ P, min (y i - x i) (k - x i) * (a i j * min (x j - y j) (y i - x i)) ≤ (y i - x i) * (a i j * (min (x j) k - min (y j) k)) := fun j hj => by
      by_cases ha : a i j = 0
      · simp [ha]
      · have h1 := h.gain i hi hl j hj ha
        have h2 := h.start i hi hl j hj ha
        have h3 : min (x j - y j) (min (y i - x i) (k - x i)) ≤ min (x j) k - min (y j) k := by
          rw [min_eq_left (show y j ≤ k by linarith), ← min_sub_sub_right]
          exact le_min (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
        have h4 := capped (sub_nonneg.2 h1) hu (min_le_left _ _)
        have h5 := mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 hD.le)) (h.nonneg i hi hl j hj)
        linarith
    have s := sum_le_sum each
    rw [← mul_sum, ← mul_sum] at s
    have s' := (mul_le_mul_of_nonneg_left (h.enough i hi hl) hu.le).trans s
    have : (y i - x i) * (w i * min (y i - x i) (k - x i)) ≤ (y i - x i) * ∑ j ∈ P, a i j * (min (x j) k - min (y j) k) := by linarith
    have := le_of_mul_le_mul_left this hD
    rw [e]
    linarith

theorem Pairs.rest (h : Pairs P w x y a) {g : ι → ℝ} (hg : ∀ j ∈ P, y j ≤ x j → 0 ≤ g j) {j : ι} (hj : j ∈ P) :
    (∑ i ∈ P with x i < y i, a i j) * g j ≤ if x j < y j then 0 else w j * g j := by
  classical
  split_ifs with hl
  · rw [sum_eq_zero fun i hi => ?_, zero_mul]
    by_contra ha
    exact absurd (h.gain i (mem_filter.1 hi).1 (mem_filter.1 hi).2 j hj ha) (not_le.2 hl)
  · refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (h.own j hj)) (hg j hj (not_lt.1 hl))
    exact sum_congr (by congr) fun _ _ => rfl

theorem Pairs.weak (h : Pairs P w x y a) : Weak P w x y := by
  classical
  refine weak_iff_caps.2 fun k => ?_
  have e := sum_split (P := P) (w := w) (x := x) (y := y) (a := a) fun i => min (x i) k - min (y i) k
  have h1 : 0 ≤ ∑ i ∈ P with x i < y i, (w i * (min (x i) k - min (y i) k) + ∑ j ∈ P, a i j * (min (x j) k - min (y j) k)) :=
    sum_nonneg fun i hi => h.up_to k (mem_filter.1 hi).1 (mem_filter.1 hi).2
  have h2 : 0 ≤ ∑ j ∈ P, ((if x j < y j then 0 else w j * (min (x j) k - min (y j) k)) - (∑ i ∈ P with x i < y i, a i j) * (min (x j) k - min (y j) k)) :=
    sum_nonneg fun j hj => sub_nonneg.2 (h.rest (g := fun j => min (x j) k - min (y j) k) (fun j _ hj => sub_nonneg.2 (min_le_min_right k hj)) hj)
  simp only [mul_sub, sum_sub_distrib] at e h1 h2 ⊢
  linarith

theorem Pairs.sums (h : Pairs P w x y a) (hw : ∀ i ∈ P, 0 ≤ w i) : Never P w x y := (weak_iff hw).1 h.weak

theorem Pairs.better (h : Pairs P w x y a) (hs : (∃ i ∈ P, x i < y i ∧ w i * (y i - x i) < ∑ j ∈ P, a i j * min (x j - y j) (y i - x i)) ∨
    ∃ j ∈ P, y j < x j ∧ ∑ i ∈ P with x i < y i, a i j < w j) : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i := by
  classical
  have e := sum_split (P := P) (w := w) (x := x) (y := y) (a := a) fun i => x i - y i
  have up : ∀ i ∈ P, x i < y i → ∑ j ∈ P, a i j * min (x j - y j) (y i - x i) ≤ ∑ j ∈ P, a i j * (x j - y j) := fun i hi hl =>
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (min_le_left _ _) (h.nonneg i hi hl j hj)
  have p1 : ∀ i ∈ P.filter fun i => x i < y i, 0 ≤ w i * (x i - y i) + ∑ j ∈ P, a i j * (x j - y j) := fun i hi => by
    have h1 := h.enough i (mem_filter.1 hi).1 (mem_filter.1 hi).2
    have h2 := up i (mem_filter.1 hi).1 (mem_filter.1 hi).2
    linarith
  have p2 : ∀ j ∈ P, 0 ≤ (if x j < y j then 0 else w j * (x j - y j)) - (∑ i ∈ P with x i < y i, a i j) * (x j - y j) := fun j hj =>
    sub_nonneg.2 (h.rest (g := fun j => x j - y j) (fun j _ hj => sub_nonneg.2 hj) hj)
  have goal : 0 < ∑ i ∈ P, w i * (x i - y i) := by
    rw [e]
    rcases hs with ⟨i, hi, hl, hs⟩ | ⟨j, hj, hg, hs⟩
    · refine add_pos_of_pos_of_nonneg (sum_pos' p1 ⟨i, mem_filter.2 ⟨hi, hl⟩, ?_⟩) (sum_nonneg p2)
      have := up i hi hl
      linarith
    · refine add_pos_of_nonneg_of_pos (sum_nonneg p1) (sum_pos' p2 ⟨j, hj, ?_⟩)
      rw [ite_eq_right (not_lt.2 hg.le), ← sub_mul]
      refine mul_pos (sub_pos.2 (lt_of_le_of_lt (le_of_eq ?_) hs)) (sub_pos.2 hg)
      exact sum_congr (by congr) fun _ _ => rfl
  simp only [mul_sub, sum_sub_distrib] at goal
  linarith

theorem errors {e n : ℝ} (hn : 1 ≤ (1 - e) * n) (hw : ∀ i ∈ P, 0 ≤ w i) (h0 : ∀ i ∈ P, x i < y i → ∀ j ∈ P, 0 ≤ a i j) (h1 : ∀ i ∈ P, x i < y i → ∀ j ∈ P, a i j ≠ 0 → y j ≤ x i)
    (h2 : ∀ i ∈ P, x i < y i → ∀ j ∈ P, a i j ≠ 0 → y i - x i ≤ x j - y j) (h3 : ∀ j ∈ P, ∑ i ∈ P with x i < y i, a i j ≤ w j)
    (h4 : ∀ i ∈ P, x i < y i → (1 - e) * n * w i ≤ ∑ j ∈ P, a i j) : Pairs P w x y a where
  nonneg := h0
  gain i hi hl j hj ha := by linarith [h2 i hi hl j hj ha]
  start := h1
  own j hj := le_trans (le_of_eq (sum_congr (by congr) fun _ _ => rfl)) (h3 j hj)
  enough i hi hl := by
    have e1 : ∑ j ∈ P, a i j * min (x j - y j) (y i - x i) = (∑ j ∈ P, a i j) * (y i - x i) := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      by_cases ha : a i j = 0
      · rw [ha, zero_mul, zero_mul]
      · rw [min_eq_right (h2 i hi hl j hj ha)]
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    nlinarith [h4 i hi hl, hw i hi]

theorem like_lives {l h c e n : ℝ} (hl : l < h) : Weak univ ![1, (1 - e) * n, e * n] ![l, h, c] ![h, l, c] ↔ 1 ≤ (1 - e) * n := by
  constructor
  · intro H
    have := H id chooser_id
    simp [Fin.sum_univ_three] at this
    nlinarith
  · intro H φ hφ
    have := hφ.1 hl.le
    simp [Fin.sum_univ_three]
    nlinarith

end Pairing

section PairingPage

variable {W : World} {C : Contract W} {u v : C.State → W.Being → ℝ}

theorem prefers_of_pairs (h : ∀ᶠ T in atTop, ∃ a, Pairs (places C T) (chanceOf C) (at_ u) (at_ v) a) : PrefersP C u v :=
  prefersP_iff.2 (h.mono fun _ ⟨_, ha⟩ => ha.sums fun p _ => chanceOf_nonneg p)

theorem superior_of_pairs (h : ∀ᶠ T in atTop, ∃ a, Pairs (places C T) (chanceOf C) (at_ u) (at_ v) a) (h' : ∀ᶠ T in atTop, valueP C T id v < valueP C T id u) : SuperiorP C u v :=
  ⟨prefers_of_pairs h, id, chooser_id, h'⟩

variable {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {N : ∀ θ, Risks (M.C θ)} {m : ∀ θ, (M.C θ).Law → W.Being → (N θ).R → Prop} {new old : L}

theorem old_law_falls (hF : new ∈ M.F)
    (h : ∀ θ ∈ A, ∀ᶠ T in atTop, ∃ a, Pairs (places (M.C θ) T) (chanceOf (M.C θ)) (at_ (welfareBy (N θ) (m θ) (M.law θ new))) (at_ (welfareBy (N θ) (m θ) (M.law θ old))) a)
    (h' : ∃ θ ∈ A, ∀ᶠ T in atTop, valueP (M.C θ) T id (welfareBy (N θ) (m θ) (M.law θ old)) < valueP (M.C θ) T id (welfareBy (N θ) (m θ) (M.law θ new))) : old ∉ pageLeft M A N m := fun ho => by
  obtain ⟨θ, hθ, ht⟩ := h'
  exact ho.2 new hF ⟨fun θ hθ => prefers_of_pairs (h θ hθ), θ, hθ, superior_of_pairs (h θ hθ) ht⟩

end PairingPage

section Cautious

variable {W : World} {C : Contract W} {Θ : Type*} {A : Set Θ} {p : Θ → C.State → ℝ} {F R : Θ → C.Law → Prop} {t : ℝ} {S : Set C.Law} {mid : C.Law}

def BeatsX (C : Contract W) (A : Set Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) : Prop :=
  (∀ θ ∈ A, WeakX C {θ} p (C.welfare l) (C.welfare l')) ∧ ∃ θ ∈ A, SupX C {θ} p (C.welfare l) (C.welfare l')

def leftX (C : Contract W) (A : Set Θ) (p : Θ → C.State → ℝ) (S : Set C.Law) : Set C.Law := {l | l ∈ S ∧ ∀ l' ∈ S, ¬ BeatsX C A p l' l}

theorem cautious_left (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hS : mid ∈ S) (h1 : FloorAcross C A p t mid) (h2 : ∀ l ∈ S, l ≠ mid → ¬ FloorAcross C A p t l) : mid ∈ leftX C A p S :=
  ⟨hS, fun l hl hB => by
    by_cases e : l = mid
    · subst e
      obtain ⟨_, θ, _, h⟩ := hB
      exact not_supX_self _ h
    · exact h2 l hl e (floorAcross_of_weak hp hB.1 h1)⟩

theorem cautious_stays (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hS : mid ∈ S) (h1 : FloorAcross C A p t mid) (h2 : ∀ l ∈ S, l ≠ mid → ¬ FloorAcross C A p t l) :
    mid ∈ eachX C A p F R t (leftX C A p S) := by
  obtain ⟨θ, hθ⟩ := hA
  exact stays_of_test (tests := testsX C A p F R t (leftX C A p S)) hθ (cautious_left hp hS h1 h2) fun l hl e => ⟨3, h1, h2 l hl.1 e⟩

theorem cautious_alone (hA : A.Nonempty) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s) (hS : mid ∈ S) (h1 : FloorAcross C A p t mid) (h2 : ∀ l ∈ S, l ≠ mid → ¬ FloorAcross C A p t l)
    (h : ∀ θ ∈ A, ∀ l ∈ leftX C A p S, ∀ i, i ≠ 3 → testsX C A p F R t (leftX C A p S) θ i l → testsX C A p F R t (leftX C A p S) θ i mid) : eachX C A p F R t (leftX C A p S) = {mid} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨cautious_stays hA hp hS h1 h2, fun k hk => ?_⟩
  by_contra e
  refine hk.2 fun θ hθ => ⟨mid, cautious_left hp hS h1 h2, dom_iff.2 ⟨fun i hi => ?_, 3, h1, h2 k hk.1.1 e⟩⟩
  by_cases h3 : i = 3
  · subst h3; exact h1
  · exact h θ hθ k hk.1 i h3 hi

theorem level_guaranteed (hS : mid ∈ S) (h1 : FloorAcross C A p t mid) (h2 : ∃ θ ∈ A, ∃ s, 0 < p θ s ∧ ∃ q, C.welfare mid s q = t) (h3 : ∀ l ∈ S, l ≠ mid → ¬ FloorAcross C A p t l) :
    IsGreatest {k | ∃ l ∈ S, FloorAcross C A p k l} t := by
  refine ⟨⟨mid, hS, h1⟩, ?_⟩
  rintro k ⟨l, hl, h⟩
  by_cases e : l = mid
  · subst e
    obtain ⟨θ, hθ, s, hs, q, hq⟩ := h2
    exact (h θ hθ θ (mem_singleton_self θ) s hs q).trans hq.le
  · by_contra hk
    exact h3 l hl e fun θ hθ θ' hθ' s h0 q => (not_le.1 hk).le.trans (h θ hθ θ' hθ' s h0 q)

end Cautious

namespace Table

theorem child_for_soldier : Pairs univ (fun _ => 1) ![20, 60] ![60, 5] fun i j : Fin 2 => if i = 0 ∧ j = 1 then 1 else 0 where
  nonneg i _ _ j _ := by split_ifs <;> norm_num
  gain i _ _ j _ h := by fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num
  start i _ _ j _ h := by fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num
  own j _ := by
    rw [sum_filter]
    fin_cases j <;> simp [Fin.sum_univ_two]
    split_ifs <;> norm_num
  enough i _ h := by
    fin_cases i
    · simp; norm_num
    · simp at h; norm_num at h

theorem start_needed : 1 * ((60 : ℝ) - 20) ≤ 1 * min (100 - 30) (60 - 20) ∧ ¬ Weak univ (fun _ => 1) ![20, 100] (![60, 30] : Fin 2 → ℝ) := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h _ (chooser_min 30)
  simp [Fin.sum_univ_two] at this
  norm_num at this

theorem size_needed : 1 * ((60 : ℝ) - 20) ≤ 1 / 2 * (100 - 20) ∧ ¬ Weak univ ![1, 1 / 2] ![20, 100] (![60, 20] : Fin 2 → ℝ) := by
  refine ⟨by norm_num, fun h => ?_⟩
  have := h _ (chooser_min 60)
  simp [Fin.sum_univ_two] at this
  norm_num at this

theorem abuse_against_illness : ∑ i : Fin 2, ![1, 99] i * ![(49 / 5 : ℝ), 49 / 5] i < ∑ i, ![1, 99] i * ![(0 : ℝ), 10] i ∧ ¬ Weak univ ![1, 99] ![0, 10] (![49 / 5, 49 / 5] : Fin 2 → ℝ) := by
  refine ⟨by simp [Fin.sum_univ_two]; norm_num, fun h => ?_⟩
  have := h _ (chooser_min 5)
  simp [Fin.sum_univ_two] at this
  norm_num at this

def two (θ : Bool) (i : Fin 4) (l : Fin 3) : Prop := (i = 1 → l ≠ if θ then 1 else 2) ∧ (i = 2 → l ≠ 0)

theorem same_account_needed : (∀ k : Fin 3, k ≠ 0 → ∃ θ, two θ 1 0 ∧ ¬ two θ 1 k) ∧ (0 : Fin 3) ∉ keptOnEach (fun θ => List.ofFn (two θ)) Set.univ Set.univ := by
  constructor
  · intro k hk
    refine ⟨if k = 1 then true else false, ?_⟩
    fin_cases k <;> simp_all [two]
  · intro h
    refine h.2 fun θ _ => ⟨if θ then 2 else 1, trivial, dom_iff.2 ⟨fun i _ => ?_, 2, ?_, ?_⟩⟩
    · cases θ <;> simp [two]
    · cases θ <;> simp [two]
    · simp [two]

end Table

namespace Build

open Checks.TwoOffices (world kindT)

abbrev St := Bool × Bool

def badS (s : St) (b : Fin 5) : Prop := b = 0 ↔ s.1 = true

instance (s : St) (b : Fin 5) : Decidable (badS s b) := by unfold badS; infer_instance

noncomputable abbrev mk {Law : Type} (g d : Law → St → Fin 5 → ℝ) (hg : ∀ l s b, 0 ≤ g l s b) (hd : ∀ l s b, 0 ≤ d l s b) (free : Law → Fin 5 → Prop := fun _ _ => True)
    (chk : Law → Prop := fun _ => True) : Contract world :=
  Assemble.assemble Law Set.univ
    { State := St, states := Finset.univ, bad := badS
      some_bad := fun s => ⟨if s.1 then 0 else 1, by rcases s with ⟨_ | _, _⟩ <;> simp [badS]⟩
      some_good := fun s => ⟨if s.1 then 1 else 0, trivial, by rcases s with ⟨_ | _, _⟩ <;> simp [badS]⟩
      bad_possible := fun b _ => by
        by_cases h : b = 0
        · exact ⟨⟨(true, true), by simp [badS, h]⟩, (false, true), by simp [badS, h]⟩
        · exact ⟨⟨(false, true), by simp [badS, h]⟩, (true, true), by simp [badS, h]⟩
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => g l s b - d l s b
      suffering := d
      share := g
      good := fun _ x _ => x
      env := fun l s _ _ => ∑ c : Fin 5, g l s c
      use := fun l s _ _ => ∑ c : Fin 5, g l s c
      regen := fun _ x => 2 * x
      suffering_nonneg := hd
      suffering_sentient := fun _ _ _ h => absurd trivial h
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      good_mono_env := fun _ _ _ _ _ => le_rfl
      use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _
      env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => hg _ _ _
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := hg
      budget := fun _ _ _ _ s _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => hg _ _ _ }
    (N := { free := fun l b _ => free l b, checks := fun l _ _ => chk l })

section Tools

variable {Law : Type} {g d : Law → St → Fin 5 → ℝ} {hg : ∀ l s b, 0 ≤ g l s b} {hd : ∀ l s b, 0 ≤ d l s b} {free : Law → Fin 5 → Prop} {chk : Law → Prop} {u v : St → Fin 5 → ℝ}

theorem value_mk (T : ℕ) (φ : ℝ → ℝ) (v : St → Fin 5 → ℝ) : valueP (mk g d hg hd free chk) T φ v = ∑ s : St, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem prefers (h : ∀ s b, v s b ≤ u s b) : PrefersP (mk g d hg hd free chk) u v := PrefersP.of_forall fun T φ hφ => by
  rw [value_mk, value_mk]
  exact sum_le_sum fun s _ => sum_le_sum fun b _ => hφ.1 (h s b)

theorem superior_of (h : PrefersP (mk g d hg hd free chk) u v) (h' : ∑ s : St, ∑ b : Fin 5, v s b < ∑ s : St, ∑ b : Fin 5, u s b) : SuperiorP (mk g d hg hd free chk) u v :=
  ⟨h, id, chooser_id, Eventually.of_forall fun T => by rw [value_mk, value_mk]; exact h'⟩

theorem not_prefers (h : ∑ s : St, ∑ b : Fin 5, u s b < ∑ s : St, ∑ b : Fin 5, v s b) : ¬ PrefersP (mk g d hg hd free chk) u v := fun hp => by
  obtain ⟨T, hT⟩ := hp.exists
  have := hT id chooser_id
  rw [value_mk, value_mk] at this
  exact absurd this (not_le.2 h)

theorem conduct_iff {s s' : St} : (mk g d hg hd free chk).conduct s = (mk g d hg hd free chk).conduct s' ↔ s.1 = s'.1 := by
  constructor
  · intro h
    have h' : badS s 0 ↔ badS s' 0 := bad_iff_of_conduct (C := mk g d hg hd free chk) h (0 : Fin 5)
    rcases s with ⟨_ | _, _⟩ <;> rcases s' with ⟨_ | _, _⟩ <;> simp_all [badS]
  · exact fun h => conduct_eq_of_bad (C := mk g d hg hd free chk) fun a => by
      show badS s a ↔ badS s' a
      unfold badS; rw [h]

variable (g d hg hd free chk) in

def coin : Risks (mk g d hg hd free chk) where
  R := Unit
  O := Bool
  out _ s := s.2
  told _ _ h1 h2 := Prod.ext (conduct_iff.1 h1) (h2 ())

theorem plain (m : Law → Fin 5 → Unit → Prop) (hm : ∀ l b r, ¬ m l b r) (l : Law) : welfareBy (coin g d hg hd free chk) m l = (mk g d hg hd free chk).welfare l ∧ sufferingBy (coin g d hg hd free chk) m l = negS (mk g d hg hd free chk) l :=
  ⟨byRisk_of_none (hm l), byRisk_of_none (hm l)⟩

end Tools

end Build

local macro "table" : tactic => `(tactic| (simp [Fintype.sum_prod_type, Fin.sum_univ_five] <;> norm_num))

namespace AtWork

open Build

noncomputable def g (l : Bool) (_ : St) (b : Fin 5) : ℝ := if b = 2 ∧ l = true then 9 else 10

noncomputable def d (θ l : Bool) (s : St) (b : Fin 5) : ℝ := if b = 1 ∧ s.1 = true ∧ l = false then (if θ then 8 else 6) else 0

def free (l : Bool) (b : Fin 5) : Prop := ¬ (b = 2 ∧ l = true)

theorem hg (l s b) : 0 ≤ g l s b := by unfold g; split_ifs <;> norm_num
theorem hd (θ l s b) : 0 ≤ d θ l s b := by unfold d; split_ifs <;> norm_num

noncomputable abbrev acc (θ : Bool) : Contract Checks.TwoOffices.world := mk g (d θ) hg (hd θ) free

noncomputable abbrev fam : Family Checks.TwoOffices.world Bool Bool := ⟨acc, fun _ => id, {true, false}⟩

noncomputable def N (θ : Bool) : Risks (acc θ) := coin g (d θ) hg (hd θ) free fun _ => True

def m (θ : Bool) (_ : (acc θ).Law) (_ : Fin 5) (_ : (N θ).R) : Prop := False

theorem wf (θ l : Bool) : welfareBy (N θ) (m θ) l = fun s b => g l s b - d θ l s b := byRisk_of_none fun _ _ h => h
theorem sf (θ l : Bool) : sufferingBy (N θ) (m θ) l = fun s b => -d θ l s b := byRisk_of_none fun _ _ h => h

theorem alike (θ : Bool) : AlikeElse (acc θ) (fun b _ => b = (2 : Fin 5)) true false where
  bans b x := by
    show ¬ free true b ↔ ¬ free false b ∨ b = 2
    simp [free]
  new b x h := by
    show free false b
    simp [free]

theorem worth (θ : Bool) (compt : St → Fin 5 → Prop) : Worth (acc θ) (N θ) (m θ) compt (fun b _ => b = (2 : Fin 5)) true false where
  spares_more b x hb l' _ hl := by
    subst hb
    have hf : free l' 2 := hl.frees
    have : l' = false := by cases l' <;> simp_all [free]
    subst this
    have e : judged (acc θ) compt true false (2 : Fin 5) = fun s b => g false s b - d θ false s b := by
      funext s c
      unfold judged
      split_ifs with h
      · rw [h.1]
        show max (g false s 2 - d θ false s 2) (g true s 2 - d θ true s 2) = _
        have : (9 : ℝ) ≤ 10 := by norm_num
        simp [g, d, this]
      · rfl
    rw [e]
    refine Eventually.of_forall fun T => ?_
    rw [value_mk]
    refine lt_of_lt_of_eq ?_ (value_mk T id fun s b => g true s b - d θ true s b).symm
    cases θ <;> simp only [g, d, id] <;> table
  others_keep b x h := absurd (show free false b by simp [free]) h
  like_rights S _ := fun _ _ _ _ _ _ => Iff.rfl
  less_suffering := by
    rw [sf, sf]
    refine superior_of (prefers fun s b => ?_) ?_
    · unfold d; split_ifs <;> simp_all
    · cases θ <;> simp only [d] <;> table
  lowest_spared := by
    rw [wf, wf]
    refine ⟨(true, true), (1 : Fin 5), ?_, fun s b h => ?_⟩
    · cases θ <;> simp [g, d]
    · have h9 : 9 ≤ g true s b - d θ true s b := by unfold g d; split_ifs <;> simp_all; norm_num
      refine lt_of_lt_of_le ?_ h9
      cases θ <;> simp [g, d] <;> norm_num

theorem floor {t : ℝ} (θ : Bool) (h : Floor (acc θ) t false) : Floor (acc θ) t true := fun s b => by
    have h1 : t ≤ g false (true, true) 1 - d θ false (true, true) 1 := h ((true, true) : St) (1 : Fin 5)
    have h9 : 9 ≤ g true s b - d θ true s b := by unfold g d; split_ifs <;> simp_all; norm_num
    refine le_trans (h1.trans ?_) h9
    cases θ <;> simp [g, d] <;> norm_num

theorem alone (compt : ∀ θ, (fam.C θ).State → Fin 5 → Prop) (t : ℝ) : pageOrder fam Set.univ N m compt t = {true} :=
  only_with ⟨true, trivial⟩ rfl (fun θ _ => alike θ) (fun θ _ => worth θ (compt θ)) fun h θ hθ => floor θ (h θ hθ)

end AtWork

namespace Poor

open Build

noncomputable def g (l : Bool) (_ : St) (b : Fin 5) : ℝ := if b = 1 then (if l then 11 else 14) else if b = 2 then (if l then 1 else 3) else if b = 4 then 1 else 10
noncomputable def d (l : Bool) (_ : St) (b : Fin 5) : ℝ := if b = 1 ∧ l = false then 4 else 0

theorem hg (l s b) : 0 ≤ g l s b := by unfold g; split_ifs <;> norm_num
theorem hd (l s b) : 0 ≤ d l s b := by unfold d; split_ifs <;> norm_num

noncomputable abbrev acc : Contract Checks.TwoOffices.world := mk g d hg hd

noncomputable abbrev fam : Family Checks.TwoOffices.world Bool Unit := ⟨fun _ => acc, fun _ => id, {true, false}⟩

noncomputable def N (_ : Unit) : Risks acc := coin g d hg hd (fun _ _ => True) fun _ => True

def m (_ : Unit) (_ : acc.Law) (_ : Fin 5) (_ : (N ()).R) : Prop := False

theorem wf (l : Bool) : welfareBy (N ()) (m ()) l = fun s b => g l s b - d l s b := byRisk_of_none fun _ _ h => h
theorem sf (l : Bool) : sufferingBy (N ()) (m ()) l = fun s b => -d l s b := byRisk_of_none fun _ _ h => h

theorem two_lives : Weak univ (fun _ => 1) ![10, 3] (![11, 1] : Fin 2 → ℝ) := weak_iff_caps.2 fun k => by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  simp only [min_def]
  split_ifs <;> linarith

theorem lowest_pays (compt : ∀ θ, (fam.C θ).State → Fin 5 → Prop) (t : ℝ) : (∀ l b x, acc.free l b x) ∧ (∀ l S c, testsBy (N ()) (m ()) S (compt ()) c 2 l) ∧
    SuperiorP acc (sufferingBy (N ()) (m ()) true) (sufferingBy (N ()) (m ()) false) ∧ (∀ l, Floor acc 1 l) ∧ (∀ l c, Floor acc c l → c ≤ 1) ∧ true ∉ pageLeft fam Set.univ N m ∧ true ∉ pageOrder fam Set.univ N m compt t := by
  have h : true ∉ pageLeft fam Set.univ N m := fun h => by
    have p : SuperiorP acc (welfareBy (N ()) (m ()) false) (welfareBy (N ()) (m ()) true) := by
      rw [wf, wf]
      refine superior_of (PrefersP.of_forall fun T φ hφ => ?_) ?_
      · rw [value_mk, value_mk]
        have := two_lives φ hφ
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at this
        refine sum_le_sum fun s _ => ?_
        simp [Fin.sum_univ_five, g, d]
        norm_num
        linarith
      · simp only [g, d]; table
    exact h.2 false (Or.inr rfl) ⟨fun θ _ => p.1, (), trivial, p⟩
  refine ⟨fun _ _ _ => trivial, fun _ _ _ => fun _ _ _ _ _ _ => Iff.rfl, ?_, fun l s b => ?_, fun l c hc => ?_, h, fun h' => h h'.1⟩
  · rw [sf, sf]
    refine superior_of (prefers fun s b => ?_) ?_
    · unfold d; split_ifs <;> simp_all
    · simp only [d]; table
  · show 1 ≤ g l s b - d l s b
    unfold g d
    cases l <;> split_ifs <;> simp_all; norm_num
  · have h1 : c ≤ g l (true, true) 4 - d l (true, true) 4 := hc ((true, true) : St) (4 : Fin 5)
    simpa [g, d] using h1

end Poor

namespace Superfluous

open Build

abbrev Law := Bool × Bool

noncomputable def g (l : Law) (_ : St) (b : Fin 5) : ℝ :=
  if b = 0 then (if l.1 then 9 else 10) else if b = 1 then (if l.1 = false ∧ l.2 = false then 8 else 10) else if b = 3 then (if l.2 then 20 else 40) else 10
noncomputable def d (l : Law) (_ : St) (b : Fin 5) : ℝ := if b = 2 ∧ l.2 = false then 8 else 0

def free (l : Law) (b : Fin 5) : Prop := ¬ (b = 0 ∧ l.1 = true)
def chk (l : Law) : Prop := l.2 = true

theorem hg (l s b) : 0 ≤ g l s b := by unfold g; split_ifs <;> norm_num
theorem hd (l s b) : 0 ≤ d l s b := by unfold d; split_ifs <;> norm_num

noncomputable abbrev acc : Contract Checks.TwoOffices.world := mk g d hg hd free chk

noncomputable abbrev fam : Family Checks.TwoOffices.world Law Unit := ⟨fun _ => acc, fun _ => id, {(true, true), (true, false)}⟩

noncomputable def N (_ : Unit) : Risks acc := coin g d hg hd free chk

def m (_ : Unit) (_ : acc.Law) (_ : Fin 5) (_ : (N ()).R) : Prop := False

theorem wf (l : Law) : welfareBy (N ()) (m ()) l = fun s b => g l s b - d l s b := byRisk_of_none fun _ _ h => h
theorem sf (l : Law) : sufferingBy (N ()) (m ()) l = fun s b => -d l s b := byRisk_of_none fun _ _ h => h

theorem lift_iff {z : Bool} {x : Checks.TwoOffices.world.Liberty} {e : Law} : ExactLift acc (true, z) (0 : Fin 5) x e ↔ e = (false, z) := by
  constructor
  · intro h
    have h1 : free e 0 := h.frees
    have h2 : chk e ↔ chk (true, z) := h.checks_eq () ()
    rcases e with ⟨_ | _, _ | _⟩ <;> cases z <;> simp_all [free, chk]
  · rintro rfl
    refine ⟨show free (false, z) 0 by simp [free], fun c y hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
    have hc : c ≠ (0 : Fin 5) := fun e => hn ⟨e, rfl⟩
    show free (false, z) c ↔ free (true, z) c
    simp [free, hc]

theorem judged_eq (compt : St → Fin 5 → Prop) (z : Bool) : judged acc compt (true, z) (false, z) (0 : Fin 5) = fun s b => g (false, z) s b - d (false, z) s b := by
  funext s c
  unfold judged
  split_ifs with h
  · rw [h.1]
    show max (g (false, z) s 0 - d (false, z) s 0) (g (true, z) s 0 - d (true, z) s 0) = _
    have : (9 : ℝ) ≤ 10 := by norm_num
    simp [g, d, this]
  · rfl

theorem passes_without (compt : St → Fin 5 → Prop) : StruckLift.FreedomTestS acc compt (true, false) := StruckLift.freedomTestS_iff_struck.2 fun b x hb e he _ => by
  have hb' : b = (0 : Fin 5) := (not_not.1 (show ¬ ¬ (b = 0 ∧ (true, false).1 = true) from hb)).1
  subst hb'
  obtain rfl := lift_iff.1 he
  rw [judged_eq]
  refine Eventually.of_forall fun T => ?_
  rw [value_mk]
  refine lt_of_lt_of_eq ?_ (value_mk T id fun s b => g (true, false) s b - d (true, false) s b).symm
  simp only [g, d, id]; table

theorem fails_with (compt : St → Fin 5 → Prop) : ¬ StruckLift.FreedomTestS acc compt (true, true) := fun h => by
  have h1 := StruckLift.freedomTestS_iff_struck.1 h (0 : Fin 5) () (show ¬ free (true, true) 0 by simp [free]) (false, true) (lift_iff.2 rfl) ⟨(false, true), trivial, .refl _⟩
  rw [judged_eq] at h1
  obtain ⟨T, hT⟩ := h1.exists
  rw [value_mk] at hT
  have hT := hT.trans_eq (value_mk T id fun s b => g (true, true) s b - d (true, true) s b)
  revert hT
  simp only [g, d, id]; table

theorem old_ban (compt : ∀ θ, (fam.C θ).State → Fin 5 → Prop) (t : ℝ) : (∀ b x, acc.free (true, true) b x ↔ acc.free (true, false) b x) ∧
    (∀ l S c, testsBy (N ()) (m ()) S (compt ()) c 2 l) ∧ SuperiorP acc (sufferingBy (N ()) (m ()) (true, true)) (sufferingBy (N ()) (m ()) (true, false)) ∧
    (∃ s b, welfareBy (N ()) (m ()) (true, false) s b < welfareBy (N ()) (m ()) (true, true) s b ∧ ∀ s' b', welfareBy (N ()) (m ()) (true, true) s' b' < welfareBy (N ()) (m ()) (true, false) s' b' →
      welfareBy (N ()) (m ()) (true, false) s b < welfareBy (N ()) (m ()) (true, true) s' b') ∧
    (∀ c, Floor acc c (true, false) → Floor acc c (true, true)) ∧ (true, false) ∈ pageOrder fam Set.univ N m compt t := by
  have h4 : ∃ s b, welfareBy (N ()) (m ()) (true, false) s b < welfareBy (N ()) (m ()) (true, true) s b ∧ ∀ s' b', welfareBy (N ()) (m ()) (true, true) s' b' < welfareBy (N ()) (m ()) (true, false) s' b' →
      welfareBy (N ()) (m ()) (true, false) s b < welfareBy (N ()) (m ()) (true, true) s' b' := by
    rw [wf, wf]
    refine ⟨(true, true), (2 : Fin 5), by simp [g, d], fun s b _ => ?_⟩
    show g (true, false) (true, true) 2 - d (true, false) (true, true) 2 < g (true, true) s b - d (true, true) s b
    fin_cases b <;> simp [g, d] <;> norm_num
  refine ⟨fun _ _ => Iff.rfl, fun _ _ _ => fun _ _ _ _ _ _ => Iff.rfl, ?_, h4, fun c => floor_of_unmarked (N := N ()) (m := m ()) (fun _ _ _ h => h) h4, ?_⟩
  · rw [sf, sf]
    refine superior_of (prefers fun s b => ?_) ?_
    · unfold d; split_ifs <;> simp_all
    · simp only [d]; table
  · refine stays_by_freedom (θ := ()) ⟨Or.inr rfl, fun k hk hb => ?_⟩ trivial (passes_without _) fun k hk e => ?_
    · rcases hk with rfl | hk
      · have h1 := hb.1 () trivial
        change PrefersP acc (welfareBy (N ()) (m ()) (true, true)) (welfareBy (N ()) (m ()) (true, false)) at h1
        rw [wf, wf] at h1
        exact not_prefers (by simp only [g, d]; table) h1
      · rw [Set.mem_singleton_iff.1 hk] at hb
        exact Family.Beats.irrefl hb
    · rcases hk.1 with rfl | hk
      · exact fails_with _
      · exact absurd hk e

end Superfluous

namespace Floors

open Build

noncomputable def g (l : Bool) (s : St) (b : Fin 5) : ℝ := if b = 0 then (if l then (if s.2 then 10 else 1) else 5) else if b = 2 then (if l then 20 else 40) else 5
noncomputable def d (l : Bool) (_ : St) (b : Fin 5) : ℝ := if b = 1 ∧ l = false then 1 else 0

theorem hg (l s b) : 0 ≤ g l s b := by unfold g; split_ifs <;> norm_num
theorem hd (l s b) : 0 ≤ d l s b := by unfold d; split_ifs <;> norm_num

noncomputable abbrev acc : Contract Checks.TwoOffices.world := mk g d hg hd

noncomputable abbrev fam : Family Checks.TwoOffices.world Bool Unit := ⟨fun _ => acc, fun _ => id, {true, false}⟩

noncomputable def N (_ : Unit) : Risks acc := coin g d hg hd (fun _ _ => True) fun _ => True

def m (_ : Unit) (_ : acc.Law) (b : Fin 5) (_ : (N ()).R) : Prop := b = 0

noncomputable def e (l : Bool) (b : Fin 5) : ℝ := if b = 0 then (if l then 11 / 2 else 5) else if b = 1 then (if l then 5 else 4) else if b = 2 then (if l then 20 else 40) else 5

theorem wf (l : Bool) : welfareBy (N ()) (m ()) l = fun _ b => e l b := by
  classical
  funext s b
  by_cases hb : b = 0
  · subst hb
    have cell : ∀ a : St, key (N ()) (m () l) (0 : Fin 5) a = key (N ()) (m () l) (0 : Fin 5) s ↔ a.1 = s.1 := fun a => by
      rw [cell_iff, conduct_iff]
      exact and_iff_left fun r hr => absurd rfl hr
    have h1 : (∑ a ∈ acc.states with key (N ()) (m () l) (0 : Fin 5) a = key (N ()) (m () l) (0 : Fin 5) s, acc.prob a * acc.welfare l a (0 : Fin 5)) = ∑ a : St, if a.1 = s.1 then (1 : ℝ) * (g l a 0 - d l a 0) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun a _ => if_congr (cell a) rfl rfl
    have h2 : (∑ a ∈ acc.states with key (N ()) (m () l) (0 : Fin 5) a = key (N ()) (m () l) (0 : Fin 5) s, acc.prob a) = ∑ a : St, if a.1 = s.1 then (1 : ℝ) else 0 := by
      rw [sum_filter]; exact sum_congr rfl fun a _ => if_congr (cell a) rfl rfl
    unfold welfareBy byRisk HybridRisk.cmean
    refine (congrArg₂ (· / ·) (Eq.trans (by congr!) h1) (Eq.trans (by congr!) h2)).trans ?_
    obtain ⟨i, x⟩ := s
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, g, d, e]
    cases i <;> cases l <;> simp <;> norm_num
  · refine (byRisk_of_not (fun r hr => hb hr) s).trans ?_
    show g l s b - d l s b = e l b
    fin_cases b <;> cases l <;> simp_all [g, d, e] ; norm_num

theorem sf (l : Bool) : sufferingBy (N ()) (m ()) l = fun s b => -d l s b := by
  funext s b
  exact (conduct_kept (fun _ _ _ => rfl) s).trans rfl

theorem averages_not_enough (compt : ∀ θ, (fam.C θ).State → Fin 5 → Prop) : (∀ l b x, acc.free l b x) ∧ (∀ l S c, testsBy (N ()) (m ()) S (compt ()) c 2 l) ∧
    SuperiorP acc (sufferingBy (N ()) (m ()) true) (sufferingBy (N ()) (m ()) false) ∧
    (∃ s b, welfareBy (N ()) (m ()) false s b < welfareBy (N ()) (m ()) true s b ∧ ∀ s' b', welfareBy (N ()) (m ()) true s' b' < welfareBy (N ()) (m ()) false s' b' → welfareBy (N ()) (m ()) false s b < welfareBy (N ()) (m ()) true s' b') ∧
    IsGreatest {c | ∃ l, Floor acc c l} 4 ∧ Floor acc 4 false ∧ ¬ Floor acc 4 true ∧ false ∈ pageOrder fam Set.univ N m compt 4 := by
  have f1 : Floor acc 4 false := fun s b => by
    show 4 ≤ g false s b - d false s b
    fin_cases b <;> simp [g, d] <;> norm_num
  have f2 : ∀ c, Floor acc c true → c ≤ 1 := fun c h => by
    have : c ≤ g true (true, false) 0 - d true (true, false) 0 := h ((true, false) : St) (0 : Fin 5)
    simpa [g, d] using this
  have f3 : ¬ Floor acc 4 true := fun h => by have := f2 4 h; norm_num at this
  refine ⟨fun _ _ _ => trivial, fun _ _ _ => fun _ _ _ _ _ _ => Iff.rfl, ?_, ?_, ⟨⟨false, f1⟩, ?_⟩, f1, f3, ?_⟩
  · rw [sf, sf]
    refine superior_of (prefers fun s b => ?_) ?_
    · unfold d; split_ifs <;> simp_all
    · simp only [d]; table
  · rw [wf, wf]
    refine ⟨(true, true), (1 : Fin 5), by simp [e]; norm_num, fun s b _ => ?_⟩
    show e false 1 < e true b
    fin_cases b <;> simp [e] <;> norm_num
  · rintro c ⟨_ | _, h⟩
    · have : c ≤ g false (true, false) 1 - d false (true, false) 1 := h ((true, false) : St) (1 : Fin 5)
      simp [g, d] at this
      linarith
    · linarith [f2 c h]
  · refine stays_by_floor ⟨Or.inr rfl, fun k hk hb => ?_⟩ ⟨(), trivial⟩ (fun _ _ => f1) fun k hk e => ?_
    · rcases hk with rfl | hk
      · have h1 := hb.1 () trivial
        change PrefersP acc (welfareBy (N ()) (m ()) true) (welfareBy (N ()) (m ()) false) at h1
        rw [wf, wf] at h1
        exact not_prefers (by simp only [Floors.e]; table) h1
      · rw [Set.mem_singleton_iff.1 hk] at hb
        exact Family.Beats.irrefl hb
    · rcases hk.1 with rfl | hk
      · exact fun h => f3 (h () trivial)
      · exact absurd hk e

end Floors

namespace Cautious

noncomputable def w (l s : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (![![5, 1, 6], ![1, 5, 6], ![3, 3, 6]] : Fin 3 → Fin 3 → ℝ) l s else 6

theorem w_nonneg (l s b) : 0 ≤ w l s b := by unfold w; split_ifs; fin_cases l <;> fin_cases s <;> simp; norm_num

noncomputable abbrev C : Contract Checks.TwoOffices.world := SmallTable.mk w

noncomputable def p : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]

theorem p_nonneg (θ s) : 0 ≤ p θ s := by fin_cases θ <;> fin_cases s <;> simp [p]

theorem floor0 (l : Fin 3) (k : ℝ) (hk : k ≤ 6) : FloorX C {0} p k l ↔ k ≤ (![5, 1, 3] : Fin 3 → ℝ) l := by
  constructor
  · intro h
    have : k ≤ w l 0 0 := h 0 (mem_singleton_self 0) (0 : Fin 3) (by simp [p]) (0 : Fin 5)
    fin_cases l <;> simpa [w] using this
  · intro h θ hθ s h0 b
    obtain rfl := mem_singleton.1 hθ
    show k ≤ w l s b
    have hs : s = (0 : Fin 3) := by change Fin 3 at s; fin_cases s <;> simp_all [p]
    subst hs
    unfold w
    split_ifs
    · fin_cases l <;> simpa using h
    · exact hk

theorem floor1 (l : Fin 3) (k : ℝ) (hk : k ≤ 6) : FloorX C {1} p k l ↔ k ≤ (![1, 5, 3] : Fin 3 → ℝ) l := by
  constructor
  · intro h
    have : k ≤ w l 1 0 := h 1 (mem_singleton_self 1) (1 : Fin 3) (by simp [p]) (0 : Fin 5)
    fin_cases l <;> simpa [w] using this
  · intro h θ hθ s h0 b
    obtain rfl := mem_singleton.1 hθ
    show k ≤ w l s b
    have hs : s = (1 : Fin 3) := by change Fin 3 at s; fin_cases s <;> simp_all [p]
    subst hs
    unfold w
    split_ifs
    · fin_cases l <;> simpa using h
    · exact hk

theorem across (l : Fin 3) (k : ℝ) (hk : k ≤ 6) : FloorAcross C Set.univ p k l ↔ k ≤ (![5, 1, 3] : Fin 3 → ℝ) l ∧ k ≤ (![1, 5, 3] : Fin 3 → ℝ) l := by
  rw [← floor0 l k hk, ← floor1 l k hk]
  refine ⟨fun h => ⟨h 0 trivial, h 1 trivial⟩, fun h θ _ => ?_⟩
  fin_cases θ
  exacts [h.1, h.2]

theorem others (l : Fin 3) (hl : l ≠ 2) : ¬ FloorAcross C Set.univ p 3 l := by
  rw [across l 3 (by norm_num)]
  fin_cases l
  · norm_num
  · norm_num
  · exact absurd rfl hl

theorem no_suffering (S : Set (Fin 3)) (θ : Fin 2) (l : Fin 3) : SufferingX C p S θ l := fun l' _ h => absurd h (not_supX_suffering (p_nonneg θ) fun s _ b => by
  show max (-(w l s b)) 0 ≤ max (-(w l' s b)) 0
  rw [max_eq_right (by linarith [w_nonneg l s b]), max_eq_right (by linarith [w_nonneg l' s b])])

theorem best_left (x : Fin 3) (hx : x ≠ 2) : x ∈ leftX C Set.univ p Set.univ := ⟨trivial, fun k _ hb => by
  by_cases e : k = x
  · subst e
    obtain ⟨_, θ, _, h⟩ := hb
    exact not_supX_self _ h
  · have h0 := hb.1 0 trivial
    have h1 := hb.1 1 trivial
    fin_cases x
    · have := (floor0 k 5 (by norm_num)).1 (floor_of_weak (p_nonneg 0) h0 ((floor0 0 5 (by norm_num)).2 (by simp)))
      fin_cases k <;> simp at this e ; norm_num at this
    · have := (floor1 k 5 (by norm_num)).1 (floor_of_weak (p_nonneg 1) h1 ((floor1 1 5 (by norm_num)).2 (by simp)))
      fin_cases k <;> simp at this e ; norm_num at this
    · exact hx rfl⟩

theorem numbers : IsGreatest {k | ∃ l ∈ (Set.univ : Set (Fin 3)), FloorAcross C Set.univ p k l} 3 ∧ leftX C Set.univ p Set.univ = Set.univ ∧
    eachX C Set.univ p (fun _ _ => True) (fun _ _ => True) 3 (leftX C Set.univ p Set.univ) = {(2 : Fin 3)} := by
  have m0 : FloorAcross C Set.univ p 3 (2 : Fin 3) := (across 2 3 (by norm_num)).2 (by simp)
  have at3 : ∃ θ ∈ (Set.univ : Set (Fin 2)), ∃ s : Fin 3, 0 < p θ s ∧ ∃ q : Fin 5, C.welfare (2 : Fin 3) s q = 3 := ⟨0, trivial, 0, by simp [p], 0, by show w 2 0 0 = 3; simp [w]⟩
  refine ⟨level_guaranteed (C := C) (mid := (2 : Fin 3)) trivial m0 at3 fun l _ hl => others l hl, Set.eq_univ_of_forall fun l => ?_,
    cautious_alone ⟨0, trivial⟩ (fun θ _ => p_nonneg θ) trivial m0 (fun l _ hl => others l hl) fun θ _ l _ i hi _ => ?_⟩
  · by_cases hl : l = 2
    · subst hl; exact cautious_left (fun θ _ => p_nonneg θ) trivial m0 fun l _ hl => others l hl
    · exact best_left l hl
  · fin_cases i
    exacts [no_suffering _ _ _, trivial, trivial, absurd rfl hi]

end Cautious

end Lex.WorthOnAverage
