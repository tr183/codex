import Lex.PairModels
import Lex.PairRule
import Lex.Sustainable

namespace Lex.LeniencyOrder

open Contract MinCascade Worlds Finset

set_option linter.unusedVariables false

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wL (u h d l : ℝ) (f : ℝ) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if f < d then (if s.2 then ![u - f, u - l, -h] else ![u - l, u - f, -h]) else ![0, 0, 0]

noncomputable abbrev cL (u h d l : ℝ) : Contract (pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Bool ℝ Unit (wL u h d l) (fun _ _ _ => ()) (fun _ _ => True)

variable {u h d l : ℝ}

theorem welfare_eq (f : ℝ) (s : Fin 3 × Bool) (b : Fin 3) :
    (cL (kd := kd) (hna := hna) u h d l).welfare f s b = wL u h d l f s b := rfl

theorem suffering_eq (f : ℝ) (s : Fin 3 × Bool) (b : Fin 3) :
    (cL (kd := kd) (hna := hna) u h d l).suffering f s b = max (-(wL u h d l f s b)) 0 := rfl

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (f : ℝ) :
    (cL (kd := kd) (hna := hna) u h d l).value T φ f =
      ∑ s : Fin 3 × Bool, (φ (wL u h d l f s 0) + φ (wL u h d l f s 1) + φ (wL u h d l f s 2)) :=
  mk3_value _ _ _ T φ f

theorem sum_committed {f : ℝ} (hf : f < d) (φ : ℝ → ℝ) :
    ∑ s : Fin 3 × Bool, (φ (wL u h d l f s 0) + φ (wL u h d l f s 1) + φ (wL u h d l f s 2)) =
      6 * (φ (u - f) + φ (u - l) + φ (-h)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_bool, wL, hf, ↓reduceIte]
  simp
  ring

theorem sum_deter {f : ℝ} (hf : d ≤ f) (φ : ℝ → ℝ) :
    ∑ s : Fin 3 × Bool, (φ (wL u h d l f s 0) + φ (wL u h d l f s 1) + φ (wL u h d l f s 2)) = 18 * φ 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_bool, wL, not_lt.2 hf, ↓reduceIte]
  simp
  ring

theorem freedom_all (compt : Fin 3 × Bool → Fin 3 → Prop) (lift : ℝ → Fin 3 → Unit → ℝ) (f : ℝ) :
    WeighedFreedomStrict (cL (kd := kd) (hna := hna) u h d l) compt lift f :=
  Contract.weighedFreedomStrict_of_free (C := cL (kd := kd) (hna := hna) u h d l) (l := f) fun _ _ => trivial

theorem rights_all (f : ℝ) : RightsTest (cL (kd := kd) (hna := hna) u h d l) f :=
  PairModels.rights_all (C := cL (kd := kd) (hna := hna) u h d l) (l := f) fun _ _ => trivial

variable {W : World} {C : Contract W}

theorem not_dom_of_all {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a : C.Law}
    (ha : ∀ P ∈ odTests C A S compt lift t, P a) (b : C.Law) : ¬ Dom (odTests C A S compt lift t) a b :=
  fun ⟨_, P, hP, _, hn⟩ => hn (ha P hP)

theorem dom_of_all {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}
    (hb : ∀ P ∈ odTests C A S compt lift t, P b) {P : C.Law → Prop} (hP : P ∈ odTests C A S compt lift t)
    (ha : ¬ P a) : Dom (odTests C A S compt lift t) a b :=
  ⟨fun Q hQ _ => hb Q hQ, P, hP, hb P hP, ha⟩

theorem dom_iff_suff {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}
    (hfr : ∀ l, WeighedFreedomStrict C compt lift l) (hr : ∀ l, RightsTest C l)
    (hfl : ∀ a ∈ S, ∀ b ∈ S, (Floor C t a ↔ Floor C t b)) {a b : C.Law} (ha : a ∈ S) (hb : b ∈ S) :
    Dom (odTests C A S compt lift t) a b ↔ (SufferingTest C A S b ∧ ¬ SufferingTest C A S a) := by
  constructor
  · rintro ⟨h1, P, hP, hPb, hPa⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact ⟨hPb, hPa⟩
    · exact absurd (hfr a) hPa
    · exact absurd (hr a) hPa
    · exact absurd ((hfl a ha b hb).2 hPb) hPa
  · rintro ⟨hb', ha'⟩
    refine ⟨fun P hP hPa => ?_, _, (PairModels.mem_odTests C).2 (Or.inl rfl), hb', ha'⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact absurd hPa ha'
    · exact hfr b
    · exact hr b
    · exact (hfl a ha b hb).1 hPa

theorem od_of_suff {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ}
    (hfr : ∀ l, WeighedFreedomStrict C compt lift l) (hr : ∀ l, RightsTest C l)
    (hfl : ∀ a ∈ S, ∀ b ∈ S, (Floor C t a ↔ Floor C t b)) (a : C.Law) :
    a ∈ OrderOfDecision C A S compt lift t ↔
      a ∈ S ∧ (SufferingTest C A S a ∨ ∀ b ∈ S, ¬ SufferingTest C A S b) := by
  rw [Contract.mem_orderOfDecision_iff]
  constructor
  · rintro ⟨ha, hnd⟩
    refine ⟨ha, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨hna', b, hb, hsb⟩ := hn
    exact hnd b hb ((dom_iff_suff hfr hr hfl ha hb).2 ⟨hsb, hna'⟩)
  · rintro ⟨ha, hs⟩
    refine ⟨ha, fun b hb hd => ?_⟩
    have := (dom_iff_suff hfr hr hfl ha hb).1 hd
    rcases hs with hs | hs
    · exact this.2 hs
    · exact hs b hb this.1

variable {S : Set ℝ}

theorem wL_deter {f : ℝ} (hf : d ≤ f) (s : Fin 3 × Bool) (b : Fin 3) : wL u h d l f s b = 0 := by
  simp only [wL, not_lt.2 hf, ↓reduceIte]
  fin_cases b <;> rfl

theorem suffering_nonneg (f : ℝ) (s : Fin 3 × Bool) (b : Fin 3) :
    0 ≤ (cL (kd := kd) (hna := hna) u h d l).suffering f s b := by
  rw [suffering_eq]; exact le_max_right _ _

theorem suffering_deter {f : ℝ} (hf : d ≤ f) (s : Fin 3 × Bool) (b : Fin 3) :
    (cL (kd := kd) (hna := hna) u h d l).suffering f s b = 0 := by
  rw [suffering_eq, wL_deter hf]; simp

theorem suff_deter {f : ℝ} (hf : d ≤ f) :
    SufferingTest (cL (kd := kd) (hna := hna) u h d l) id S f :=
  PairModels.suff_pass fun l' _ s x => by rw [suffering_deter hf]; exact suffering_nonneg l' s x

theorem floor_deter {f : ℝ} (hf : d ≤ f) : Floor (cL (kd := kd) (hna := hna) u h d l) 0 f :=
  fun s b => by rw [welfare_eq, wL_deter hf]

theorem wL_victim {f : ℝ} (hf : f < d) (s : Fin 3 × Bool) : wL u h d l f s 2 = -h := by
  rcases s with ⟨j, z⟩
  simp only [wL, hf, ↓reduceIte]
  cases z <;> simp

theorem not_floor_committed (hh : 0 < h) {f : ℝ} (hf : f < d) :
    ¬ Floor (cL (kd := kd) (hna := hna) u h d l) 0 f := fun hfl => by
  have := hfl (0, true) 2
  rw [welfare_eq, wL_victim hf] at this
  linarith

theorem not_suff_committed (hh : 0 < h) {f f₀ : ℝ} (hf : f < d) (hf₀ : d ≤ f₀) (h₀ : f₀ ∈ S) :
    ¬ SufferingTest (cL (kd := kd) (hna := hna) u h d l) id S f := by
  refine PairModels.suff_fail h₀ (fun s x => by rw [suffering_deter hf₀]; exact suffering_nonneg f s x)
    ⟨(0, true), 2, by rw [suffering_deter hf₀, suffering_eq, wL_victim hf, neg_neg, max_eq_left hh.le]; exact hh⟩ ?_
  intro hp
  obtain ⟨T, hT⟩ := (hp.apply _ (chooser_min 0)).exists
  have e1 := sum_committed (u := u) (h := h) (l := l) hf (fun x => min x 0)
  have e2 := sum_deter (u := u) (h := h) (l := l) hf₀ (fun x => min x 0)
  rw [← PairModels.value_eq_valueP, ← PairModels.value_eq_valueP, value_eq, value_eq] at hT
  rw [e1, e2] at hT
  have h1 : min (u - f) 0 ≤ 0 := min_le_right _ _
  have h2 : min (u - l) 0 ≤ 0 := min_le_right _ _
  have h3 : min (-h) (0 : ℝ) = -h := min_eq_left (by linarith)
  simp only [min_self, h3] at hT
  linarith

theorem sustainable_deter (hh : 0 < h) (hex : ∃ f ∈ S, d ≤ f) :
    Sustainable.SustainableOn (cL (kd := kd) (hna := hna) u h d l) S 0 := by
  obtain ⟨f₀, h₀, hd₀⟩ := hex
  refine ⟨⟨f₀, h₀, floor_deter hd₀⟩, fun f _ t' hfl => ?_⟩
  have := hfl (0, true) 2
  rw [welfare_eq] at this
  by_cases hf : f < d
  · rw [wL_victim hf] at this; linarith
  · rw [wL_deter (not_lt.1 hf)] at this; exact this

theorem od_deter (hh : 0 < h) (hex : ∃ f ∈ S, d ≤ f) (compt : Fin 3 × Bool → Fin 3 → Prop)
    (lift : ℝ → Fin 3 → Unit → ℝ) {t : ℝ}
    (ht : Sustainable.SustainableOn (cL (kd := kd) (hna := hna) u h d l) S t) :
    OrderOfDecision (cL (kd := kd) (hna := hna) u h d l) id S compt lift t = {f | f ∈ S ∧ d ≤ f} := by
  have ht0 : t = 0 := ht.unique (sustainable_deter hh hex)
  subst ht0
  obtain ⟨f₀, h₀, hd₀⟩ := hex
  have hall : ∀ f, d ≤ f → ∀ P ∈ odTests (cL (kd := kd) (hna := hna) u h d l) id S compt lift 0, P f := by
    intro f hf P hP
    rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
    · exact suff_deter hf
    · exact freedom_all compt lift f
    · exact rights_all f
    · exact floor_deter hf
  ext f
  rw [Contract.mem_orderOfDecision_iff]
  constructor
  · rintro ⟨hf, hnd⟩
    refine ⟨hf, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnd f₀ h₀ (dom_of_all (hall f₀ hd₀) ((PairModels.mem_odTests _).2 (Or.inl rfl))
      (not_suff_committed hh hlt hd₀ h₀))
  · rintro ⟨hf, hdf⟩
    exact ⟨hf, fun b _ => not_dom_of_all (hall f hdf) b⟩

theorem suffering_committed {f : ℝ} (hf : f < d) (s : Fin 3 × Bool) (b : Fin 3) :
    (cL (kd := kd) (hna := hna) u h d l).suffering f s b =
      max (-((if s.2 then ![u - f, u - l, -h] else ![u - l, u - f, -h]) b)) 0 := by
  rw [suffering_eq]; simp only [wL, hf, ↓reduceIte]

theorem suff_le_of {f f' : ℝ} (hf : f < d) (hf' : f' < d) (hm : max (f - u) 0 ≤ max (f' - u) 0)
    (s : Fin 3 × Bool) (b : Fin 3) :
    (cL (kd := kd) (hna := hna) u h d l).suffering f s b ≤ (cL (kd := kd) (hna := hna) u h d l).suffering f' s b := by
  rw [suffering_committed hf, suffering_committed hf']
  have e1 : -(u - f) = f - u := by ring
  have e2 : -(u - f') = f' - u := by ring
  rcases s with ⟨j, z⟩
  cases z <;> fin_cases b <;> simp [e1, e2, hm]

theorem floor_committed_iff {f : ℝ} (hf : f < d) (hfl : f ≤ l) (t : ℝ) :
    Floor (cL (kd := kd) (hna := hna) u h d l) t f ↔ t ≤ u - l ∧ t ≤ -h := by
  constructor
  · intro H
    have a := H (0, false) 0
    have b := H (0, false) 2
    rw [welfare_eq] at a b
    simp only [wL, hf, ↓reduceIte] at a b
    exact ⟨by simpa using a, by simpa using b⟩
  · rintro ⟨h1, h2⟩ s b
    rw [welfare_eq]
    simp only [wL, hf, ↓reduceIte]
    rcases s with ⟨j, z⟩
    cases z <;> fin_cases b <;> simp <;> linarith

theorem suff_iff_committed (hS : ∀ f ∈ S, f < d) {f : ℝ} (hf : f ∈ S) :
    SufferingTest (cL (kd := kd) (hna := hna) u h d l) id S f ↔ (f ≤ u ∨ ∀ f' ∈ S, f ≤ f') := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    obtain ⟨hu, f', hf', hlt⟩ := hn
    refine PairModels.suff_fail hf'
      (suff_le_of (hS f' hf') (hS f hf) (max_le_max (by linarith) le_rfl))
      ⟨(0, true), (0 : Fin 3), ?_⟩ (PairModels.not_excused_of_util (Filter.Eventually.of_forall fun T => ?_)) H
    · rw [suffering_committed (hS f' hf'), suffering_committed (hS f hf)]
      show max (-(u - f')) 0 < max (-(u - f)) 0
      rw [show -(u - f) = f - u by ring, show -(u - f') = f' - u by ring, max_eq_left (by linarith : (0:ℝ) ≤ f - u)]
      exact max_lt (by linarith) (by linarith)
    · rw [value_eq, value_eq, sum_committed (hS f hf), sum_committed (hS f' hf')]
      simp only [id]
      linarith
  · intro H
    refine PairModels.suff_pass fun f' hf' s x => suff_le_of (hS f hf) (hS f' hf') ?_ s x
    rcases H with H | H
    · rw [max_eq_right (by linarith : f - u ≤ 0)]; exact le_max_right _ _
    · exact max_le_max (by linarith [H f' hf']) le_rfl

theorem od_committed_pass (hS : ∀ f ∈ S, f < d) (hl : ∀ f ∈ S, f ≤ l)
    (hP : ∃ f ∈ S, f ≤ u ∨ ∀ f' ∈ S, f ≤ f') (compt : Fin 3 × Bool → Fin 3 → Prop)
    (lift : ℝ → Fin 3 → Unit → ℝ) (t : ℝ) :
    OrderOfDecision (cL (kd := kd) (hna := hna) u h d l) id S compt lift t =
      {f | f ∈ S ∧ (f ≤ u ∨ ∀ f' ∈ S, f ≤ f')} := by
  have hfl : ∀ a ∈ S, ∀ b ∈ S, (Floor (cL (kd := kd) (hna := hna) u h d l) t a ↔
      Floor (cL (kd := kd) (hna := hna) u h d l) t b) := fun a ha b hb => by
    rw [floor_committed_iff (hS a ha) (hl a ha), floor_committed_iff (hS b hb) (hl b hb)]
  ext f
  rw [od_of_suff (freedom_all compt lift) rights_all hfl]
  obtain ⟨f₀, h₀, hp₀⟩ := hP
  constructor
  · rintro ⟨hf, hs | hs⟩
    · exact ⟨hf, (suff_iff_committed hS hf).1 hs⟩
    · exact absurd ((suff_iff_committed hS h₀).2 hp₀) (hs f₀ h₀)
  · rintro ⟨hf, hp⟩
    exact ⟨hf, Or.inl ((suff_iff_committed hS hf).2 hp)⟩

theorem od_committed_none (hS : ∀ f ∈ S, f < d) (hl : ∀ f ∈ S, f ≤ l)
    (hN : ∀ f ∈ S, u < f ∧ ∃ f' ∈ S, f' < f) (compt : Fin 3 × Bool → Fin 3 → Prop)
    (lift : ℝ → Fin 3 → Unit → ℝ) (t : ℝ) :
    OrderOfDecision (cL (kd := kd) (hna := hna) u h d l) id S compt lift t = S := by
  have hfl : ∀ a ∈ S, ∀ b ∈ S, (Floor (cL (kd := kd) (hna := hna) u h d l) t a ↔
      Floor (cL (kd := kd) (hna := hna) u h d l) t b) := fun a ha b hb => by
    rw [floor_committed_iff (hS a ha) (hl a ha), floor_committed_iff (hS b hb) (hl b hb)]
  ext f
  rw [od_of_suff (freedom_all compt lift) rights_all hfl]
  refine ⟨fun h => h.1, fun hf => ⟨hf, Or.inr fun b hb hs => ?_⟩⟩
  obtain ⟨hu, f', hf', hlt⟩ := hN b hb
  rcases (suff_iff_committed hS hb).1 hs with h1 | h1
  · linarith
  · linarith [h1 f' hf']

theorem lower_superior {f f' : ℝ} (hf : f < d) (hf' : f' < d) (hlt : f' < f) :
    (cL (kd := kd) (hna := hna) u h d l).Superior f' f := by
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  · rw [value_eq, value_eq, sum_committed hf, sum_committed hf']
    have := hφ.1 (show u - f ≤ u - f' by linarith)
    linarith
  · rw [value_eq, value_eq, sum_committed hf, sum_committed hf']
    simp only [id]
    linarith

def lenRange (q S₀ l : ℝ) : Set ℝ := {f | 0 ≤ f ∧ 2 * (q * S₀) - l < f ∧ f < q * S₀}

open Classical in

theorem r22_od {q S₀ g : ℝ} (hh : 0 < h) (compt : Fin 3 × Bool → Fin 3 → Prop) (lift : ℝ → Fin 3 → Unit → ℝ)
    {t : ℝ} (ht : Sustainable.SustainableOn (cL (kd := kd) (hna := hna) g h (2 * g - l) l) (lenRange q S₀ l) t) :
    OrderOfDecision (cL (kd := kd) (hna := hna) g h (2 * g - l) l) id (lenRange q S₀ l) compt lift t =
      if ∃ f ∈ lenRange q S₀ l, 2 * g - l ≤ f then {f | f ∈ lenRange q S₀ l ∧ 2 * g - l ≤ f} else lenRange q S₀ l := by
  split_ifs with hex
  · exact od_deter hh hex compt lift ht
  · push Not at hex
    have hl : ∀ f ∈ lenRange q S₀ l, f ≤ l := fun f hf => by
      obtain ⟨_, h1, h2⟩ := hf; linarith
    have hP : ∃ f ∈ lenRange q S₀ l, f ≤ g ∨ ∀ f' ∈ lenRange q S₀ l, f ≤ f' := by
      obtain ⟨f₀, h₀⟩ := ht.1
      exact ⟨f₀, h₀.1, Or.inl (by
        obtain ⟨_, h1, h2⟩ := h₀.1
        have := hex f₀ h₀.1
        by_cases hgl : g ≤ l
        · linarith
        · linarith)⟩
    rw [od_committed_pass hex hl hP compt lift t]
    ext f
    refine ⟨fun h => h.1, fun hf => ⟨hf, Or.inl ?_⟩⟩
    have := hex f hf
    obtain ⟨_, h1, h2⟩ := hf
    by_cases hgl : g ≤ l
    · linarith
    · linarith

open Classical in

theorem r22_od_nogain {q S₀ : ℝ} (hqS : 0 < q * S₀) (hS : ∀ f ∈ lenRange q S₀ l, f < d)
    (compt : Fin 3 × Bool → Fin 3 → Prop) (lift : ℝ → Fin 3 → Unit → ℝ) (t : ℝ) :
    OrderOfDecision (cL (kd := kd) (hna := hna) 0 h d l) id (lenRange q S₀ l) compt lift t =
      if 2 * (q * S₀) < l then {0} else lenRange q S₀ l := by
  have hl : ∀ f ∈ lenRange q S₀ l, f ≤ l := fun f hf => by
    obtain ⟨_, h1, h2⟩ := hf; linarith
  split_ifs with hlt
  · have h0 : (0 : ℝ) ∈ lenRange q S₀ l := ⟨le_rfl, by linarith, hqS⟩
    rw [od_committed_pass hS hl ⟨0, h0, Or.inl le_rfl⟩ compt lift t]
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, h1 | h1⟩
      · exact le_antisymm h1 hf.1
      · exact le_antisymm (h1 0 h0) hf.1
    · rintro rfl
      exact ⟨h0, Or.inl le_rfl⟩
  · push Not at hlt
    refine od_committed_none hS hl (fun f hf => ?_) compt lift t
    obtain ⟨h0, h1, h2⟩ := hf
    refine ⟨by linarith, (2 * (q * S₀) - l + f) / 2, ⟨by linarith, by linarith, by linarith⟩, by linarith⟩

theorem record_kept (compt : Fin 3 × Bool → Fin 3 → Prop) (lift : ℝ → Fin 3 → Unit → ℝ) {t : ℝ}
    (ht : Sustainable.SustainableOn (cL (kd := kd) (hna := hna) 6 1 (2 * 6 - 9) 9) (lenRange (1 / 2) 10 9) t) :
    OrderOfDecision (cL (kd := kd) (hna := hna) 6 1 (2 * 6 - 9) 9) id (lenRange (1 / 2) 10 9) compt lift t =
      {f | 3 ≤ f ∧ f < 5} := by
  have hx : ∃ f ∈ lenRange (1 / 2) 10 9, 2 * 6 - 9 ≤ f :=
    ⟨4, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  rw [r22_od one_pos compt lift ht]
  simp only [hx, ↓reduceIte]
  ext f
  simp only [lenRange, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, _, h2⟩, h3⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩

theorem record_range : lenRange (1 / 2) 10 9 = {f | 1 < f ∧ f < 5} := by
  ext f
  simp only [lenRange, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩

end Lex.LeniencyOrder
