import Lex.ResidueRules2
import Lex.Step1Veiled
import Lex.VeilRobust
import Lex.BurdensFunds
import Lex.Remedies

namespace Lex
namespace NydKrCourts

open Finset Filter Contract

section Records

variable {W : World} {C : Contract W}

theorem vPrefers_of_records {R : Type*} [DecidableEq R] {l l' : C.Law} {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b) (rec : C.State → R)
    (h : ∀ r, ∀ φ, Chooser φ →
      ∑ s ∈ C.states.filter (fun s => rec s = r), ∑ b ∈ A,
          C.prob s * C.chance b * φ (Step1Veiled.negS C l' s b) ≤
        ∑ s ∈ C.states.filter (fun s => rec s = r), ∑ b ∈ A,
          C.prob s * C.chance b * φ (Step1Veiled.negS C l s b)) :
    Step1Veiled.VPrefers C l l' := by
  rw [Step1Veiled.vPrefers_iff_aval hA]
  intro φ hφ
  unfold Step1Veiled.aval
  rw [← Finset.sum_fiberwise_of_maps_to (s := C.states) (t := C.states.image rec) (g := rec)
      (fun s hs => Finset.mem_image_of_mem rec hs),
    ← Finset.sum_fiberwise_of_maps_to (s := C.states) (t := C.states.image rec) (g := rec)
      (fun s hs => Finset.mem_image_of_mem rec hs)]
  exact Finset.sum_le_sum fun r _ => h r φ hφ

theorem not_vSuperior_of_vPrefers {l l' : C.Law} (h : Step1Veiled.VPrefers C l l') :
    ¬ Step1Veiled.VSuperior C l' l := by
  unfold Step1Veiled.VPrefers PrefersP at h
  unfold Step1Veiled.VSuperior SuperiorP
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, h1, h2⟩ := (h.and hlt).exists
  have := h1 φ hφ
  linarith

open ResidueRules2

theorem class_acquit {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ r ∈ S, 0 ≤ w r) (K q D : ι → ℝ) (n : ℕ)
    (hINV1 : ∀ r ∈ S, q r ≤ 1) (hK : ∀ r ∈ S, 0 ≤ K r) (hsized : ∀ r ∈ S, K r ≤ D r)
    {c : ℝ → ℝ} (hc : Monotone c) :
    ∑ r ∈ S, w r * acquitCostDeep c (K r) (q r) n ≤ ∑ r ∈ S, w r * convictCost c (D r) n :=
  Finset.sum_le_sum fun r hr =>
    mul_le_mul_of_nonneg_left (deep_acquit_of_le hc (hINV1 r hr) (hK r hr) (hsized r hr)) (hw r hr)

theorem class_linear_iff {ι : Type*} (S : Finset ι) (w : ι → ℝ) (K q D : ι → ℝ) (n : ℕ) :
    ∑ r ∈ S, w r * convictCost id (D r) n < ∑ r ∈ S, w r * acquitCostDeep id (K r) (q r) n ↔
      ∑ r ∈ S, w r * D r < ∑ r ∈ S, w r * (q r * K r) := by
  have e1 : ∀ r, convictCost id (D r) n = D r := fun r => by simp [convictCost]
  have e2 : ∀ r, acquitCostDeep id (K r) (q r) n = q r * K r := fun r => by simp [acquitCostDeep]
  simp only [e1, e2]

theorem class_example :
    ¬ (∑ _r : Fin 2, (1 : ℝ) * convictCost id 1 1 < ∑ r : Fin 2, (1 : ℝ) * acquitCostDeep id 1 (![3/2, 1/4] r) 1) ∧
      convictCost id 1 1 < acquitCostDeep id 1 (3/2) 1 := by
  simp [convictCost, acquitCostDeep, Fin.sum_univ_two]
  norm_num

end Records

section Detention

open Classical

variable {W : World}

open Classical in

structure Detention (C : Contract W) where
  debtor : W.Being
  creditor : W.Being
  ne : creditor ≠ debtor
  release : C.Law
  cont : C.Law
  wD : ℝ
  wK : ℝ
  D : ℝ
  V : ℝ
  D_pos : 0 < D
  V_pos : 0 < V
  comply : C.State → Prop
  chance_eq : C.chance creditor = C.chance debtor
  rel_d : ∀ s, C.welfare release s debtor = wD
  cont_d : ∀ s, C.welfare cont s debtor = wD - D
  rel_k : ∀ s, C.welfare release s creditor = wK - V
  cont_k : ∀ s, C.welfare cont s creditor = wK - if comply s then 0 else V
  other : ∀ s b, b ≠ creditor → b ≠ debtor → C.welfare release s b = C.welfare cont s b

namespace Detention

variable {C : Contract W} (K : Detention C)

open Classical in

noncomputable def m : ℝ := ∑ s ∈ C.states.filter K.comply, C.prob s

noncomputable def P (_K : Detention C) : ℝ := ∑ s ∈ C.states, C.prob s

theorem m_le_P : K.m ≤ K.P :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le

theorem outside : ∀ s b, b ∉ ({K.creditor, K.debtor} : Finset W.Being) →
    C.welfare K.release s b = C.welfare K.cont s b := by
  intro s b hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact K.other s b hb.1 hb.2

open Classical in

theorem delta_eq (φ : ℝ → ℝ) :
    Contract.delta C {K.creditor, K.debtor} φ K.release K.cont =
      C.chance K.debtor * (K.P * (φ K.wD - φ (K.wD - K.D)) + K.m * (φ (K.wK - K.V) - φ K.wK)) := by
  unfold Contract.delta
  have hs : ∀ s, ∑ b ∈ ({K.creditor, K.debtor} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare K.release s b) - φ (C.welfare K.cont s b)) =
      C.chance K.debtor * ((if K.comply s then C.prob s * (φ (K.wK - K.V) - φ K.wK) else 0) +
        C.prob s * (φ K.wD - φ (K.wD - K.D))) := by
    intro s
    rw [Finset.sum_pair K.ne, K.rel_k, K.cont_k, K.rel_d, K.cont_d, K.chance_eq]
    split_ifs
    · simp only [sub_zero]; ring
    · ring
  rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul]
  unfold m P
  ring

theorem release_prefers_iff (hm : 0 < K.m) (hord : K.wD ≤ K.wK - K.V) :
    C.Prefers K.release K.cont ↔ K.m * K.V ≤ K.P * K.D := by
  have hP : 0 < K.P := lt_of_lt_of_le hm K.m_le_P
  have key := VeilRobust.pd_band_iff (c₁ := K.m) (c₂ := K.P) (h := K.wK) (l := K.wD - K.D) (d := K.V)
    (g := K.D) hm hP K.V_pos K.D_pos (by linarith)
  rw [show K.wD - K.D + K.D = K.wD by ring] at key
  rw [← key, BurdensFunds.prefers_iff_delta _ K.outside]
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  rw [K.delta_eq φ, mul_nonneg_iff_of_pos_left (C.chance_pos _)]
  constructor <;> intro h <;> linarith

theorem release_superior (hm : 0 < K.m) (hord : K.wD ≤ K.wK - K.V) (hlt : K.m * K.V < K.P * K.D)
    (hrel : K.release ∈ C.feasible) : C.Superior K.release K.cont ∧ ¬ C.Justified K.cont := by
  have hpref := (K.release_prefers_iff hm hord).2 hlt.le
  have hid : 0 < Contract.delta C {K.creditor, K.debtor} id K.release K.cont := by
    rw [K.delta_eq id]
    simp only [id]
    have : 0 < K.P * (K.wD - (K.wD - K.D)) + K.m * (K.wK - K.V - K.wK) := by nlinarith
    exact mul_pos (C.chance_pos _) this
  have hsup : C.Superior K.release K.cont :=
    ⟨hpref, id, chooser_id, (Contract.eventually_value_sub _ K.outside id).mono fun _ hT => by linarith⟩
  exact ⟨hsup, Contract.not_justified_of_superior hrel hsup⟩

theorem release_eventually {π₀ ρ : ℝ} (h0 : 0 ≤ π₀) (h1 : π₀ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (mt : ℕ → ℝ) (hmt : ∀ t, mt t = K.P * (Remedies.post π₀ ρ t * ρ)) (hP : 0 < K.P) :
    ∃ T : ℕ, ∀ t, T ≤ t → mt t * K.V < K.P * K.D := by
  obtain ⟨T, hT⟩ := Remedies.coercion_ends h0 h1 hρ0 hρ1 K.V_pos.le K.D_pos
  refine ⟨T, fun t ht => ?_⟩
  rw [hmt t]
  have := hT t ht
  have e : K.P * (Remedies.post π₀ ρ t * ρ) * K.V = K.P * (Remedies.post π₀ ρ t * ρ * K.V) := by ring
  rw [e]
  exact mul_lt_mul_of_pos_left this hP

end Detention

end Detention

section Hearings

open Classical

variable {W : World}

open Classical in

structure HearingMenu (C : Contract W) (X : Type*) where
  party : W.Being
  payer : W.Being
  ne : party ≠ payer
  law : X → C.Law
  w : ℝ
  wP : ℝ
  L : ℝ
  L_pos : 0 < L
  cost : X → ℝ
  wrong : X → C.State → Prop
  wel_party : ∀ x s, C.welfare (law x) s party = w - if wrong x s then L else 0
  wel_payer : ∀ x s, C.welfare (law x) s payer = wP - cost x
  other : ∀ x y s b, b ≠ party → b ≠ payer → C.welfare (law x) s b = C.welfare (law y) s b

namespace HearingMenu

variable {C : Contract W} {X : Type*} (H : HearingMenu C X)

open Classical in

noncomputable def err (x : X) : ℝ := ∑ s ∈ C.states.filter (H.wrong x), C.prob s

noncomputable def P (_H : HearingMenu C X) : ℝ := ∑ s ∈ C.states, C.prob s

def Progressive : Prop := ∀ x, H.w ≤ H.wP - H.cost x

def Beats (y x : X) : Prop :=
  (H.cost y ≤ H.cost x ∧ H.err y ≤ H.err x ∧ (H.cost y < H.cost x ∨ H.err y < H.err x)) ∨
    (H.cost x < H.cost y ∧ H.err y < H.err x ∧
      C.chance H.payer * H.P * (H.cost y - H.cost x) ≤ C.chance H.party * (H.err x - H.err y) * H.L)

theorem outside (x y : X) : ∀ s b, b ∉ ({H.party, H.payer} : Finset W.Being) →
    C.welfare (H.law y) s b = C.welfare (H.law x) s b := by
  intro s b hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact H.other y x s b hb.1 hb.2

open Classical in
theorem party_sum (x : X) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (H.w - if H.wrong x s then H.L else 0) =
      H.P * φ H.w - H.err x * (φ H.w - φ (H.w - H.L)) := by
  have e : ∀ s, C.prob s * φ (H.w - if H.wrong x s then H.L else 0) =
      C.prob s * φ H.w - (if H.wrong x s then C.prob s * (φ H.w - φ (H.w - H.L)) else 0) := by
    intro s
    split_ifs
    · ring
    · simp
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_mul,
    ← Finset.sum_mul]
  rfl

open Classical in

theorem delta_eq (x y : X) (φ : ℝ → ℝ) :
    Contract.delta C {H.party, H.payer} φ (H.law y) (H.law x) =
      C.chance H.party * ((H.err x - H.err y) * (φ H.w - φ (H.w - H.L))) +
        C.chance H.payer * H.P * (φ (H.wP - H.cost y) - φ (H.wP - H.cost x)) := by
  unfold Contract.delta
  have hs : ∀ s, ∑ b ∈ ({H.party, H.payer} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare (H.law y) s b) - φ (C.welfare (H.law x) s b)) =
      C.chance H.party * (C.prob s * φ (H.w - if H.wrong y s then H.L else 0) -
          C.prob s * φ (H.w - if H.wrong x s then H.L else 0)) +
        C.chance H.payer * C.prob s * (φ (H.wP - H.cost y) - φ (H.wP - H.cost x)) := by
    intro s
    rw [Finset.sum_pair H.ne, H.wel_party, H.wel_party, H.wel_payer, H.wel_payer]
    ring
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    H.party_sum y, H.party_sum x]
  have e2 : ∑ s ∈ C.states, C.chance H.payer * C.prob s * (φ (H.wP - H.cost y) - φ (H.wP - H.cost x)) =
      C.chance H.payer * H.P * (φ (H.wP - H.cost y) - φ (H.wP - H.cost x)) := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e2]
  ring

theorem superior_iff (hPF : H.Progressive) (hP : 0 < H.P) (x y : X) :
    C.Superior (H.law y) (H.law x) ↔ H.Beats y x := by
  have cA := C.chance_pos H.party
  have cP := C.chance_pos H.payer
  have hL := H.L_pos
  rw [BurdensFunds.superior_iff_delta _ (H.outside x y)]
  simp only [H.delta_eq x y]

  have hmin : ∀ z, min (H.wP - H.cost z) H.w = H.w := fun z => min_eq_right (hPF z)
  have hcaut : C.chance H.party * ((H.err x - H.err y) * (min H.w H.w - min (H.w - H.L) H.w)) +
      C.chance H.payer * H.P * (min (H.wP - H.cost y) H.w - min (H.wP - H.cost x) H.w) =
      C.chance H.party * ((H.err x - H.err y) * H.L) := by
    rw [hmin, hmin, min_self, min_eq_left (by linarith)]
    ring
  constructor
  · rintro ⟨hall, φ, hφ, hpos⟩
    have hu := hall id chooser_id
    have hc := hall (fun z => min z H.w) (chooser_min _)
    simp only [id] at hu
    rw [hcaut] at hc
    have hee : H.err y ≤ H.err x := by
      have := (mul_nonneg_iff_of_pos_left cA).1 hc
      have := (mul_nonneg_iff_of_pos_right hL).1 this
      linarith
    rcases le_or_gt (H.cost y) (H.cost x) with hcost | hcost
    · left
      refine ⟨hcost, hee, ?_⟩
      by_contra hne
      push_neg at hne
      have ec : H.cost y = H.cost x := le_antisymm hcost hne.1
      have ee : H.err y = H.err x := le_antisymm hee hne.2
      rw [ec, ee] at hpos
      simp at hpos
    · right
      have hband : C.chance H.payer * H.P * (H.cost y - H.cost x) ≤
          C.chance H.party * (H.err x - H.err y) * H.L := by nlinarith
      refine ⟨hcost, ?_, hband⟩
      by_contra hne
      push_neg at hne
      have h1 : 0 < C.chance H.payer * H.P * (H.cost y - H.cost x) :=
        mul_pos (mul_pos cP hP) (by linarith)
      have h2 : C.chance H.party * (H.err x - H.err y) * H.L ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos cA.le (by linarith)) hL.le
      linarith
  · rintro (⟨hcost, hee, hstrict⟩ | ⟨hcost, hee, hband⟩)
    · refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
      · have h1 : 0 ≤ φ H.w - φ (H.w - H.L) := sub_nonneg.2 (hφ.1 (by linarith))
        have h2 : 0 ≤ φ (H.wP - H.cost y) - φ (H.wP - H.cost x) := sub_nonneg.2 (hφ.1 (by linarith))
        have := mul_nonneg cA.le (mul_nonneg (sub_nonneg.2 hee) h1)
        have := mul_nonneg (mul_nonneg cP.le hP.le) h2
        linarith
      · simp only [id]
        rcases hstrict with h | h
        · have := mul_pos (mul_pos cP hP) (show 0 < H.wP - H.cost y - (H.wP - H.cost x) by linarith)
          have := mul_nonneg cA.le (mul_nonneg (sub_nonneg.2 hee) (show 0 ≤ H.w - (H.w - H.L) by linarith))
          linarith
        · have := mul_pos cA (mul_pos (sub_pos.2 h) (show 0 < H.w - (H.w - H.L) by linarith))
          have := mul_nonneg (mul_nonneg cP.le hP.le)
            (show 0 ≤ H.wP - H.cost y - (H.wP - H.cost x) by linarith)
          linarith
    · refine ⟨fun φ hφ => ?_, fun z => min z H.w, chooser_min _, ?_⟩
      · have hc1 : 0 < C.chance H.payer * H.P := mul_pos cP hP
        have hc2 : 0 < C.chance H.party * (H.err x - H.err y) := mul_pos cA (sub_pos.2 hee)
        have key := (VeilRobust.pd_band_iff (c₁ := C.chance H.payer * H.P)
          (c₂ := C.chance H.party * (H.err x - H.err y)) (h := H.wP - H.cost x) (l := H.w - H.L)
          (d := H.cost y - H.cost x) (g := H.L) hc1 hc2 (by linarith) hL
          (by have := hPF y; linarith)).2 (by linarith) φ hφ
        rw [show H.wP - H.cost x - (H.cost y - H.cost x) = H.wP - H.cost y by ring,
          show H.w - H.L + H.L = H.w by ring] at key
        linarith
      · simp only
        rw [hcaut]
        exact mul_pos cA (mul_pos (sub_pos.2 hee) hL)

theorem justified_iff (hPF : H.Progressive) (hP : 0 < H.P) (M : Set X)
    (hfeas : ∀ l, l ∈ C.feasible ↔ ∃ y ∈ M, H.law y = l) {x : X} (hx : x ∈ M) :
    C.Justified (H.law x) ↔ ∀ y ∈ M, ¬ H.Beats y x := by
  constructor
  · intro hJ y hy hb
    exact hJ.2 (H.law y) ((hfeas _).2 ⟨y, hy, rfl⟩) ((H.superior_iff hPF hP x y).2 hb)
  · intro h
    refine ⟨(hfeas _).2 ⟨x, hx, rfl⟩, fun l hl hs => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hfeas l).1 hl
    exact h y hy ((H.superior_iff hPF hP x y).1 hs)

end HearingMenu

end Hearings

end NydKrCourts
end Lex
