import Lex.Unverifiable
import Lex.TortureSanction

open Finset Set

namespace Lex.SecondGrounds

open KillingRegime Unverifiable

section Abuse

theorem abuse_leg {c e S D A q : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (he : 0 ≤ e) (hA : 0 < A) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hAB : VeilRanked.Region (PersonalRights.useGain c 0 S D) q A) :
    VeilRanked.Region (PersonalRights.useGain c e S D) q A :=
  VeilRanked.certified_region_mono hc hS he hAB le_rfl hq0 hq1 hA

theorem abuse_bound_iff {c S D A q : ℝ} (hu : 0 ≤ PersonalRights.useGain c 0 S D) (hA : 0 < A) :
    VeilRanked.Region (PersonalRights.useGain c 0 S D) q A ↔
      PersonalRights.useGain c 0 S D / (PersonalRights.useGain c 0 S D + A) < q :=
  VeilRanked.region_iff_bound hu hA

open RulesAbove RulesAbove.PairModel Contract

theorem cert_ban_of_abuse {M : PairModel} (I : CertInstance M) (he : 0 ≤ I.e)
    (hAB : VeilRanked.Region (PersonalRights.useGain I.c 0 I.S I.D) (pBad M.C I.o / mass M.C) I.A) :
    M.C.Superior M.lB M.lP :=
  (inRegion_certified I.exc I.banded I.lo_hi I.cert
    (abuse_leg I.c0 I.S_pos.le he I.A_pos I.q_pos.le I.q_le hAB)).superior

theorem abuse_without_nv :
    ¬ ((1 : ℝ) - 0 ≤ 1 / 2) ∧ VeilRanked.Region (PersonalRights.useGain 1 0 2 1) (1 / 2) 3 := by
  refine ⟨by norm_num, ?_⟩
  unfold VeilRanked.Region PersonalRights.useGain; norm_num

theorem nv_without_abuse :
    ((1 : ℝ) - 1 / 2 ≤ 1 / 2) ∧ ¬ VeilRanked.Region (PersonalRights.useGain 1 0 2 1) (1 / 100) 1 := by
  refine ⟨by norm_num, ?_⟩
  unfold VeilRanked.Region PersonalRights.useGain; norm_num

theorem abuse_fails_for_large_stakes {c D A q : ℝ} (hc : 0 < c) (hq1 : q < 1) :
    ∃ S₀, ∀ S, S₀ ≤ S → ¬ VeilRanked.Region (PersonalRights.useGain c 0 S D) q A := by
  refine ⟨D + |q * A| / ((1 - q) * c) + 1, fun S hS => ?_⟩
  unfold VeilRanked.Region PersonalRights.useGain
  have h1q : 0 < 1 - q := by linarith
  have hpos : 0 < (1 - q) * c := mul_pos h1q hc
  have hdiv : |q * A| / ((1 - q) * c) * ((1 - q) * c) = |q * A| := div_mul_cancel₀ _ hpos.ne'
  have hle : q * A ≤ |q * A| := le_abs_self _
  have hS' : |q * A| / ((1 - q) * c) + 1 ≤ S - D := by linarith
  have key : ((1 - q) * c) * (|q * A| / ((1 - q) * c) + 1) ≤ ((1 - q) * c) * (S - D) :=
    mul_le_mul_of_nonneg_left hS' hpos.le
  intro h
  nlinarith

end Abuse

section Verification

variable {Ω X Y : Type*} [Fintype Ω] (T : Test Ω X) (y : Ω → Y)

def RevealsAt (x : X) : Prop :=
  ∀ ω ω', T.obs ω = x → T.obs ω' = x → 0 < T.p ω → 0 < T.p ω' → y ω = y ω'

def RevealsOn (C : X → Prop) : Prop := ∀ x, C x → RevealsAt T y x

open Classical in

noncomputable def lhits (g : X → Y) (C : X → Prop) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => C (T.obs ω) ∧ g (T.obs ω) = y ω), T.p ω

theorem lawful_full_of_reveals [Nonempty Y] {C : X → Prop} (hR : RevealsOn T y C) :
    ∃ g : X → Y, lhits T y g C = T.wt C := by
  classical
  let g : X → Y := fun x =>
    if h : ∃ ω, T.obs ω = x ∧ 0 < T.p ω then y (Classical.choose h) else Classical.arbitrary Y
  refine ⟨g, ?_⟩
  have hgap : T.wt C - lhits T y g C =
      ∑ ω ∈ univ.filter (fun ω => C (T.obs ω) ∧ ¬ g (T.obs ω) = y ω), T.p ω := by
    unfold Test.wt lhits
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h1 : C (T.obs ω) <;> by_cases h2 : g (T.obs ω) = y ω <;> simp [h1, h2]
  have hz : ∑ ω ∈ univ.filter (fun ω => C (T.obs ω) ∧ ¬ g (T.obs ω) = y ω), T.p ω = 0 := by
    refine Finset.sum_eq_zero fun ω hω => ?_
    rw [Finset.mem_filter] at hω
    obtain ⟨-, hC, hne⟩ := hω
    by_contra hp
    have hpos : 0 < T.p ω := lt_of_le_of_ne (T.p_nonneg ω) (Ne.symm hp)
    have hex : ∃ ω', T.obs ω' = T.obs ω ∧ 0 < T.p ω' := ⟨ω, rfl, hpos⟩
    apply hne
    simp only [g, dif_pos hex]
    have hc := Classical.choose_spec hex
    exact hR _ hC _ _ hc.1 rfl hc.2 hpos
  linarith

theorem hits_le_lawful [Nonempty Y] {C : X → Prop} (hR : RevealsOn T y C) :
    ∃ g : X → Y, T.hits C ≤ lhits T y g C := by
  obtain ⟨g, hg⟩ := lawful_full_of_reveals T y hR
  exact ⟨g, hg ▸ T.hits_le_wt C⟩

theorem verifiable_lawful [Nonempty Y] (hv : T.Verifiable) (hR : ∀ x, RevealsAt T y x) :
    ∃ x, 0 < T.wt (· = x) ∧ ∃ g : X → Y, lhits T y g (· = x) = T.wt (· = x) := by
  obtain ⟨x, hw, -⟩ := hv
  exact ⟨x, hw, lawful_full_of_reveals T y (fun x' _ => hR x')⟩

theorem settles_without_reveal :
    ∃ (T : Test (Fin 2) Unit) (y : Fin 2 → Fin 2), T.Verifiable ∧
      ∀ g : Unit → Fin 2, lhits T y g (fun _ => True) < T.wt (fun _ => True) := by
  classical
  let T : Test (Fin 2) Unit := ⟨fun _ => 1 / 2, fun _ => by norm_num, fun _ => True, fun _ => ()⟩
  refine ⟨T, id, ⟨(), ?_, fun _ _ _ => trivial⟩, fun g => ?_⟩
  · simp [Test.wt, T]
  · have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h2 (g ()) with h | h <;>
      simp [lhits, Test.wt, T, h, Finset.filter_eq] <;> norm_num

end Verification

theorem needless_ban {n V U U' h D d : ℝ} (hV : 0 ≤ V) (hU' : 0 ≤ U') (hUU : U' ≤ U) (hVU : V + U ≤ n)
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hd : 0 ≤ d) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    glv n V U h D d φ ≤ glv n 0 U' h D 0 φ := by
  unfold glv
  simp only [zero_mul, add_zero, zero_add, sub_zero, neg_zero]
  have m1 : φ (-(h + d)) ≤ φ 0 := hφ.1 (by linarith)
  have m2 : φ (-(D + d)) ≤ φ (-D) := hφ.1 (by linarith)
  have m3 : φ (-d) ≤ φ 0 := hφ.1 (by linarith)
  have m4 : φ (-D) ≤ φ 0 := hφ.1 (by linarith)
  have p1 := mul_le_mul_of_nonneg_left m1 hV
  have p2 := mul_le_mul_of_nonneg_left m2 (le_trans hU' hUU)
  have p3 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ n - V - U by linarith)
  have p4 := mul_le_mul_of_nonneg_left m4 (show 0 ≤ U - U' by linarith)
  nlinarith

section Three

open RulesAbove RulesAbove.PairModel Contract

theorem ban_derived_three_legs {S : Set PairModel} (hne : S.Nonempty)
    (h : ∀ M ∈ S,
      ((∃ T : RankedRules.Torture M.C M.lP M.lB, T.Unreliable) ∨ ∃ I : CertInstance M, 1 - I.e ≤ I.breakEven) ∨
      (∃ I : CertInstance M, 0 ≤ I.e ∧
        VeilRanked.Region (PersonalRights.useGain I.c 0 I.S I.D) (pBad M.C I.o / mass M.C) I.A) ∨
      Nonempty (PremiseUT.Verification M.C M.lP M.lB)) :
    PermRejected S ∧ ¬ BanRejected S := by
  have hsup : ∀ M ∈ S, M.C.Superior M.lB M.lP := fun M hM => by
    rcases h M hM with hnv | ⟨I, he, hab⟩ | hV
    · rcases hnv with hU | ⟨I, hI⟩
      · exact (PremiseUT.Unreliable.superior (Or.inl hU))
      · exact (unreliable_of_nv I hI).superior
    · exact cert_ban_of_abuse I he hab
    · obtain ⟨V⟩ := hV
      exact V.verdict.superior
  have hr := permRejected_of_superior hne hsup
  exact ⟨hr, ban_only hr⟩

end Three

section Body

open OneOffKilling

variable (W : Pop) (p : Perm)

theorem ban_of_avoidance (hF : W.Fits p) (hAV : W.N * p.yield ≤ W.a) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ := by
  intro φ hφ
  have hPQ : W.P p ≤ W.Q p := by have := W.net_eq p; linarith
  exact lv_anti (W.P_nonneg p) hPQ hF.1 W.D_pos.le le_rfl (W.d_nonneg p) hφ

theorem ban_of_avoidance_certain (hF : W.Fits p) (ht : p.t = 1) (hs : p.s = 1) (hb : p.b = 0)
    (hAV : W.N * (p.k - 1) ≤ W.a) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ := by
  refine ban_of_avoidance W p hF ?_
  have : p.yield = p.k - 1 := by unfold Perm.yield; rw [ht, hs, hb]; ring
  rw [this]; exact hAV

theorem avoidance_exact (hF : W.Fits p) (hδ0 : W.δ = 0) :
    (∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ) ↔ W.N * p.yield ≤ W.a :=
  W.ban_every_dread_iff p hF hδ0

theorem dread_band {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    (1 + p.b) / p.k < (1 + p.b) * (D + δ) / (p.k * D + δ) := by
  have hk : 0 < p.k := by linarith [p.k_gt]
  have hkd : 0 < p.k * D + δ := by nlinarith
  rw [div_lt_div_iff₀ hk hkd]
  have hb : 0 < 1 + p.b := by linarith [p.b0]
  have : p.k * D + δ < p.k * (D + δ) := by nlinarith [p.k_gt]
  nlinarith

theorem dread_band_empty {D : ℝ} (hD : 0 < D) :
    (1 + p.b) * (D + 0) / (p.k * D + 0) = (1 + p.b) / p.k := by
  rw [add_zero, add_zero]
  exact mul_div_mul_right _ _ hD.ne'

theorem step6_ban_in_band (ha : W.a = 0)
    (hband : (1 + p.b) / p.k < p.t * p.s ∧ p.t * p.s ≤ (1 + p.b) * (W.D + W.δ) / (p.k * W.D + W.δ)) :
    0 < p.yield ∧ ¬ lv W.n (W.P p) W.D 0 id < lv W.n (W.Q p) W.D (W.d p) id := by
  refine ⟨p.yield_pos_iff.2 hband.1, fun h => ?_⟩
  have := (W.step6_iff p ha).1 h
  linarith [hband.2]

end Body

theorem malice_ban {n V U h D d : ℝ} (hV : 0 ≤ V) (hU : 0 ≤ U) (hVU : V + U ≤ n) (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hd : 0 ≤ d) {φ : ℝ → ℝ} (hφ : Chooser φ) : glv n V U h D d φ ≤ glv n 0 U h D 0 φ :=
  needless_ban hV hU le_rfl hVU hh hD hd hφ

theorem substitute_ban {n V U U' h D d : ℝ} (hV : 0 ≤ V) (hU' : 0 ≤ U') (hUU : U' ≤ U) (hVU : V + U ≤ n)
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hd : 0 ≤ d) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    glv n V U h D d φ ≤ glv n 0 U' h D 0 φ :=
  needless_ban hV hU' hUU hVU hh hD hd hφ

section Sanction

open TortureSanction

variable {W : World} {C : Contract W} {lT lR : C.Law}

def DTW (R : Regime C lT lR) (T : ℕ) : Prop :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b <
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.gain s b

theorem dtw_leg (R : Regime C lT lR) (T : ℕ) (h : DTW R T) : C.value T id lT < C.value T id lR :=
  (R.util_prefers_iff T).2 h

theorem dtw_of_dt (R : Regime C lT lR) (T : ℕ) (h0 : ∀ s b, R.extra s b = 0 ∧ R.heavier s b = 0)
    (hpos : 0 < ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.gain s b) : DTW R T := by
  unfold DTW
  have : ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b = 0 :=
    Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => by
      simp [Regime.cost, (h0 s b).1, (h0 s b).2]
  rw [this]; exact hpos

theorem dtw_without_dt : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * 0 < 1 / 2 * 0 + 1 / 2 * 2 := by
  norm_num

end Sanction

end Lex.SecondGrounds
