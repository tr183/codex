import Lex.WorldStructure
import Lex.DueProcess
import Lex.Supermajority
import Lex.LambdaRatiosIII
import Lex.LambdaRatiosII
import Lex.TaxSchedules
import Lex.TaxBases
import Lex.RankFree
import Lex.Transport
import Lex.AIGovernance
import Lex.Peace
import Lex.PremiseFacts

open Finset Filter

namespace Lex.WorldHeadlines

open WorldStructure

variable (w : WorldStructure.World)

theorem art13_freeSolo (hP : ∑ s ∈ w.C.states, w.C.prob s = 1) {b : w.W.Being} (hb : w.cap b)
    {u u' : w.C.State → w.W.Being → ℝ} (h : HybridRisk.OwnPair w.C b u u') {u₀ : ℝ} (hsure : ∀ s, u' s b = u₀)
    (hi : ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) u s b = HybridRisk.ex w.C u b)
    (hmean : u₀ ≤ HybridRisk.ex w.C u b) {s₀ : w.C.State} (hdown : u s₀ b < u₀) :
    APCommonFactor.PrefersF w.C w.cap (APCommonFactor.kG w.C) u u' ∧ ¬ Contract.PrefersP w.C u u' :=
  APCommonFactor.freeSolo_G hP hb h hsure hi hmean hdown

theorem art24_torture_ban :
    RulesAbove.PairModel.PermRejected w.torture ∧ ¬ RulesAbove.PairModel.BanRejected w.torture ∧
      (∀ M ∈ w.torture, M.C.Superior M.lB M.lP) ∧ ∀ M ∈ w.torture, RankedRules.Verdict M.C M.lB M.lP :=
  w.torture_ban

theorem art24_class_ban {K : Unverifiable.Class w.NVΩ w.NVX} (hK : K ∈ w.classes) (hg : K.Grave)
    (hS : K.T.InScope) {c : w.NVX → Prop} (hw : 0 < K.T.wt c) (hk : 0 < K.k) (hD : 0 < K.D) (hb : 0 ≤ K.b)
    {n N d : ℝ} (hN : 0 < N) (hd : 0 ≤ d) (hfit : N * (1 + K.b) + N * (K.T.eff c * (1 - 1) * K.k) ≤ n) {φ : ℝ → ℝ}
    (hφ : Chooser φ) :
    Unverifiable.glv n (N * (1 + K.b)) (N * (K.T.eff c * (1 - 1) * K.k)) K.h K.D d φ ≤
      KillingRegime.bv n (N * (K.T.eff c * K.k)) K.D φ :=
  Unverifiable.class_ban w.nv hK hg hS hw hk hD hb hN hd hfit hφ

theorem art40_threshold_justified {E : Type} [DecidableEq E] [Fintype E] (T : DueProcess.Trial w.C E)
    (hall : ∀ l ∈ w.C.feasible, ∃ r, l = T.law r) {φ : ℝ → ℝ} (hφ : Chooser φ) (hties : ∀ e, T.net φ e ≠ 0) :
    w.C.Justified (T.law (T.thr φ)) :=
  T.threshold_justified hall hφ hties

theorem art40_not_blackstone : w.p.theta ≠ 10 / 11 := w.theta_ne_blackstone

theorem art60_quota_LA (Q : Supermajority.QuotaVote w.C) (hκa : Q.a = w.p.kappa * Q.b) (hκ : 1 < w.p.kappa)
    (hb : 0 < Q.b) (hF : Q.F₁ = Q.F₂) (hall : Q.AllSplits) (honly : ∀ l ∈ w.C.feasible, ∃ q', l = Q.law q')
    {q : ℕ} (hfeas : Q.law q ∈ w.C.feasible) (hlo : w.p.kappa / (1 + w.p.kappa) * Q.n < q) (hhi : q ≤ Q.n) :
    w.C.Justified (Q.law q) :=
  Q.justified_of_gt hF hb.le (by rw [hκa]; nlinarith) hall honly hfeas
    (by rw [hκa]; exact (w.quota_condition hb).2 hlo) hhi

theorem art64_order_is_cascade (I : Institutions w.C) (t : ℝ) (permits : w.C.Law → Prop) :
    Contract.OrderL w.C I t (Contract.TRules w.C permits) = Contract.Cascade w.C I t :=
  Contract.orderL_tRules I t permits

theorem art64_rule_idle {permits : w.C.Law → Prop}
    (h : ∀ l ∈ w.C.feasible, permits l → ∃ l' ∈ w.C.feasible, ¬ permits l' ∧
      (⟨w.W, w.C, l, l'⟩ : RulesAbove.PairModel) ∈ w.torture) {l : w.C.Law} :
    w.C.JustifiedWithin (Contract.TortureRule w.C permits) l ↔ w.C.Justified l ∧ ¬ permits l :=
  PremiseUT.rule_idle_of_UT (fun l hl hp => let ⟨l', hl', hn, hM⟩ := h l hl hp; ⟨l', hl', hn, w.ut _ hM⟩)

theorem art115_express_superior {lS lE : w.C.Law} (R : Courts.Reform w.C lS lE) (hp : R.Progressive)
    {case : w.W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass w.C R.wrong b = CoreExtSilence.silenceRate w.p.xi * case b ∧
      Courts.mass w.C R.wrong' b = CoreExtSilence.expressRate w.p.xi m * case b)
    (hlt : R.burden < (CoreExtSilence.silenceRate w.p.xi - CoreExtSilence.expressRate w.p.xi m) * R.stake case) :
    w.C.Superior lE lS :=
  CoreExtSilence.express_superior R hp hc (w.p.fewfree' hm0 hm1).le h hlt

theorem x8_bandF_iff {β ρ v : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) :
    LambdaRatiosIII.BandF β ρ w.p.lam v ↔
      (ρ * β ^ 2 + w.p.lam * (ρ * β - 1)) / (2 * ρ * β + 1 + 2 * w.p.lam * ρ) ≤ v ∧
        v ≤ (ρ * β - 1 + w.p.lam * ρ * β ^ 2) / (2 * ρ + w.p.lam * (2 * ρ * β + 1)) :=
  LambdaRatiosIII.bandF_iff hρ hβ w.p.lam_pos

theorem x8_band_exact {θ A k β σ τ τ' : ℝ} (hk : 0 < k) (hlo : -w.p.lam ≤ β * (θ * τ))
    (hhi : w.p.lam * (β * (θ * τ)) ≤ -1) :
    (BequestFinite.heirE θ A k A k β σ τ' + BequestFinite.giverE θ A k A k β σ τ') -
        (BequestFinite.heirE θ A k A k β σ τ + BequestFinite.giverE θ A k A k β σ τ) ≤
      (w.p.lam - 1) * (max (BequestFinite.heirE θ A k A k β σ τ - BequestFinite.heirE θ A k A k β σ τ') 0 +
        max (BequestFinite.giverE θ A k A k β σ τ - BequestFinite.giverE θ A k A k β σ τ') 0) :=
  TaxSchedules.band_exact hk w.p.one_le_lam hlo hhi

theorem x14_wedge_passes {A t : ℝ} (ht : 0 < t) (hA : t < A) (h : 6 * A / 7 < t) :
    LambdaRatios.Passes w.p.lam (A ^ 2 / 2 - (A - t) ^ 2 / 2) (t * (A - t)) := by
  have h4 := (LambdaRatios.wedge_holds_iff ht hA).2 h 4 ⟨by norm_num, le_rfl⟩
  unfold LambdaRatios.Passes at h4 ⊢
  exact (mul_le_mul_of_nonneg_right w.p.lam_hi (mul_pos ht (sub_pos.2 hA)).le).trans_lt h4

theorem x14_wedge_not_justified [Nonempty w.C.State] {G : Finset w.W.Being} {f : ℝ → ℝ} {x xo q q₀ d : ℝ}
    (hx : ∀ x', f x' - q * x' ≤ f x - q * x) (hd : HasDerivAt f d x)
    (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) {l l' : w.C.Law}
    (hS : Contract.SharesGain w.C G l l') (hout : ∀ s b, b ∉ G → w.C.welfare l s b ≤ w.C.welfare l' s b)
    (hacc : ∀ s, Contract.total w.C G l s - (f x - q₀ * x) = Contract.total w.C G l' s - (f xo - q₀ * xo)) :
    ¬ w.C.Justified l :=
  MarketFailures.not_justified_of_wedge_of_sharesGain hx hd hxo hq hS hout hacc

theorem x15_excise_not_justified [Nonempty w.C.State] {G : Finset w.W.Being} {β h R x tp τ t : ℝ}
    (hne : tp ≠ h) {l l' : w.C.Law} (hS : Contract.SharesGain w.C G l l')
    (hout : ∀ s b, b ∉ G → w.C.welfare l s b ≤ w.C.welfare l' s b)
    (hacc : ∀ s, Contract.total w.C G l s - Tax.surplus β h R x tp τ t =
      Contract.total w.C G l' s - Tax.surplus β h R x h τ t) : ¬ w.C.Justified l :=
  TaxBases.excise_not_justified_of_sharesGain hne hS hout hacc

theorem v120_refusal_superiorG (hP : ∑ s ∈ w.C.states, w.C.prob s = 1) {b : w.W.Being} (hb : w.cap b)
    {wL wC : w.C.State → w.W.Being → ℝ} (hown : HybridRisk.ex w.C wC b < HybridRisk.ex w.C wL b)
    (hothers : ∀ s a, a ≠ b → wC s a ≤ wL s a)
    (hL : ∀ a, w.cap a → ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) wL s a = HybridRisk.ex w.C wL a)
    (hC : ∀ a, w.cap a → ∀ s, HybridRisk.cmean w.C (APCommonFactor.kG w.C) wC s a = HybridRisk.ex w.C wC a) :
    APCommonFactor.SuperiorF w.C w.cap (APCommonFactor.kG w.C) wL wC :=
  w.superiorG_of_superiorH hP hL hC (RankFree.refusal_superiorH hb hown hothers)

theorem v188_generalAverage_superior {G : Finset w.W.Being} {lN lGA : w.C.Law} {m : w.C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, w.C.chance b = w0) (hga : ∀ s, ∀ b ∈ G, w.C.welfare lGA s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, w.C.welfare lN s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → w.C.welfare lN s b = w.C.welfare lGA s b)
    (hloss : ∃ s₀, ∃ b₀ ∈ G, w.C.welfare lN s₀ b₀ < m s₀) : w.C.Superior lGA lN :=
  Transport.generalAverage_superior hch hga hmean hout hloss

theorem m89_controlled_access_superior {Z Z' : Catastrophe.Hazard w.C} {lR lC : w.C.Law} {gR gC u Q ρ : ℝ}
    {ε : ℕ → ℝ} {n₀ : ℕ} (hO : LongRun.OpenRelease Z ε ρ n₀) (hVR : LongRun.Leaky Z lR gR u)
    (hVC : LongRun.Leaky Z' lC gC u) (hwR : u ≤ gR) (hwC : u < gC) (hQ : ∀ n, Z'.q n ≤ Q) (hQ1 : Q < 1) :
    w.C.Superior lC lR :=
  AIGovernance.controlled_access_superior hO w.continues hVR hVC hwR hwC hQ hQ1

theorem i5_pooled_security_superior {lN lS : w.C.Law} {u V c : w.W.Being → ℝ}
    (h : International.Security w.C lN lS u V c)
    (hstrict : ∃ b, ∑ s ∈ w.C.states, w.C.prob s * w.C.welfare lN s b < ∑ s ∈ w.C.states, w.C.prob s * (u b - c b)) :
    w.C.Superior lS lN :=
  Peace.pooled_security_superior h hstrict

open Classical in

theorem i5_prefers_of_band {exposed : w.C.State → w.W.Being → Prop} {l l' : w.C.Law} {g u g' u' : w.W.Being → ℝ}
    (hl : ∀ s b, w.C.welfare l s b = if exposed s b then u b else g b)
    (hl' : ∀ s b, w.C.welfare l' s b = if exposed s b then u' b else g' b) (hm : 0 < Contract.mass w.C) {a a' : ℝ}
    (hband : ∀ b, PremiseFacts.expChance exposed b ∈ Set.Icc a a')
    (hcmp : ∀ p ∈ Set.Icc a a', ∀ b, ∀ φ, Chooser φ →
      Concentration.lv φ p (g' b) (u' b) ≤ Concentration.lv φ p (g b) (u b)) :
    w.C.Prefers l l' :=
  PremiseFacts.prefers_of_band hl hl' hm hband hcmp

theorem cdn_and_sl :
    (∀ R ∈ w.donations, R.q * (R.g - (1 + R.b) * R.c) ≤ R.v * R.g + R.h + R.d + R.a) ∧
      ∀ x ∈ w.killings, x.1.S ≤ x.1.X ∧ x.1.BanRegion :=
  ⟨fun _ hR => w.cdn hR, fun _ hx => w.sl hx⟩

end Lex.WorldHeadlines
