import Lex.MarketFailures
import Lex.MarketGapsII
import Lex.Concentration
import Lex.DerivedRMXII

namespace Lex.NydMxiMarkets

open Finset Filter

section MaxTotal

variable {W : World} {C : Contract W} {G : Finset W.Being}

theorem not_justified_of_lt {X : Type*} (law : X → C.Law) (f : X → ℝ) (κ : C.State → ℝ)
    (htot : ∀ x s, Contract.total C G (law x) s = f x + κ s)
    (hout : ∀ x x' s b, b ∉ G → C.welfare (law x) s b = C.welfare (law x') s b)
    [Nonempty C.State] (hTU : Contract.TU C G) {x x' : X} (hf : law x' ∈ C.feasible) (hlt : f x < f x') :
    ¬ C.Justified (law x) := by
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine MarketFailures.not_justified_of_total_lt hTU hf (fun s b hb => (hout x x' s b hb).le)
    (fun s => ?_) ⟨s0, ?_⟩
  · rw [htot, htot]; linarith
  · rw [htot, htot]; linarith

theorem split_of_max_justified {X : Type*} (law : X → C.Law) (f : X → ℝ) (κ : C.State → ℝ)
    (htot : ∀ x s, Contract.total C G (law x) s = f x + κ s)
    (hT : Contract.Transfers C G) (hG : G.Nonempty) {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) {xs : X}
    (hf : law xs ∈ C.feasible)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, Contract.total C G l' s ≤ f xs + κ s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (law xs) s b) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = (f xs + κ s) / G.card) ∧ C.Justified l := by
  obtain ⟨l, hl, hsplit, -, hj⟩ := MarketGapsII.equal_split_of_largest_justified hT hG hch hf
    (fun l' hl' s => by rw [htot]; exact hbound l' hl' s) hout
  exact ⟨l, hl, fun s b hb => by rw [hsplit s b hb, htot], hj⟩

end MaxTotal

section Monopoly

theorem best_of_supergradient {π : ℝ → ℝ} {qs t : ℝ} (hsg : ∀ q, π q ≤ π qs + t * (q - qs)) (q : ℝ) :
    π q - t * q ≤ π qs - t * qs := by
  have := hsg q
  linarith

theorem supergradient_of_deriv {π : ℝ → ℝ} {qs t : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hd : HasDerivAt π t qs)
    (q : ℝ) : π q ≤ π qs + t * (q - qs) := by
  rcases lt_trichotomy q qs with hlt | heq | hgt
  · have h := hc.le_slope_of_hasDerivWithinAt (Set.mem_univ q) (Set.mem_univ qs) hlt hd.hasDerivWithinAt
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    nlinarith
  · rw [heq]; simp
  · have h := hc.slope_le_of_hasDerivAt (Set.mem_univ qs) (Set.mem_univ q) hgt hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    nlinarith

theorem charge_brings {π : ℝ → ℝ} {qs ts : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hd : HasDerivAt π ts qs) (q : ℝ) :
    π q - ts * q ≤ π qs - ts * qs :=
  best_of_supergradient (supergradient_of_deriv hc hd) q

theorem tStar_eq {P Cc : ℝ → ℝ} {qs P' Cc' h : ℝ} (hP : HasDerivAt P P' qs) (hC : HasDerivAt Cc Cc' qs)
    (heff : P qs = Cc' + h) :
    HasDerivAt (fun q => P q * q - Cc q) (h + P' * qs) qs := by
  have h1 : HasDerivAt (fun q => P q * q) (P' * qs + P qs * 1) qs := hP.mul (hasDerivAt_id' qs)
  have h2 := h1.sub hC
  convert h2 using 1
  rw [heff]; ring

theorem tStar_lt_harm {P' qs h : ℝ} (hP' : P' < 0) (hq : 0 < qs) : h + P' * qs < h := by
  nlinarith

variable {W : World} {C : Contract W} {G : Finset W.Being}

structure ExternalityMPG (C : Contract W) (G : Finset W.Being) where
  law : ℝ → C.Law
  S : ℝ → ℝ
  resp : ℝ → ℝ
  κ : C.State → ℝ
  total_eq : ∀ t s, Contract.total C G (law t) s = S (resp t) + κ s
  out_eq : ∀ t t' s b, b ∉ G → C.welfare (law t) s b = C.welfare (law t') s b

theorem charge_not_justified (X : ExternalityMPG C G) [Nonempty C.State] (hTU : Contract.TU C G) {qs ts : ℝ}
    (hmax : ∀ q, q ≠ qs → X.S q < X.S qs) (hts : X.resp ts = qs) (hf : X.law ts ∈ C.feasible) {t : ℝ}
    (ht : X.resp t ≠ qs) : ¬ C.Justified (X.law t) :=
  not_justified_of_lt X.law (fun t => X.S (X.resp t)) X.κ X.total_eq X.out_eq hTU hf
    (by show X.S (X.resp t) < X.S (X.resp ts); rw [hts]; exact hmax _ ht)

theorem harm_charge_not_justified (X : ExternalityMPG C G) [Nonempty C.State] (hTU : Contract.TU C G) {qs ts h : ℝ}
    (hmax : ∀ q, q ≠ qs → X.S q < X.S qs) (hts : X.resp ts = qs) (hf : X.law ts ∈ C.feasible)
    (hh : X.resp h ≠ qs) : ¬ C.Justified (X.law h) :=
  charge_not_justified X hTU hmax hts hf hh

theorem efficient_split_exists (X : ExternalityMPG C G) (hT : Contract.Transfers C G) (hG : G.Nonempty) {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) {qs ts : ℝ} (hts : X.resp ts = qs) (hf : X.law ts ∈ C.feasible)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, Contract.total C G l' s ≤ X.S qs + X.κ s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (X.law ts) s b) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = (X.S qs + X.κ s) / G.card) ∧ C.Justified l := by
  have := split_of_max_justified X.law (fun t => X.S (X.resp t)) X.κ X.total_eq hT hG hch hf
    (fun l' hl' s => by show _ ≤ X.S (X.resp ts) + X.κ s; rw [hts]; exact hbound l' hl' s) hout
  simpa [hts] using this

noncomputable def linear_instance (X : DerivedRMXII.ExternalityMP C G) : ExternalityMPG C G where
  law := X.law
  S := DerivedRMXII.surplusM X.a X.h
  resp := DerivedRMXII.qm X.a
  κ := fun _ => 0
  total_eq := fun t s => by simp only [X.total_eq, add_zero]
  out_eq := X.out_eq

end Monopoly

section Guarantee

open Lex.Concentration

theorem guarantee_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {p p' b D c : ℝ} (hp' : p' ≤ 1) (hD : 0 < D) (hc0 : 0 ≤ c)
    (hcD : c ≤ D) (hm : (1 - p') * c ≤ (p - p') * D) : lv φ p b (b - D) ≤ lv φ p' (b - c) (b - D) :=
  DerivedRMXII.lottery_treaty hφ hp' hD hc0 hcD hm

theorem guarantee_util_iff {p p' b D c : ℝ} :
    lv id p b (b - D) ≤ lv id p' (b - c) (b - D) ↔ (1 - p') * c ≤ (p - p') * D := by
  simp only [lv, id]
  constructor <;> intro h <;> nlinarith

theorem guarantee_util_rejects {p p' b D c : ℝ} (h : (p - p') * D < (1 - p') * c) :
    lv id p' (b - c) (b - D) < lv id p b (b - D) := by
  simp only [lv, id]; nlinarith

theorem guarantee_every_iff {p p' b D c : ℝ} (hp' : p' ≤ 1) (hD : 0 < D) (hc0 : 0 ≤ c) (hcD : c ≤ D) :
    (∀ φ, Chooser φ → lv φ p b (b - D) ≤ lv φ p' (b - c) (b - D)) ↔ (1 - p') * c ≤ (p - p') * D :=
  ⟨fun h => guarantee_util_iff.1 (h id chooser_id), fun hm φ hφ => guarantee_prefers hφ hp' hD hc0 hcD hm⟩

theorem guarantee_rejected_of_ge {φ : ℝ → ℝ} (hφ : Chooser φ) {p p' b D c : ℝ} (hp1 : p ≤ 1)
    (hp'1 : p' ≤ 1) (hD : 0 ≤ D) (hcD : D ≤ c) :
    lv φ p' (b - c) (b - D) ≤ lv φ p b (b - D) := by
  unfold lv
  have h1 : φ (b - c) ≤ φ (b - D) := hφ.1 (by linarith)
  have h2 : φ (b - D) ≤ φ b := hφ.1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - p'),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - p)]

end Guarantee

section Reputation

noncomputable def later (δ g : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, δ ^ (k + 1) * g

structure RepPremise (M A F δ : ℝ) (n : ℕ) : Prop where
  fight_le_acc : F ≤ A
  acc_le_mon : A ≤ M
  δ_nonneg : 0 ≤ δ

noncomputable def fightPay (M F δ : ℝ) (n : ℕ) : ℝ := F + later δ M n

noncomputable def accPay (A δ : ℝ) (n : ℕ) : ℝ := A + later δ A n

theorem later_sub (δ g g' : ℝ) (n : ℕ) : later δ g n - later δ g' n = later δ (g - g') n := by
  unfold later
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem fight_iff {M A F δ : ℝ} {n : ℕ} :
    accPay A δ n ≤ fightPay M F δ n ↔ A - F ≤ later δ (M - A) n := by
  unfold accPay fightPay
  rw [← later_sub]
  constructor <;> intro h <;> linarith

theorem no_later_no_predation {M A F δ : ℝ} (hFA : F < A) : fightPay M F δ 0 < accPay A δ 0 := by
  unfold fightPay accPay later; simp; exact hFA

theorem later_mono {M A F δ : ℝ} {n : ℕ} (P : RepPremise M A F δ n) (m : ℕ) :
    later δ (M - A) m ≤ later δ (M - A) (m + 1) := by
  unfold later
  rw [Finset.sum_range_succ]
  have : 0 ≤ δ ^ (m + 1) * (M - A) := mul_nonneg (pow_nonneg P.δ_nonneg _) (by linarith [P.acc_le_mon])
  linarith

end Reputation

section Services

theorem free_riding {p₁ p₂ w k : ℝ} (hk : 0 < k) (h : p₁ ≤ p₂) : p₁ - w - k < p₂ - w := by linarith

theorem rpm_sustains {p w k : ℝ} (hp : w + k ≤ p) : 0 ≤ p - w - k := by linarith

theorem inframarginal_change (v k p₀ u : ℝ) : (u + v - (p₀ + k)) - (u - p₀) = v - k := by ring

theorem rpm_harmless_iff {ι : Type*} (B : Finset ι) (v : ι → ℝ) (k : ℝ) :
    (∀ i ∈ B, 0 ≤ v i - k) ↔ ∀ i ∈ B, k ≤ v i := by
  constructor <;> intro h i hi <;> have := h i hi <;> linarith

theorem rpm_total {ι : Type*} (B : Finset ι) (v : ι → ℝ) (k gNew π : ℝ) :
    (∑ i ∈ B, (v i - k)) + gNew + π = (gNew + π + ∑ i ∈ B, max (v i - k) 0) - ∑ i ∈ B, max (k - v i) 0 := by
  have e : ∀ i ∈ B, v i - k = max (v i - k) 0 - max (k - v i) 0 := fun i _ => by
    rcases le_total (v i) k with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
  ring

end Services

section Package

variable {T : Type*}

noncomputable def net (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) (P : Finset T) : ℝ := B P - θ * ∑ i ∈ P, c i

theorem exists_best_package [Fintype T] (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) :
    ∃ Ps : Finset T, ∀ P : Finset T, net B c θ P ≤ net B c θ Ps := by
  obtain ⟨Ps, -, h⟩ := (Finset.univ : Finset (Finset T)).exists_max_image (net B c θ) Finset.univ_nonempty
  exact ⟨Ps, fun P => h P (Finset.mem_univ P)⟩

variable {W : World} {C : Contract W} {G : Finset W.Being}

theorem package_not_justified (law : Finset T → C.Law) (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ) (κ : C.State → ℝ)
    (htot : ∀ P s, Contract.total C G (law P) s = net B c θ P + κ s)
    (hout : ∀ P P' s b, b ∉ G → C.welfare (law P) s b = C.welfare (law P') s b)
    [Nonempty C.State] (hTU : Contract.TU C G) {P P' : Finset T} (hf : law P' ∈ C.feasible)
    (hlt : net B c θ P < net B c θ P') : ¬ C.Justified (law P) :=
  not_justified_of_lt law (net B c θ) κ htot hout hTU hf hlt

theorem best_package_split_justified (law : Finset T → C.Law) (B : Finset T → ℝ) (c : T → ℝ) (θ : ℝ)
    (κ : C.State → ℝ) (htot : ∀ P s, Contract.total C G (law P) s = net B c θ P + κ s)
    (hT : Contract.Transfers C G) (hG : G.Nonempty) {w0 : ℝ} (hch : ∀ b ∈ G, C.chance b = w0) {Ps : Finset T}
    (hf : law Ps ∈ C.feasible)
    (hbound : ∀ l' ∈ C.feasible, ∀ s, Contract.total C G l' s ≤ net B c θ Ps + κ s)
    (hout : ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l' s b ≤ C.welfare (law Ps) s b) :
    ∃ l ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l s b = (net B c θ Ps + κ s) / G.card) ∧ C.Justified l :=
  split_of_max_justified law (net B c θ) κ htot hT hG hch hf hbound hout

end Package

section LaffontTirole

noncomputable def rent (Δ e : ℝ) : ℝ := max 0 (Δ * e - Δ ^ 2 / 2)

noncomputable def ltW (lam ν Δ eL eH : ℝ) : ℝ :=
  ν * ((1 + lam) * (eL - eL ^ 2 / 2) - lam * rent Δ eH) + (1 - ν) * ((1 + lam) * (eH - eH ^ 2 / 2))

noncomputable def eHs (lam ν Δ : ℝ) : ℝ := 1 - ν * lam * Δ / ((1 - ν) * (1 + lam))

theorem ltOpt_ge {lam ν Δ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hlam : 0 ≤ lam) (hΔ : 0 ≤ Δ)
    (hint : Δ / 2 ≤ eHs lam ν Δ) (eL eH : ℝ) : ltW lam ν Δ eL eH ≤ ltW lam ν Δ 1 (eHs lam ν Δ) := by
  have h1ν : 0 < 1 - ν := by linarith
  have h1l : 0 < 1 + lam := by linarith
  set e := eHs lam ν Δ with he
  have hrent_s : rent Δ e = Δ * e - Δ ^ 2 / 2 := by
    unfold rent; rw [max_eq_right]; nlinarith [mul_le_mul_of_nonneg_left hint hΔ]
  have hrent : Δ * eH - Δ ^ 2 / 2 ≤ rent Δ eH := le_max_right _ _

  have hL : eL - eL ^ 2 / 2 ≤ 1 - 1 ^ 2 / 2 := by nlinarith [sq_nonneg (eL - 1)]

  have hk : (1 - ν) * (1 + lam) * (1 - e) = ν * lam * Δ := by
    have h1 : (1 - ν) ≠ 0 := h1ν.ne'
    have h2 : (1 + lam) ≠ 0 := h1l.ne'
    rw [he]; unfold eHs; field_simp; ring
  have hH : (1 - ν) * ((1 + lam) * (eH - eH ^ 2 / 2)) - ν * lam * (Δ * eH) ≤
      (1 - ν) * ((1 + lam) * (e - e ^ 2 / 2)) - ν * lam * (Δ * e) := by
    have hpos : 0 ≤ (1 - ν) * (1 + lam) := by positivity
    have e1 : ν * lam * (Δ * eH) = (1 - ν) * (1 + lam) * (1 - e) * eH := by rw [hk]; ring
    have e2 : ν * lam * (Δ * e) = (1 - ν) * (1 + lam) * (1 - e) * e := by rw [hk]; ring
    rw [e1, e2]
    nlinarith [mul_nonneg hpos (sq_nonneg (eH - e))]
  unfold ltW
  rw [hrent_s]
  have hνl : 0 ≤ ν * lam := mul_nonneg hν0 hlam
  nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg hν0 h1l.le), mul_le_mul_of_nonneg_left hrent hνl]

theorem share_effort (b e : ℝ) : -(b * (-e)) - e ^ 2 / 2 ≤ -(b * (-b)) - b ^ 2 / 2 := by
  nlinarith [sq_nonneg (e - b)]

theorem menu_between {lam ν Δ : ℝ} (hν1 : ν < 1) (hlam : 0 ≤ lam) (hpos : 0 < ν * lam * Δ)
    (hlt : ν * lam * Δ < (1 - ν) * (1 + lam)) : 0 < eHs lam ν Δ ∧ eHs lam ν Δ < 1 := by
  have hd : 0 < (1 - ν) * (1 + lam) := mul_pos (by linarith) (by linarith)
  unfold eHs
  constructor
  · have : ν * lam * Δ / ((1 - ν) * (1 + lam)) < 1 := (div_lt_one hd).2 hlt
    linarith
  · have : 0 < ν * lam * Δ / ((1 - ν) * (1 + lam)) := div_pos hpos hd
    linarith

theorem menu_ge_cap {lam ν Δ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hlam : 0 ≤ lam) (hΔ : 0 ≤ Δ)
    (hint : Δ / 2 ≤ eHs lam ν Δ) : ltW lam ν Δ 1 1 ≤ ltW lam ν Δ 1 (eHs lam ν Δ) :=
  ltOpt_ge hν0 hν1 hlam hΔ hint 1 1

theorem menu_ge_costPlus {lam ν Δ : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hlam : 0 ≤ lam) (hΔ : 0 ≤ Δ)
    (hint : Δ / 2 ≤ eHs lam ν Δ) : ltW lam ν Δ 0 0 ≤ ltW lam ν Δ 1 (eHs lam ν Δ) :=
  ltOpt_ge hν0 hν1 hlam hΔ hint 0 0

theorem rent_zero {Δ : ℝ} : rent Δ 0 = 0 := by
  unfold rent; rw [max_eq_left]; nlinarith [sq_nonneg Δ]

end LaffontTirole

end Lex.NydMxiMarkets
