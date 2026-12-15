import Lex.Health
import Lex.Animals
import Lex.Treaties
import Lex.Space
import Lex.Tax
import Lex.Property

open Finset Filter

namespace Lex.GlobalGoods

open Contract

section Aggregation

variable {ι : Type*} [Fintype ι]

variable [Nonempty ι]

theorem weakestLink_eq_health (x : ι → ℝ) : Aggregate.weakest x = Aggregate.weakest x := rfl

theorem bestShot_eq_health (x : ι → ℝ) : Aggregate.bestShot x = Aggregate.bestShot x := rfl

theorem summation_underprovided {κ : Type*} [Fintype κ] (E : International.Economy κ)
    (h : ∃ i, E.n i * E.β i < E.B) : E.S E.aN < E.S E.aE :=
  E.nash_loss h

theorem summation_treaty {κ : Type*} [Fintype κ] (E : International.Economy κ) (i : κ) (R x : ℝ) :
    E.charged i R x ≤ E.charged i R (E.aE i) :=
  E.treaty_dominant i R x

theorem equalize_same_level (x : ι → ℝ) {cost : ι → ℝ → ℝ} (hc : ∀ i, Monotone (cost i)) :
    Aggregate.weakest (fun _ : ι => Aggregate.weakest x) = Aggregate.weakest x ∧
      ∀ i, cost i (Aggregate.weakest x) ≤ cost i (x i) :=
  ⟨Aggregate.weakest_const _, fun i => hc i (Aggregate.weakest_le x i)⟩

theorem excess_is_waste (x : ι → ℝ) {cost : ℝ → ℝ} (hc : StrictMono cost) {i : ι}
    (hi : Aggregate.weakest x < x i) :
    cost (Aggregate.weakest x) < cost (x i) :=
  hc hi

noncomputable def attainable (cap : ι → ℝ → ℝ) (m : ι → ℝ) : ℝ := Aggregate.weakest fun i => cap i (m i)

theorem charges_cannot_raise {cap : ι → ℝ → ℝ} (hcap : ∀ i, Monotone (cap i)) {m ch x : ι → ℝ}
    (hch : ∀ i, 0 ≤ ch i) (hx : ∀ i, x i ≤ cap i (m i - ch i)) : Aggregate.weakest x ≤ attainable cap m :=
  Aggregate.weakest_mono fun i => (hx i).trans (hcap i (by linarith [hch i]))

theorem transfer_raises {cap : ι → ℝ → ℝ} {m t : ι → ℝ} {i₀ : ι} (hmin : attainable cap m = cap i₀ (m i₀))
    (hstrict : StrictMono (cap i₀)) (ht : 0 < t i₀)
    (hothers : ∀ j, j ≠ i₀ → cap i₀ (m i₀) < cap j (m j + t j)) :
    attainable cap m < attainable cap (m + t) := by
  rw [hmin]
  unfold attainable Aggregate.weakest
  rw [Finset.lt_inf'_iff]
  intro j _
  show cap i₀ (m i₀) < cap j (m j + t j)
  by_cases hj : j = i₀
  · subst hj
    exact hstrict (by linarith)
  · exact hothers j hj

theorem pooled_best {a f : ι → ℝ} {i₀ : ι} {B : ℝ} (ha : ∀ i, 0 ≤ a i) (hbest : ∀ i, a i ≤ a i₀)
    (hf : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = B) : Aggregate.bestShot (fun i => a i * f i) ≤ a i₀ * B := by
  unfold Aggregate.bestShot
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hfB : f i ≤ B := hsum ▸ Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  calc a i * f i ≤ a i₀ * f i := mul_le_mul_of_nonneg_right (hbest i) (hf i)
    _ ≤ a i₀ * B := mul_le_mul_of_nonneg_left hfB ((ha i).trans (hbest i))

theorem pooled_attains [DecidableEq ι] {a : ι → ℝ} {i₀ : ι} {B : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hbest : ∀ i, a i ≤ a i₀) (hB : 0 ≤ B) :
    Aggregate.bestShot (fun i => a i * (Pi.single i₀ B : ι → ℝ) i) = a i₀ * B := by
  have h := Health.bestShot_one_suffices (x := fun i => a i * (Pi.single i₀ B : ι → ℝ) i) (i := i₀) (fun j => by
    by_cases hj : j = i₀
    · subst hj; exact le_rfl
    · simp only [Pi.single_apply, hj, ite_false, mul_zero]
      exact mul_nonneg ((ha j).trans (hbest j)) hB)
  rw [h]
  simp

theorem split_strict {a f : ι → ℝ} {i₀ : ι} {B : ℝ} (hbest : ∀ i, a i ≤ a i₀) (hpos : 0 < a i₀)
    (hf : ∀ i, 0 ≤ f i) (hlt : ∀ i, f i < B) : Aggregate.bestShot (fun i => a i * f i) < a i₀ * B := by
  unfold Aggregate.bestShot
  rw [Finset.sup'_lt_iff]
  intro i _
  calc a i * f i ≤ a i₀ * f i := mul_le_mul_of_nonneg_right (hbest i) (hf i)
    _ < a i₀ * B := mul_lt_mul_of_pos_left (hlt i) hpos

theorem second_project_iff (V p₁ p₂ c : ℝ) :
    V * p₁ < V * (1 - (1 - p₁) * (1 - p₂)) - c ↔ c < V * (1 - p₁) * p₂ := by
  have e : V * (1 - (1 - p₁) * (1 - p₂)) = V * p₁ + V * (1 - p₁) * p₂ := by ring
  rw [e]
  constructor <;> intro h <;> linarith

omit [Fintype ι] [Nonempty ι] in

theorem alone_loses {v : ι → ℝ} {c : ℝ} (h : ∀ i, v i < c) (i : ι) : v i - c < 0 := by
  linarith [h i]

theorem shares_exist_iff (v : ι → ℝ) (c : ℝ) : (∃ t : ι → ℝ, ∑ i, t i = c ∧ ∀ i, t i ≤ v i) ↔ c ≤ ∑ i, v i := by
  constructor
  · rintro ⟨t, ht, hle⟩
    rw [← ht]
    exact Finset.sum_le_sum fun i _ => hle i
  · intro h
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine ⟨fun i => v i - (∑ j, v j - c) / Fintype.card ι, ?_, fun i => ?_⟩
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
      ring
    · have : 0 ≤ (∑ j, v j - c) / Fintype.card ι := div_nonneg (by linarith) hn.le
      show v i - (∑ j, v j - c) / Fintype.card ι ≤ v i
      linarith

end Aggregation

section Barrett

noncomputable def memberPay (b c : ℝ) (n : ℕ) : ℝ := if c ≤ (n : ℝ) * b then (n : ℝ) * b - c else 0

noncomputable def outsiderPay (b c : ℝ) (n : ℕ) : ℝ := if c ≤ (n : ℝ) * b then (n : ℝ) * b else 0

theorem stable_iff {b c : ℝ} (hbc : b < c) (k : ℕ) :
    (c ≤ ((k + 1 : ℕ) : ℝ) * b ∧ outsiderPay b c k ≤ memberPay b c (k + 1)) ↔
      ((k : ℝ) * b < c ∧ c ≤ ((k : ℝ) + 1) * b) := by
  unfold memberPay outsiderPay
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1] at h2
    refine ⟨?_, h1⟩
    by_contra hk
    rw [ite_eq_left (not_lt.1 hk)] at h2
    have e : ((k : ℝ) + 1) * b = k * b + b := by ring
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]
    linarith

theorem externally_stable {b c : ℝ} (hbc : b < c) (hb : 0 ≤ b) {k : ℕ} (h : c ≤ ((k : ℝ) + 1) * b) :
    memberPay b c (k + 2) < outsiderPay b c (k + 1) := by
  unfold memberPay outsiderPay
  push_cast
  have h2 : c ≤ ((k : ℝ) + 2) * b := by nlinarith
  rw [ite_eq_left h2, ite_eq_left h]
  nlinarith

theorem barrett_paradox {b c : ℝ} {k : ℕ} (N : ℝ) (hk : (k : ℝ) * b < c) : N * b - c < (N - k) * b := by
  nlinarith

theorem large_gain_small_coalition {b c m N : ℝ} {k : ℕ} (hb : 0 < b) (hk : (k : ℝ) * b < c)
    (hgain : m * b ≤ N * b - c) : (k : ℝ) < N - m := by
  by_contra h
  have h' : (N - m) * b ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_right (not_lt.1 h) hb.le
  nlinarith

end Barrett

section Border

def socialCost (h p e : ℝ) : ℝ := p + h * e

def adjustment (h e : ℝ) : ℝ := h * e

theorem adjusted_price_eq (h p e : ℝ) : p + adjustment h e = socialCost h p e := rfl

theorem leakage_example : (3 / 2 : ℝ) < 1 + 1 * 1 ∧ socialCost 1 1 1 < socialCost 1 (3 / 2) 2 := by
  unfold socialCost
  norm_num

theorem adjustment_clean (h : ℝ) : adjustment h 0 = 0 := by simp [adjustment]

theorem club_tariff_on_clean {h t : ℝ} (ht : 0 < t) : adjustment h 0 < t := by
  rw [adjustment_clean]; exact ht

theorem credit_total (h r e : ℝ) : r * e + (adjustment h e - r * e) = h * e := by
  simp [adjustment]

theorem credit_revenue_mono {r r' e x : ℝ} (hr : r ≤ r') (he : 0 ≤ e) (hx : 0 ≤ x) : r * e * x ≤ r' * e * x :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr he) hx

end Border

section Alliance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allyPay (θ : ι → ℝ) (B : ℝ → ℝ) (g : ι → ℝ) (i : ι) : ℝ := θ i * B (∑ j, g j) - g i

def IsNash (θ : ι → ℝ) (B : ℝ → ℝ) (g : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ g i) ∧ ∀ i (x : ℝ), 0 ≤ x → allyPay θ B (Function.update g i x) i ≤ allyPay θ B g i

theorem largest_pays_all {θ : ι → ℝ} {B : ℝ → ℝ} (hB : Monotone B) {i₀ : ι} (hθ : ∀ i, θ i ≤ θ i₀)
    (hθ0 : ∀ i, 0 ≤ θ i) {G : ℝ} (hG : 0 ≤ G) (hopt : ∀ y, 0 ≤ y → θ i₀ * B y - y ≤ θ i₀ * B G - G) :
    IsNash θ B (Pi.single i₀ G) := by
  refine ⟨fun i => ?_, fun i x hx => ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simpa using hG
    · simp [hi]
  have hs0 : ∑ j, (Pi.single i₀ G : ι → ℝ) j = G := by simp
  unfold allyPay
  rw [hs0]
  by_cases hi : i = i₀
  · subst hi
    have hu : Function.update (Pi.single i G : ι → ℝ) i x = Pi.single i x := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [hu]
    simpa using hopt x hx
  · have hu : Function.update (Pi.single i₀ G : ι → ℝ) i x = fun j => Pi.single i₀ G j + Pi.single i x j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    have hs1 : ∑ j, (Pi.single i x : ι → ℝ) j = x := by simp
    have e1 : (Pi.single i₀ G : ι → ℝ) i = 0 := by simp [hi]
    have e2 : (Pi.single i x : ι → ℝ) i = x := by simp
    rw [hu, Finset.sum_add_distrib, hs0, hs1]
    simp only [e1, e2]
    have h1 := hopt (G + x) (by linarith)
    have hBm : B G ≤ B (G + x) := hB (by linarith)
    have h2 : θ i * (B (G + x) - B G) ≤ θ i₀ * (B (G + x) - B G) :=
      mul_le_mul_of_nonneg_right (hθ i) (by linarith)
    have h3 := hθ0 i
    nlinarith

theorem largest_bears_all {i₀ : ι} (G : ℝ) : ∑ j, (Pi.single i₀ G : ι → ℝ) j = (Pi.single i₀ G : ι → ℝ) i₀ := by
  simp

end Alliance

section Oceans

theorem nonrival_charge_waste {π H : ℝ → ℝ} (hH : ∀ q, H q = 0) {x y : ℝ} (hy : π y < π x) :
    π y - H y < π x - H x := by
  rw [hH, hH]; linarith

theorem open_access_dissipates {p c E E' : ℝ} {Y : ℝ → ℝ} (hoa : p * Y E = c * E) (hpos : 0 < p * Y E' - c * E') :
    p * Y E - c * E = 0 ∧ p * Y E - c * E < p * Y E' - c * E' := by
  constructor <;> linarith

theorem charge_restores {p c Es : ℝ} {Y : ℝ → ℝ} (hE : 0 < Es) :
    p * Y Es = (c + (p * Y Es - c * Es) / Es) * Es ∧ (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es := by
  have h : (p * Y Es - c * Es) / Es * Es = p * Y Es - c * Es := div_mul_cancel₀ _ hE.ne'
  refine ⟨?_, h⟩
  rw [add_mul, h]; ring

theorem charge_unique {p c τ E Es : ℝ} {Y : ℝ → ℝ} (hdec : StrictAntiOn (fun E => p * Y E / E) (Set.Ioi 0))
    (hE : 0 < E) (hEs : 0 < Es) (h : p * Y E / E = c + τ) (hs : p * Y Es / Es = c + τ) : E = Es :=
  hdec.injOn hE hEs (h.trans hs.symm)

variable {W : World} {C : Contract W}

theorem coastal_rent_in_trust [Nonempty C.State] [DecidableEq W.Being] {K O : Finset W.Being} (hdisj : Disjoint K O)
    (hK : K.Nonempty) (hO : O.Nonempty) {lc lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ K ∪ O, C.chance b = w0) (hk : ∀ s b, b ∈ K → C.welfare lc s b = x + R / K.card)
    (ho : ∀ s b, b ∈ O → C.welfare lc s b = x)
    (ht : ∀ s b, b ∈ K ∪ O → C.welfare lt s b = x + R / (K ∪ O).card)
    (hout : ∀ s b, b ∉ K ∪ O → C.welfare lc s b = C.welfare lt s b) : C.Superior lt lc :=
  Contract.superior_of_trust hdisj hK hO hR hch hk ho ht hout

theorem coastal_not_justified [Nonempty C.State] [DecidableEq W.Being] {K O : Finset W.Being}
    (hdisj : Disjoint K O) (hK : K.Nonempty) (hO : O.Nonempty) {lc lt : C.Law} {w0 x R : ℝ} (hR : 0 < R)
    (hch : ∀ b ∈ K ∪ O, C.chance b = w0) (hk : ∀ s b, b ∈ K → C.welfare lc s b = x + R / K.card)
    (ho : ∀ s b, b ∈ O → C.welfare lc s b = x)
    (ht : ∀ s b, b ∈ K ∪ O → C.welfare lt s b = x + R / (K ∪ O).card)
    (hout : ∀ s b, b ∉ K ∪ O → C.welfare lc s b = C.welfare lt s b) (hlt : lt ∈ C.feasible) :
    ¬ C.Justified lc :=
  Contract.not_justified_of_superior hlt (coastal_rent_in_trust hdisj hK hO hR hch hk ho ht hout)

theorem marine_habitat_protected {t e₀ : ℝ} {l : C.Law} (hF : Contract.Floor C t l) {p : Place} {h : ℝ → ℝ}
    {P : W.Being → Prop} (hD : Contract.Dependent C l p h P) (hlow : ∀ e, e < e₀ → h e < t) (s : C.State)
    (n : ℕ) : e₀ ≤ C.env l s p n :=
  Contract.floor_protects_habitat hF hD hlow s n

theorem marine_take_weighed [Nonempty C.State] {lK lS : C.Law} {a : W.Being} {G : Finset W.Being}
    (haG : a ∉ G) {g D m : ℝ} (hg : 0 ≤ g) (hD : 0 < D)
    (hgain : ∀ s b, b ∈ G → C.welfare lK s b = C.welfare lS s b + g)
    (hloss : ∀ s, C.welfare lK s a = C.welfare lS s a - D)
    (hrest : ∀ s b, b ∉ G → b ≠ a → C.welfare lK s b = C.welfare lS s b)
    (hmg : ∀ s b, b ∈ G → m ≤ C.welfare lS s b) (hma : ∀ s, C.welfare lS s a ≤ m) :
    C.Superior lS lK ↔ g * ∑ b ∈ G, C.chance b ≤ D * C.chance a :=
  Animals.killing_weighed_at_standing haG hg hD hgain hloss hrest hmg hma

end Oceans

section Polar

variable {W : World} {C : Contract W}

structure NonRival (C : Contract W) (lC lO : C.Law) (K : Finset W.Being) (v : ℝ) : Prop where
  claimants : ∀ s b, b ∈ K → C.welfare lO s b = C.welfare lC s b
  others : ∀ s b, b ∉ K → C.welfare lO s b = C.welfare lC s b + v
  pos : 0 < v

theorem NonRival.paretoBetter {lC lO : C.Law} {K : Finset W.Being} {v : ℝ} (h : NonRival C lC lO K v)
    (hb : ∃ b, b ∉ K) [Nonempty C.State] : C.ParetoBetter lO lC := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hbK : b ∈ K
    · rw [h.claimants s b hbK]
    · rw [h.others s b hbK]; linarith [h.pos]
  · obtain ⟨b, hbK⟩ := hb
    obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
    exact ⟨s, b, by rw [h.others s b hbK]; linarith [h.pos]⟩

theorem NonRival.not_justified {lC lO : C.Law} {K : Finset W.Being} {v : ℝ} (h : NonRival C lC lO K v)
    (hb : ∃ b, b ∉ K) [Nonempty C.State] (hO : lO ∈ C.feasible) : ¬ C.Justified lC :=
  fun hj => hj.2 lO hO (superior_of_paretoBetter (h.paretoBetter hb))

theorem moratorium_iff {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    d < ∑ s ∈ S, π s * max (X s) d - κ ↔ κ < ∑ s ∈ S, π s * max (X s - d) 0 :=
  Lex.option_value_iff hm X d κ

end Polar

section Defence

theorem concurrence_lowers_misuse {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : p * p < p :=
  Treaties.indep_lower h0 h1

theorem checked_defence_better {q D c M p : ℝ} (hM : 0 < M) (h0 : 0 < p) (h1 : p < 1) :
    q * D - c - p * M < q * D - c - p * p * M := by
  have := mul_lt_mul_of_pos_right (concurrence_lowers_misuse h0 h1) hM
  linarith

end Defence

section Redistribution

variable {W : World} {C : Contract W}

theorem global_equalize_superior {G : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ G → C.welfare le s b = MarketFailures.mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ MarketFailures.mean C G lu s) : C.Superior le lu :=
  MarketFailures.equalize_superior hin hout hne

theorem direct_paretoBetter {e : W.Being} {lD lG : C.Law} {d gv cv : W.Being → ℝ}
    (h : Contract.Captured C e lD lG d gv cv) (he : W.actor e) (hg : ∀ b, gv b ≤ d b) (hc : ∀ b, cv b ≤ d b)
    (hlt : ∃ b, cv b < d b) : C.ParetoBetter lD lG := by
  refine ⟨fun s b => ?_, ?_⟩
  · rw [h.none s b]
    by_cases hs : C.bad s e
    · rw [h.captured s b hs]; exact hc b
    · rw [h.honest s b hs]; exact hg b
  · obtain ⟨s, hs⟩ := Contract.exists_bad (C := C) he
    obtain ⟨b, hb⟩ := hlt
    exact ⟨s, b, by rw [h.none s b, h.captured s b hs]; exact hb⟩

theorem direct_superior {e : W.Being} {lD lG : C.Law} {d gv cv : W.Being → ℝ}
    (h : Contract.Captured C e lD lG d gv cv)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lG s b ≤ Contract.mass C * d b)
    (hlt : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lG s b < Contract.mass C * d b) : C.Superior lD lG :=
  h.rejected hle hlt

theorem screen_iff (B n N k : ℝ) : B / N < B / n - k ↔ k < B / n - B / N := by
  constructor <;> intro h <;> linarith

theorem unscreened_worse {B N k : ℝ} (hk : 0 < k) : B / N - k < B / N := by linarith

end Redistribution

namespace Models

open Worlds.Kinds (mk worldK B mk_badMinority)

inductive LW

  | charge

  | build
  deriving DecidableEq

noncomputable def wWL : LW → Fin 3 → B → ℝ
  | .charge, _, b => if b = 0 then 1 else 2
  | .build, _, _ => 5

noncomputable def wWC : LW → Fin 3 → B → ℝ
  | .charge, _, _ => 6
  | .build, _, _ => 5

noncomputable abbrev cWL : Contract worldK := mk LW Set.univ wWL

noncomputable abbrev cWC : Contract worldK := mk LW Set.univ wWC

theorem weakest_results : cWL.Justified .build ∧ ¬ cWL.Justified .charge ∧ BadMinority cWL := by
  have hle : ∀ s b, cWL.welfare .charge s b ≤ cWL.welfare .build s b := fun s b => by
    show wWL .charge s b ≤ wWL .build s b
    simp only [wWL]; split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_better (Set.mem_univ _) hle
    ⟨0, 0, by show wWL .charge 0 0 < wWL .build 0 0; norm_num [wWL]⟩, mk_badMinority⟩
  cases l' with
  | charge => exact not_superior_of_le hle
  | build => exact superior_irrefl _

theorem capacity_needed : cWC.Justified .charge ∧ ¬ cWC.Justified .build ∧ BadMinority cWC := by
  have hle : ∀ s b, cWC.welfare .build s b ≤ cWC.welfare .charge s b := fun s b => by
    show wWC .build s b ≤ wWC .charge s b
    norm_num [wWC]
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_better (Set.mem_univ _) hle
    ⟨0, 0, by show wWC .build 0 0 < wWC .charge 0 0; norm_num [wWC]⟩, mk_badMinority⟩
  cases l' with
  | charge => exact superior_irrefl _
  | build => exact not_superior_of_le hle

inductive LA

  | nash

  | perBeing
  deriving DecidableEq

noncomputable def wA : LA → Fin 3 → B → ℝ
  | .nash, _, b => if b = 0 then 3 else 6
  | .perBeing, _, _ => 5

noncomputable abbrev cA : Contract worldK := mk LA Set.univ wA

theorem alliance_results : cA.Superior .perBeing .nash ∧ cA.Justified .perBeing ∧ ¬ cA.Justified .nash ∧
    BadMinority cA := by
  have hsup : cA.Superior .perBeing .nash := by
    refine superior_of_equalize (G := Finset.univ) (m := fun _ => 5) (w0 := 1) (fun _ _ => rfl)
      (fun s b _ => rfl) (fun s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb) ⟨0, 0, Finset.mem_univ _, ?_⟩
    · show ∑ b : B, wA .nash s b ≤ (Finset.univ : Finset B).card * 5
      simp [Fin.sum_univ_three, wA]
      norm_num
    · show wA .nash 0 0 < 5
      norm_num [wA]
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    mk_badMinority⟩
  cases l' with
  | nash => exact Contract.superior_asymm hsup
  | perBeing => exact superior_irrefl _

inductive LP

  | claims

  | open_
  deriving DecidableEq

noncomputable def wP : LP → Fin 3 → B → ℝ
  | .claims, _, b => if b = 0 then 5 else 3
  | .open_, _, _ => 5

noncomputable def wR : LP → Fin 3 → B → ℝ
  | .claims, _, b => if b = 0 then 9 else 5
  | .open_, _, _ => 4

noncomputable abbrev cP : Contract worldK := mk LP Set.univ wP

noncomputable abbrev cPR : Contract worldK := mk LP Set.univ wR

theorem polar_results : NonRival cP .claims .open_ {0} 2 ∧ cP.Justified .open_ ∧ ¬ cP.Justified .claims ∧
    BadMinority cP := by
  have hN : NonRival cP .claims .open_ {0} 2 := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, by norm_num⟩
    · rw [Finset.mem_singleton] at hb
      subst hb
      show wP .open_ s 0 = wP .claims s 0
      norm_num [wP]
    · rw [Finset.mem_singleton] at hb
      show wP .open_ s b = wP .claims s b + 2
      simp only [wP, hb, ite_false]
      norm_num
  have hnj := hN.not_justified ⟨1, by decide⟩ (Set.mem_univ _)
  have hle : ∀ s b, cP.welfare .claims s b ≤ cP.welfare .open_ s b := (hN.paretoBetter ⟨1, by decide⟩).1
  refine ⟨hN, ⟨Set.mem_univ _, fun l' _ => ?_⟩, hnj, mk_badMinority⟩
  cases l' with
  | claims => exact not_superior_of_le hle
  | open_ => exact superior_irrefl _

theorem rival_results : cPR.Superior .claims .open_ ∧ cPR.Justified .claims ∧ ¬ cPR.Justified .open_ ∧
    BadMinority cPR := by
  have hle : ∀ s b, cPR.welfare .open_ s b ≤ cPR.welfare .claims s b := fun s b => by
    show wR .open_ s b ≤ wR .claims s b
    simp only [wR]; split_ifs <;> norm_num
  have hsup : cPR.Superior .claims .open_ :=
    superior_of_paretoBetter ⟨hle, 0, 0, by show wR .open_ 0 0 < wR .claims 0 0; norm_num [wR]⟩
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    mk_badMinority⟩
  cases l' with
  | claims => exact superior_irrefl _
  | open_ => exact not_superior_of_le hle

inductive LR

  | direct

  | gov
  deriving DecidableEq

noncomputable def wRd (d : ℝ) : LR → Fin 3 → B → ℝ
  | .direct, _, _ => d
  | .gov, s, _ => if s = 0 then 1 else 5

noncomputable abbrev cR (d : ℝ) : Contract worldK := mk LR Set.univ (wRd d)

theorem captured_R (d : ℝ) :
    Contract.Captured (cR d) 0 .direct .gov (fun _ => d) (fun _ => 5) (fun _ => 1) := by
  refine ⟨fun s b => rfl, fun s b hs => ?_, fun s b hs => ?_⟩
  · show (if s = 0 then (1 : ℝ) else 5) = 5
    rw [ite_eq_right hs]
  · show (if s = 0 then (1 : ℝ) else 5) = 1
    rw [ite_eq_left hs]

theorem gov_mean (d : ℝ) (b : B) : ∑ s ∈ (cR d).states, (cR d).prob s * (cR d).welfare .gov s b = 11 := by
  show ∑ s : Fin 3, (1 : ℝ) * (if s = 0 then (1 : ℝ) else 5) = 11
  simp [Fin.sum_univ_three]
  norm_num

theorem mass_R (d : ℝ) : Contract.mass (cR d) = 3 := by
  show ∑ s : Fin 3, (1 : ℝ) = 3
  simp

theorem direct_results : (cR 4).Superior .direct .gov ∧ (cR 4).Justified .direct ∧ ¬ (cR 4).Justified .gov ∧
    BadMinority (cR 4) := by
  have hsup : (cR 4).Superior .direct .gov :=
    direct_superior (captured_R 4) (fun b => by rw [gov_mean, mass_R]; norm_num)
      ⟨0, by rw [gov_mean, mass_R]; norm_num⟩
  refine ⟨hsup, ⟨Set.mem_univ _, fun l' _ => ?_⟩, Contract.not_justified_of_superior (Set.mem_univ _) hsup,
    mk_badMinority⟩
  cases l' with
  | direct => exact superior_irrefl _
  | gov => exact Contract.superior_asymm hsup

theorem direct_costly_split : (cR 3).Justified .direct ∧ (cR 3).Justified .gov ∧ BadMinority (cR 3) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  · cases l' with
    | direct => exact superior_irrefl _
    | gov =>
      exact not_superior_of_floor (t := 3) (fun s b => le_rfl)
        ⟨0, 0, by show (if (0 : Fin 3) = 0 then (1 : ℝ) else 5) < 3; norm_num⟩
  · cases l' with
    | gov => exact superior_irrefl _
    | direct =>
      exact (captured_R 3).util_not_beaten (fun b => by rw [gov_mean, mass_R]; norm_num)
        ⟨0, by rw [gov_mean, mass_R]; norm_num⟩

end Models

@[deprecated (since := "2026-12-11")] alias Aggregator := Aggregate.Aggregator
@[deprecated (since := "2026-12-11")] alias summation := Aggregate.summation
@[deprecated (since := "2026-12-11")] alias summation_update := Aggregate.summation_update
@[deprecated (since := "2026-12-11")] alias summation_mono := Aggregate.summation_mono
@[deprecated (since := "2026-12-11")] alias weakestLink := Aggregate.weakest
@[deprecated (since := "2026-12-11")] alias bestShot := Aggregate.bestShot
@[deprecated (since := "2026-12-11")] alias weakestLink_mono := Aggregate.weakest_mono
@[deprecated (since := "2026-12-11")] alias bestShot_mono := Aggregate.bestShot_mono
@[deprecated (since := "2026-12-11")] alias weakestLink_const := Aggregate.weakest_const

end Lex.GlobalGoods
