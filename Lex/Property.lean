import Lex.Assemble
import Lex.SharesGain
import Lex.BoundedRedistributable

open Finset Filter Topology

namespace Lex.Property

open Contract (total WithTransfers Redistributable not_justified_of_redistribution not_justified_of_surplus
  exists_selfish value_eq_states sum_chooser_le subset_upto state_le_of_equalize prefers_of_equalize
  superior_of_equalize copies_of_single chance_eq_of_human)

section Bridge

variable {W : World} {C : Contract W}

theorem redistributable_of_transfers {G : Finset W.Being} (h : Contract.Transfers C G) {l' : C.Law}
    (hl' : l' ∈ C.feasible) : Redistributable C G l' :=
  h.redistributable hl'

theorem transfers_iff_redistributable {G : Finset W.Being} :
    Contract.Transfers C G ↔ ∀ l' ∈ C.feasible, Redistributable C G l' :=
  Iff.rfl

end Bridge

section Commons

variable {ι : Type*}

def tot (G : Finset ι) (e : ι → ℝ) : ℝ := ∑ j ∈ G, e j

def surplus (A : ℝ → ℝ) (c X : ℝ) : ℝ := X * (A X - c)

def IsNash (G : Finset ι) (A : ℝ → ℝ) (c : ℝ) (e : ι → ℝ) : Prop :=
  ∀ i ∈ G, 0 ≤ e i ∧ ∀ y, 0 ≤ y → y * (A (y + (tot G e - e i)) - c) ≤ e i * (A (tot G e) - c)

def IsEfficient (A : ℝ → ℝ) (c Xs : ℝ) : Prop :=
  0 ≤ Xs ∧ ∀ X, 0 ≤ X → surplus A c X ≤ surplus A c Xs

theorem tot_nonneg {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) : 0 ≤ tot G e :=
  Finset.sum_nonneg fun i hi => (hN i hi).1

theorem le_others {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) {i j : ι} (hi : i ∈ G)
    (hj : j ∈ G) (hij : i ≠ j) : e i ≤ tot G e - e j := by
  classical
  have h1 : tot G e - e j = ∑ k ∈ G.erase j, e k := by
    unfold tot
    rw [← Finset.add_sum_erase G e hj]
    ring
  rw [h1]
  exact Finset.single_le_sum (fun k hk => (hN k (Finset.mem_of_mem_erase hk)).1)
    (Finset.mem_erase.2 ⟨hij, hi⟩)

theorem overuse {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hN : IsNash G A c e)
    (hX : IsEfficient A c Xs) (hA : StrictAntiOn A (Set.Ici 0)) {j : ι} (hj : j ∈ G)
    (hY : 0 < tot G e - e j) : Xs ≤ tot G e := by
  by_contra hlt
  push Not at hlt
  have hej := (hN j hj).1
  have h1 := (hN j hj).2 (Xs - (tot G e - e j)) (by linarith)
  rw [sub_add_cancel] at h1
  have hE0 : 0 ≤ tot G e := by linarith
  have h2 := hX.2 (tot G e) hE0
  have h3 : A Xs < A (tot G e) := hA (Set.mem_Ici.2 hE0) (Set.mem_Ici.2 (by linarith)) hlt
  unfold surplus at h2
  nlinarith [mul_pos hY (sub_pos.2 h3)]

theorem hasDerivAt_rent {A : ℝ → ℝ} {c Y x d : ℝ} (hA : HasDerivAt A d (x + Y)) :
    HasDerivAt (fun y => y * (A (y + Y) - c)) (A (x + Y) - c + x * d) x := by
  have h1 : HasDerivAt (fun y => A (y + Y)) d x := HasDerivAt.comp_add_const x Y hA
  convert (hasDerivAt_id' x).mul (h1.sub_const c) using 1
  ring

theorem hasDerivAt_social {A : ℝ → ℝ} {c Y x d : ℝ} (hA : HasDerivAt A d (x + Y)) :
    HasDerivAt (fun y => (y + Y) * (A (y + Y) - c)) (A (x + Y) - c + (x + Y) * d) x := by
  have h1 : HasDerivAt (fun y => A (y + Y)) d x := HasDerivAt.comp_add_const x Y hA
  convert ((hasDerivAt_id' x).add_const Y).mul (h1.sub_const c) using 1
  ring

theorem nash_foc {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) {i : ι} (hi : i ∈ G)
    (hpos : 0 < e i) {d : ℝ} (hA : HasDerivAt A d (tot G e)) : A (tot G e) - c + e i * d = 0 := by
  have hE : e i + (tot G e - e i) = tot G e := by ring
  have hA' : HasDerivAt A d (e i + (tot G e - e i)) := by rwa [hE]
  have hd := hasDerivAt_rent (c := c) hA'
  have hmax : IsLocalMax (fun y => y * (A (y + (tot G e - e i)) - c)) (e i) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy => ?_
    show y * (A (y + (tot G e - e i)) - c) ≤ e i * (A (e i + (tot G e - e i)) - c)
    rw [hE]
    exact (hN i hi).2 y (le_of_lt hy)
  have := hmax.hasDerivAt_eq_zero hd
  rwa [hE] at this

theorem nash_all_active {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) {i : ι}
    (hi : i ∈ G) (hpos : 0 < e i) {d : ℝ} (hA : HasDerivAt A d (tot G e)) (hd : d < 0) {j : ι} (hj : j ∈ G) :
    0 < e j := by
  rcases (hN j hj).1.lt_or_eq with h | h
  · exact h
  exfalso
  have hfoc := nash_foc hN hi hpos hA
  have hgt : c < A (tot G e) := by nlinarith [mul_neg_of_pos_of_neg hpos hd]
  have hle : ∀ y, 0 < y → A (tot G e + y) ≤ c := by
    intro y hy
    have h1 := (hN j hj).2 y hy.le
    rw [← h, sub_zero, zero_mul] at h1
    by_contra hc
    push Not at hc
    have : 0 < y * (A (y + tot G e) - c) := mul_pos hy (by rw [add_comm]; linarith)
    linarith
  have hlim : Tendsto A (𝓝[>] (tot G e)) (𝓝 (A (tot G e))) :=
    hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have : A (tot G e) ≤ c := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx => by
    have h2 := hle (x - tot G e) (sub_pos.2 hx)
    rwa [show tot G e + (x - tot G e) = x by ring] at h2)
  linarith

theorem open_access_inefficient {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hN : IsNash G A c e)
    (hX : IsEfficient A c Xs) {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) (hpi : 0 < e i) {d : ℝ}
    (hA : HasDerivAt A d (tot G e)) (hd : d < 0) : surplus A c (tot G e) < surplus A c Xs := by
  have hpj := nash_all_active hN hi hpi hA hd hj
  have hY : 0 < tot G e - e j := lt_of_lt_of_le hpi (le_others hN hi hj hij)
  by_contra hle
  push Not at hle
  have hE : e j + (tot G e - e j) = tot G e := by ring
  have hmax : IsLocalMax (fun y => (y + (tot G e - e j)) * (A (y + (tot G e - e j)) - c)) (e j) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hpj) fun y hy => ?_
    show (y + (tot G e - e j)) * (A (y + (tot G e - e j)) - c) ≤
      (e j + (tot G e - e j)) * (A (e j + (tot G e - e j)) - c)
    rw [hE]
    have h1 := hX.2 (y + (tot G e - e j)) (by linarith [Set.mem_Ioi.1 hy])
    unfold surplus at h1 hle
    linarith
  have hA' : HasDerivAt A d (e j + (tot G e - e j)) := by rwa [hE]
  have h1 := hmax.hasDerivAt_eq_zero (hasDerivAt_social (c := c) hA')
  have h2 := nash_foc hN hj hpj hA
  rw [hE] at h1
  nlinarith [mul_neg_of_pos_of_neg hY hd]

theorem strict_overuse {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hN : IsNash G A c e)
    (hX : IsEfficient A c Xs) (hAs : StrictAntiOn A (Set.Ici 0)) {i j : ι} (hi : i ∈ G) (hj : j ∈ G)
    (hij : i ≠ j) (hpi : 0 < e i) {d : ℝ} (hA : HasDerivAt A d (tot G e)) (hd : d < 0) : Xs < tot G e := by
  have hY : 0 < tot G e - e j := lt_of_lt_of_le hpi (le_others hN hi hj hij)
  refine lt_of_le_of_ne (overuse hN hX hAs hj hY) fun h => ?_
  have := open_access_inefficient hN hX hi hj hij hpi hA hd
  rw [← h] at this
  exact lt_irrefl _ this

theorem one_user_efficient {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} {i : ι} (hN : IsNash {i} A c e) :
    ∀ X, 0 ≤ X → surplus A c X ≤ surplus A c (e i) := by
  intro X hX
  have h := (hN i (Finset.mem_singleton_self i)).2 X hX
  simp only [tot, Finset.sum_singleton, sub_self, add_zero] at h
  exact h

theorem monotoneOn_of_concaveOn {f : ℝ → ℝ} {m : ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (hm0 : 0 ≤ m)
    (hmax : ∀ x, 0 ≤ x → f x ≤ f m) : MonotoneOn f (Set.Icc 0 m) := by
  intro a ha b hb hab
  rcases hab.lt_or_eq with hab | rfl
  · have hma : 0 < m - a := by linarith [hb.2]
    have ht0 : 0 ≤ (m - b) / (m - a) := div_nonneg (by linarith [hb.2]) hma.le
    have ht1 : 0 ≤ 1 - (m - b) / (m - a) := by
      rw [sub_nonneg, div_le_one hma]
      linarith
    have key := hf.2 (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hm0) ht0 ht1 (by ring)
    have hb' : (m - b) / (m - a) * a + (1 - (m - b) / (m - a)) * m = b := by
      field_simp
      ring
    simp only [smul_eq_mul] at key
    rw [hb'] at key
    have hfa := hmax a ha.1
    nlinarith [mul_nonneg ht1 (sub_nonneg.2 hfa)]
  · exact le_rfl

theorem quota_best {A : ℝ → ℝ} {c Xs : ℝ} (hA : AntitoneOn A (Set.Ici 0))
    (hS : MonotoneOn (surplus A c) (Set.Icc 0 Xs)) {qi Y : ℝ} (hY : 0 ≤ Y) (hsum : qi + Y = Xs) {y : ℝ}
    (hy0 : 0 ≤ y) (hyq : y ≤ qi) : y * (A (y + Y) - c) ≤ qi * (A (qi + Y) - c) := by
  have h1 := hS ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : y + Y ≤ qi + Y)
  have h2 := hA (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ y + Y)) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ qi + Y))
    (by linarith : y + Y ≤ qi + Y)
  unfold surplus at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hY]

theorem proportional_quota_ge {A : ℝ → ℝ} {c Xs E ei : ℝ} (hE : 0 < E) (hei : 0 ≤ ei)
    (hS : surplus A c E ≤ surplus A c Xs) : ei * (A E - c) ≤ ei * Xs / E * (A Xs - c) := by
  unfold surplus at hS
  have h := mul_le_mul_of_nonneg_left hS (div_nonneg hei hE.le)
  have e1 : ei / E * (E * (A E - c)) = ei * (A E - c) := by
    rw [← mul_assoc, div_mul_cancel₀ ei hE.ne']
  have e2 : ei / E * (Xs * (A Xs - c)) = ei * Xs / E * (A Xs - c) := by ring
  linarith

theorem proportional_quota_gt {A : ℝ → ℝ} {c Xs E ei : ℝ} (hE : 0 < E) (hei : 0 < ei)
    (hS : surplus A c E < surplus A c Xs) : ei * (A E - c) < ei * Xs / E * (A Xs - c) := by
  unfold surplus at hS
  have h := mul_lt_mul_of_pos_left hS (div_pos hei hE)
  have e1 : ei / E * (E * (A E - c)) = ei * (A E - c) := by
    rw [← mul_assoc, div_mul_cancel₀ ei hE.ne']
  have e2 : ei / E * (Xs * (A Xs - c)) = ei * Xs / E * (A Xs - c) := by ring
  linarith

theorem linear_efficient {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    IsEfficient (fun X => a - b * X) c ((a - c) / (2 * b)) := by
  refine ⟨div_nonneg (by linarith) (by linarith), fun X _ => ?_⟩
  unfold surplus
  have key : (a - c) / (2 * b) * (a - b * ((a - c) / (2 * b)) - c) - X * (a - b * X - c) =
      (a - c - 2 * b * X) ^ 2 / (4 * b) := by
    field_simp
    ring
  have : 0 ≤ (a - c - 2 * b * X) ^ 2 / (4 * b) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem linear_nash {a b c : ℝ} (hb : 0 < b) (hac : c < a) (G : Finset ι) :
    IsNash G (fun X => a - b * X) c (fun _ => (a - c) / ((G.card + 1) * b)) := by
  intro i _
  have hn : (0 : ℝ) < G.card + 1 := by positivity
  have hx' : (G.card + 1) * b * ((a - c) / ((G.card + 1) * b)) = a - c := by
    field_simp
  have htot : tot G (fun _ => (a - c) / ((G.card + 1) * b)) = G.card * ((a - c) / ((G.card + 1) * b)) := by
    simp [tot, Finset.sum_const, nsmul_eq_mul]
  refine ⟨div_nonneg (by linarith) (by positivity), fun y _ => ?_⟩
  rw [htot]
  generalize hxdef : (a - c) / ((G.card + 1) * b) = x at hx' ⊢
  have e1 : (G.card + 1) * b * x * y = (a - c) * y := by rw [hx']
  have e2 : (G.card + 1) * b * x * x = (a - c) * x := by rw [hx']
  nlinarith [mul_nonneg hb.le (sq_nonneg (x - y))]

theorem linear_overuse {a b c n : ℝ} (hb : 0 < b) (hac : c < a) (hn : 1 < n) :
    (a - c) / (2 * b) < n * ((a - c) / ((n + 1) * b)) ∧
    surplus (fun X => a - b * X) c ((a - c) / (2 * b)) -
      surplus (fun X => a - b * X) c (n * ((a - c) / ((n + 1) * b))) =
      (a - c) ^ 2 * (n - 1) ^ 2 / (4 * b * (n + 1) ^ 2) ∧
    0 < (a - c) ^ 2 * (n - 1) ^ 2 / (4 * b * (n + 1) ^ 2) := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have key : n * ((a - c) / ((n + 1) * b)) - (a - c) / (2 * b) = (a - c) * (n - 1) / (2 * b * (n + 1)) := by
      field_simp
      ring
    have : 0 < (a - c) * (n - 1) / (2 * b * (n + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  · unfold surplus
    field_simp
    ring
  · exact div_pos (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)) (by positivity)

variable {W : World} {C : Contract W}

structure Commons (C : Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ)
    (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ) : Prop where
  actor : ∀ b ∈ G, W.actor b
  two : ∃ i ∈ G, ∃ j ∈ G, i ≠ j
  nash : IsNash G A c e
  efficient : IsEfficient A c Xs
  used : 0 < tot G e
  smooth : HasDerivAt A d (tot G e)
  crowding : d < 0
  open_welfare : ∀ s, ∀ b ∈ G, C.welfare lo s b = κ s b + e b * (A (tot G e) - c)
  quota_welfare : ∀ s, ∀ b ∈ G, C.welfare lq s b = κ s b + e b * Xs / tot G e * (A Xs - c)
  outside : ∀ s b, b ∉ G → C.welfare lo s b ≤ C.welfare lq s b

theorem Commons.paretoBetter {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ}
    {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ} (hC : Commons C G lo lq A c Xs d e κ) :
    C.ParetoBetter lq lo := by
  have hE : 0 < tot G e := hC.used
  have hS := hC.efficient.2 (tot G e) hE.le
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ G, 0 < e i := by
    by_contra hno
    push Not at hno
    have : tot G e ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ G, i ≠ j := by
    obtain ⟨a, ha, b, hb, hab⟩ := hC.two
    by_cases hia : i = a
    · exact ⟨b, hb, by rw [hia]; exact hab⟩
    · exact ⟨a, ha, hia⟩
  have hlt := open_access_inefficient hC.nash hC.efficient hi hj hij hpi hC.smooth hC.crowding
  obtain ⟨s₀, -⟩ := exists_selfish (C := C) (hC.actor i hi)
  refine ⟨fun s b => ?_, s₀, i, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hC.open_welfare s b hb, hC.quota_welfare s b hb]
      have := proportional_quota_ge (A := A) (c := c) hE (hC.nash b hb).1 hS
      linarith
    · exact hC.outside s b hb
  · rw [hC.open_welfare s₀ i hi, hC.quota_welfare s₀ i hi]
    have := proportional_quota_gt (A := A) (c := c) hE hpi hlt
    linarith

theorem quotas_superior {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ} {e : W.Being → ℝ}
    {κ : C.State → W.Being → ℝ} (hC : Commons C G lo lq A c Xs d e κ) : C.Superior lq lo :=
  Contract.superior_of_paretoBetter hC.paretoBetter

theorem openAccess_not_justified {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ}
    {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ} (hC : Commons C G lo lq A c Xs d e κ)
    (hq : lq ∈ C.feasible) : ¬ C.Justified lo :=
  fun h => h.efficient ⟨lq, hq, hC.paretoBetter⟩

end Commons

section Coase

variable {X : Type*}

def joint (uA uB : X → ℝ) (x : X) : ℝ := uA x + uB x

def Bargain (uA uB : X → ℝ) (dA dB : ℝ) (x : X) (t : ℝ) : Prop :=
  dA ≤ uA x + t ∧ dB ≤ uB x - t ∧
    ∀ x' t', uA x + t ≤ uA x' + t' → uB x - t ≤ uB x' - t' → uA x' + t' = uA x + t ∧ uB x' - t' = uB x - t

theorem coase {uA uB : X → ℝ} {dA dB : ℝ} {x : X} {t : ℝ} (h : Bargain uA uB dA dB x t) (x' : X) :
    joint uA uB x' ≤ joint uA uB x := by
  by_contra hlt
  push Not at hlt
  unfold joint at hlt
  have := h.2.2 x' (t + uA x - uA x' + (uA x' + uB x' - (uA x + uB x)) / 2) (by linarith) (by linarith)
  linarith [this.1]

theorem coase_exists {uA uB : X → ℝ} {dA dB : ℝ} {xs : X} (hxs : ∀ x, joint uA uB x ≤ joint uA uB xs)
    (hd : dA + dB ≤ joint uA uB xs) :
    Bargain uA uB dA dB xs (dA - uA xs + (joint uA uB xs - dA - dB) / 2) := by
  unfold joint at hxs hd ⊢
  refine ⟨by linarith, by linarith, fun x' t' h1 h2 => ?_⟩
  have := hxs x'
  constructor <;> linarith

theorem holder_gains {uA uB : X → ℝ} {xA xB xs : X} (hA : ∀ x, uA x ≤ uA xA) (hB : ∀ x, uB x ≤ uB xB) :
    uA xB + (joint uA uB xs - uA xB - uB xB) / 2 ≤ uA xA + (joint uA uB xs - uA xA - uB xA) / 2 := by
  have h1 := hA xB
  have h2 := hB xA
  linarith

def reached (S d τ : ℝ) : ℝ := max d (S - τ)

theorem reached_zero {S d : ℝ} (h : d ≤ S) : reached S d 0 = S := by
  unfold reached
  rw [sub_zero, max_eq_right h]

theorem reached_eff {S τ : ℝ} (hτ : 0 ≤ τ) : reached S S τ = S :=
  max_eq_left (by linarith)

theorem reached_lt {S d τ : ℝ} (hτ : 0 < τ) (hd : d < S) : reached S d τ < S :=
  max_lt hd (by linarith)

theorem reached_absent {S d τ : ℝ} (h : S - d ≤ τ) : reached S d τ = d :=
  max_eq_left (by linarith)

theorem assignment_matters {S dw τ : ℝ} (hτ : 0 < τ) (hdw : dw < S) : reached S dw τ < reached S S τ := by
  rw [reached_eff hτ.le]
  exact reached_lt hτ hdw

def toDoer (g h τ : ℝ) : ℝ := reached (max (g - h) 0) (g - h) τ

def toNeighbour (g h τ : ℝ) : ℝ := reached (max (g - h) 0) 0 τ

theorem right_to_higher_value {g h τ : ℝ} (hτ : 0 < τ) :
    (h < g → toNeighbour g h τ < toDoer g h τ) ∧ (g < h → toDoer g h τ < toNeighbour g h τ) := by
  constructor
  · intro hgh
    unfold toNeighbour toDoer
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ g - h)]
    exact assignment_matters hτ (by linarith)
  · intro hgh
    unfold toNeighbour toDoer
    rw [max_eq_right (by linarith : g - h ≤ 0)]
    exact assignment_matters hτ (by linarith)

theorem cheaper_avoider {h a b τ : ℝ} (hτ : 0 < τ) (hab : a < b) (hah : a < h) :
    min (min h a) (min h (min a b) + τ) = a ∧ a < min (min h b) (min h (min a b) + τ) := by
  have e : min h (min a b) = a := by rw [min_eq_left hab.le, min_eq_right hah.le]
  rw [e, min_eq_right hah.le, min_eq_left (by linarith : a ≤ a + τ)]
  exact ⟨rfl, lt_min (lt_min hah hab) (by linarith)⟩

variable {W : World} {C : Contract W}

theorem coase_veil_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lr lw : C.Law} {κ : C.State → ℝ}
    {S dw τ : ℝ} (hS : Contract.SharesGain C G lw lr) (hout : ∀ s b, b ∉ G → C.welfare lw s b ≤ C.welfare lr s b)
    (hr : ∀ s, total C G lr s = κ s + reached S S τ) (hw : ∀ s, total C G lw s = κ s + reached S dw τ)
    (hτ : 0 < τ) (hdw : dw < S) : ¬ C.Justified lw :=
  hS.not_justified_of_total hout hw hr (assignment_matters hτ hdw)

theorem coase_veil [Nonempty C.State] {G : Finset W.Being} {lr lw : C.Law} {κ : C.State → ℝ} {S dw τ : ℝ}
    (hR : Redistributable C G lr) (hout : ∀ s b, b ∉ G → C.welfare lw s b ≤ C.welfare lr s b)
    (hr : ∀ s, total C G lr s = κ s + reached S S τ) (hw : ∀ s, total C G lw s = κ s + reached S dw τ)
    (hτ : 0 < τ) (hdw : dw < S) : ¬ C.Justified lw :=
  coase_veil_of_sharesGain (hR.sharesGain fun s => by rw [hw s, hr s]; linarith [assignment_matters hτ hdw]) hout hr
    hw hτ hdw

theorem right_to_higher_value_veil_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lN : C.Law}
    {κ : C.State → ℝ} {g h τ : ℝ} (hτ : 0 < τ) (hD : ∀ s, total C G lD s = κ s + toDoer g h τ)
    (hN : ∀ s, total C G lN s = κ s + toNeighbour g h τ) :
    (h < g → Contract.SharesGain C G lN lD → (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) →
      ¬ C.Justified lN) ∧
    (g < h → Contract.SharesGain C G lD lN → (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) →
      ¬ C.Justified lD) :=
  ⟨fun hgh hS hout => hS.not_justified_of_total hout hN hD ((right_to_higher_value hτ).1 hgh),
    fun hgh hS hout => hS.not_justified_of_total hout hD hN ((right_to_higher_value hτ).2 hgh)⟩

theorem right_to_higher_value_veil [Nonempty C.State] {G : Finset W.Being} {lD lN : C.Law} {κ : C.State → ℝ}
    {g h τ : ℝ} (hτ : 0 < τ) (hD : ∀ s, total C G lD s = κ s + toDoer g h τ)
    (hN : ∀ s, total C G lN s = κ s + toNeighbour g h τ) :
    (h < g → Redistributable C G lD → (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) →
      ¬ C.Justified lN) ∧
    (g < h → Redistributable C G lN → (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) →
      ¬ C.Justified lD) := by
  have H := right_to_higher_value_veil_of_sharesGain (G := G) hτ hD hN
  exact ⟨fun hgh hR hout => H.1 hgh (hR.sharesGain fun s => by
      rw [hN s, hD s]; linarith [(right_to_higher_value hτ).1 hgh]) hout,
    fun hgh hR hout => H.2 hgh (hR.sharesGain fun s => by
      rw [hD s, hN s]; linarith [(right_to_higher_value hτ).2 hgh]) hout⟩

theorem coase_zero_tc_veil_of_sharesGain {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hS : Contract.SharesGain C G l l') (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ (C.Justified l → C.Justified l'') := by
  classical
  obtain ⟨l'', hl'', hout'', htot, hge⟩ := Contract.sharesGain_iff.1 hS
  have heq : ∀ s b, C.welfare l'' s b = C.welfare l s b := by
    intro s b
    by_cases hb : b ∈ G
    · have hsum : total C G l'' s = total C G l s := by
        rw [htot s, hl s, hl' s, reached_zero hd, reached_zero hd']
      have hz : ∑ c ∈ G, (C.welfare l'' s c - C.welfare l s c) = 0 := by
        rw [Finset.sum_sub_distrib]
        unfold total at hsum
        linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg fun c hc => sub_nonneg.2 (hge s c hc)).1 hz b hb
      linarith
    · rw [hout'' s b hb, hout s b hb]
  refine ⟨l'', hl'', fun s b => ?_, heq, fun h => Contract.justified_congr h hl'' heq⟩
  rw [heq s b]
  by_cases hb : b ∈ G
  · rw [ite_eq_left hb]
    ring
  · rw [ite_eq_right hb, add_zero, hout s b hb]

theorem coase_zero_tc_veil {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : Redistributable C G l') (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ (C.Justified l → C.Justified l'') :=
  coase_zero_tc_veil_of_sharesGain
    (hR.sharesGain fun s => le_of_eq (by rw [hl s, hl' s, reached_zero hd, reached_zero hd'])) hd hd' hl hl' hout

end Coase

section Trust

theorem owner_takes_all {p : ℝ → ℝ} {R c : ℝ} (hp : StrictMonoOn p (Set.Icc 0 R)) (hc : c ∈ Set.Icc 0 R)
    (hbest : p R ≤ p c) : c = R := by
  by_contra hne
  have hlt : c < R := lt_of_le_of_ne hc.2 hne
  have := hp hc ⟨hc.1.trans hc.2, le_rfl⟩ hlt
  linarith

theorem bequest_takes_half {u : ℝ → ℝ} {R β c : ℝ} (hu : StrictMonoOn u (Set.Icc 0 R)) (hβ : β < 1)
    (hc : c ∈ Set.Icc 0 R) (hbest : ∀ c' ∈ Set.Icc 0 R, u c' + β * u (R - c') ≤ u c + β * u (R - c)) :
    R / 2 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hmem : R - c ∈ Set.Icc 0 R := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have h1 := hbest (R - c) hmem
  rw [sub_sub_cancel] at h1
  have h2 : u c < u (R - c) := hu hc hmem (by linarith)
  nlinarith [mul_pos (sub_pos.2 hβ) (sub_pos.2 h2)]

variable {W : World} {C : Contract W}

structure PresentOwnership (C : Contract W) (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ)
    (lvl : C.Action → ℝ) : Prop where
  owner_actor : W.actor owner
  distinct : owner ≠ later
  equal_chance : C.chance owner = C.chance later
  range : ∀ a, 0 ≤ lvl a ∧ lvl a ≤ R
  onto : ∃ a, lvl a = R
  payoff : ∀ s a, C.payoffIf lp s owner a = p (lvl a)
  self_only : StrictMonoOn p (Set.Icc 0 R)
  owner_welfare : ∀ s, C.welfare lp s owner = u (lvl (C.act lp s owner))
  later_welfare : ∀ s, C.welfare lp s later = u (R - lvl (C.act lp s owner))
  trust_owner : ∀ s, C.welfare lt s owner = u (R / 2)
  trust_later : ∀ s, C.welfare lt s later = u (R / 2)
  others : ∀ s b, b ≠ owner → b ≠ later → C.welfare lp s b = C.welfare lt s b
  concave : ConcaveOn ℝ (Set.Icc 0 R) u
  increasing : u 0 < u (R / 2)

theorem PresentOwnership.runs_down {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ}
    {lvl : C.Action → ℝ} (hP : PresentOwnership C lp lt owner later u p R lvl) :
    ∃ s, lvl (C.act lp s owner) = R ∧ C.welfare lp s later = u 0 := by
  obtain ⟨s, hs⟩ := exists_selfish (C := C) hP.owner_actor
  obtain ⟨a₀, ha₀⟩ := hP.onto
  have h1 := C.self_interest lp s owner hP.owner_actor hs a₀
  rw [hP.payoff, hP.payoff, ha₀] at h1
  have hR := owner_takes_all hP.self_only (hP.range _) h1
  refine ⟨s, hR, ?_⟩
  rw [hP.later_welfare, hR, sub_self]

theorem trusteeship_superior {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ}
    {lvl : C.Action → ℝ} (hP : PresentOwnership C lp lt owner later u p R lvl) : C.Superior lt lp := by
  classical
  have hcard : (({owner, later} : Finset W.Being).card : ℝ) = 2 := by
    rw [Finset.card_pair_eq_two_iff.2 hP.distinct]
    norm_num
  refine superior_of_equalize (G := {owner, later}) (m := fun _ => u (R / 2)) (w0 := C.chance owner)
    (fun b hb => ?_) (fun s b hb => ?_) (fun s => ?_) (fun s b hb => ?_) ?_
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · rfl
    · rw [Finset.mem_singleton.1 hb, hP.equal_chance]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hP.trust_owner s
    · rw [Finset.mem_singleton.1 hb]
      exact hP.trust_later s
  · rw [Finset.sum_pair hP.distinct, hcard, hP.owner_welfare, hP.later_welfare]
    have hc := hP.range (C.act lp s owner)
    have key := hP.concave.2 (x := lvl (C.act lp s owner)) (y := R - lvl (C.act lp s owner))
      ⟨hc.1, hc.2⟩ ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at key
    have hmid : 1 / 2 * lvl (C.act lp s owner) + 1 / 2 * (R - lvl (C.act lp s owner)) = R / 2 := by ring
    rw [hmid] at key
    linarith
  · have h1 : b ≠ owner := fun h => hb (by rw [h]; exact Finset.mem_insert_self _ _)
    have h2 : b ≠ later := fun h => hb (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hP.others s b h1 h2
  · obtain ⟨s, -, hs⟩ := hP.runs_down
    exact ⟨s, later, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by rw [hs]; exact hP.increasing⟩

theorem presentOwnership_not_justified {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ}
    {lvl : C.Action → ℝ} (hP : PresentOwnership C lp lt owner later u p R lvl) (ht : lt ∈ C.feasible) :
    ¬ C.Justified lp :=
  fun h => h.2 lt ht (trusteeship_superior hP)

end Trust

section Takings

theorem compensation_efficient_iff {k v : ℝ} : (∀ V : ℝ, k < V ↔ v < V) ↔ k = v := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (h ((k + v) / 2)).1 (by linarith)
      linarith
    · have := (h ((k + v) / 2)).2 (by linarith)
      linarith
  · rintro rfl V
    rfl

theorem uncompensated_overtakes {v : ℝ} (hv : 0 < v) : ∃ V : ℝ, 0 < V ∧ V < v :=
  ⟨v / 2, by linarith, by linarith⟩

variable {W : World} {C : Contract W}

open Classical in

structure Takings (C : Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being)
    (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ) : Prop where
  official_actor : W.actor official
  equal_chance : ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b'
  target_mem : ∀ s, target s ∈ G
  two : 2 ≤ G.card
  parcel : 0 < v
  compensated : ∀ s, ∀ b ∈ G, C.welfare lk s b =
    w b + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0
  uncompensated : ∀ s, ∀ b ∈ G, C.welfare lu s b =
    w b + v - (if (C.bad s official ∨ 0 < V s) ∧ b = target s then v else 0) +
      if C.bad s official ∨ 0 < V s then V s / G.card else 0
  outside : ∀ s b, b ∉ G → C.welfare lu s b = C.welfare lk s b

theorem bad_official_harms_target {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Takings C G lk lu official target V v w) {s : C.State} (hs : C.bad s official) :
    C.welfare lu s (target s) < C.welfare lk s (target s) := by
  classical
  have hn : (2 : ℝ) ≤ G.card := by exact_mod_cast hT.two
  rw [hT.uncompensated s _ (hT.target_mem s), hT.compensated s _ (hT.target_mem s),
    ite_eq_left ⟨Or.inl hs, rfl⟩, ite_eq_left (Or.inl hs), ite_eq_left (Or.inl hs)]
  have e1 : (V s - v) / G.card = V s / G.card - v / G.card := by ring
  have e2 : v / G.card < v := div_lt_self hT.parcel (by linarith)
  linarith

theorem compensation_superior {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Takings C G lk lu official target V v w) {w0 : ℝ} (hw : ∀ b ∈ G, w b = w0) : C.Superior lk lu := by
  classical
  have hn : (2 : ℝ) ≤ G.card := by exact_mod_cast hT.two
  have hn0 : (G.card : ℝ) ≠ 0 := by linarith
  obtain ⟨s₁, hs₁⟩ := (C.bad_possible official hT.official_actor).1
  refine superior_of_equalize (G := G)
    (m := fun s => w0 + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0)
    (w0 := C.chance (target s₁)) (fun b hb => hT.equal_chance b hb _ (hT.target_mem s₁))
    (fun s b hb => by rw [hT.compensated s b hb, hw b hb]) (fun s => ?_) (fun s b hb => hT.outside s b hb) ?_
  · show ∑ b ∈ G, C.welfare lu s b ≤
      G.card * (w0 + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0)
    have ht := hT.target_mem s
    have hrest : ∀ b ∈ G.erase (target s), C.welfare lu s b =
        w0 + v + if C.bad s official ∨ 0 < V s then V s / G.card else 0 := by
      intro b hb
      rw [hT.uncompensated s b (Finset.mem_of_mem_erase hb), hw b (Finset.mem_of_mem_erase hb),
        ite_eq_right (fun h => Finset.ne_of_mem_erase hb h.2)]
      ring
    have hcard : ((G.erase (target s)).card : ℝ) = G.card - 1 := by
      rw [Finset.card_erase_of_mem ht, Nat.cast_sub (Finset.card_pos.2 ⟨_, ht⟩), Nat.cast_one]
    rw [← Finset.add_sum_erase G _ ht, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard,
      hT.uncompensated s _ ht, hw _ ht]
    have hVn : (G.card : ℝ) * (V s / G.card) = V s := by field_simp
    have hVvn : (G.card : ℝ) * ((V s - v) / G.card) = V s - v := by field_simp
    by_cases hb : C.bad s official
    · rw [ite_eq_left (⟨Or.inl hb, rfl⟩ : (C.bad s official ∨ 0 < V s) ∧ target s = target s),
        ite_eq_left (Or.inl hb : C.bad s official ∨ 0 < V s), ite_eq_left (Or.inl hb : C.bad s official ∨ v < V s)]
      linarith
    · by_cases hVv : v < V s
      · have hV0 : 0 < V s := lt_trans hT.parcel hVv
        rw [ite_eq_left (⟨Or.inr hV0, rfl⟩ : (C.bad s official ∨ 0 < V s) ∧ target s = target s),
          ite_eq_left (Or.inr hV0 : C.bad s official ∨ 0 < V s),
          ite_eq_left (Or.inr hVv : C.bad s official ∨ v < V s)]
        linarith
      · by_cases hV0 : 0 < V s
        · rw [ite_eq_left (⟨Or.inr hV0, rfl⟩ : (C.bad s official ∨ 0 < V s) ∧ target s = target s),
            ite_eq_left (Or.inr hV0 : C.bad s official ∨ 0 < V s),
            ite_eq_right (by tauto : ¬ (C.bad s official ∨ v < V s))]
          push Not at hVv
          linarith
        · rw [ite_eq_right (by tauto : ¬ ((C.bad s official ∨ 0 < V s) ∧ target s = target s)),
            ite_eq_right (by tauto : ¬ (C.bad s official ∨ 0 < V s)),
            ite_eq_right (by tauto : ¬ (C.bad s official ∨ v < V s))]
          linarith
  · refine ⟨s₁, target s₁, hT.target_mem s₁, ?_⟩
    have := bad_official_harms_target hT hs₁
    rw [hT.compensated s₁ _ (hT.target_mem s₁), hw _ (hT.target_mem s₁)] at this
    exact this

theorem uncompensated_not_justified {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Takings C G lk lu official target V v w) {w0 : ℝ} (hw : ∀ b ∈ G, w b = w0) (hk : lk ∈ C.feasible) :
    ¬ C.Justified lu :=
  fun h => h.2 lk hk (compensation_superior hT hw)

end Takings

section Data

variable {ι : Type*}

noncomputable def excluded (θ : ι → ℝ) (U : Finset ι) (p : ℝ) : ℝ :=
  ∑ i ∈ U.filter (fun i => p ≤ θ i), θ i

theorem exclusion_loss {θ : ι → ℝ} {U : Finset ι} {p : ℝ} (hθ : ∀ i ∈ U, 0 ≤ θ i) :
    excluded θ U p ≤ ∑ i ∈ U, θ i := by
  classical
  unfold excluded
  rw [← Finset.sum_filter_add_sum_filter_not U (fun i => p ≤ θ i) θ]
  have : 0 ≤ ∑ i ∈ U.filter (fun i => ¬ p ≤ θ i), θ i :=
    Finset.sum_nonneg fun i hi => hθ i (Finset.mem_filter.1 hi).1
  linarith

theorem exclusion_loss_strict {θ : ι → ℝ} {U : Finset ι} {p : ℝ} (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : excluded θ U p < ∑ i ∈ U, θ i := by
  classical
  unfold excluded
  rw [← Finset.sum_filter_add_sum_filter_not U (fun i => p ≤ θ i) θ]
  obtain ⟨i, hi, hpos, hlt⟩ := hloss
  have : 0 < ∑ i ∈ U.filter (fun i => ¬ p ≤ θ i), θ i :=
    Finset.sum_pos' (fun j hj => hθ j (Finset.mem_filter.1 hj).1)
      ⟨i, Finset.mem_filter.2 ⟨hi, not_le.2 hlt⟩, hpos⟩
  linarith

def consentSurplus (v h τc : ℝ) : ℝ := max 0 (v - h - τc)

def freeSurplus (v h τs : ℝ) : ℝ := max (v - h) (-τs)

theorem harmful_use {v h τc τs : ℝ} (hc : 0 ≤ τc) (hvh : v ≤ h) :
    consentSurplus v h τc - freeSurplus v h τs = min (h - v) τs := by
  unfold consentSurplus freeSurplus
  rw [max_eq_left (by linarith : v - h - τc ≤ 0)]
  rcases le_total (h - v) τs with h1 | h1
  · rw [max_eq_left (by linarith : -τs ≤ v - h), min_eq_left h1]
    ring
  · rw [max_eq_right (by linarith : v - h ≤ -τs), min_eq_right h1]
    ring

theorem beneficial_use {v h τc τs : ℝ} (hs : 0 ≤ τs) (hvh : h ≤ v) :
    freeSurplus v h τs - consentSurplus v h τc = min (v - h) τc := by
  unfold consentSurplus freeSurplus
  rw [max_eq_left (by linarith : -τs ≤ v - h)]
  rcases le_total (v - h) τc with h1 | h1
  · rw [max_eq_left (by linarith : v - h - τc ≤ 0), min_eq_left h1]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ v - h - τc), min_eq_right h1]
    ring

theorem control_minus_free (U : Finset ι) (v h : ι → ℝ) {τc τs : ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs) :
    ∑ i ∈ U, consentSurplus (v i) (h i) τc - ∑ i ∈ U, freeSurplus (v i) (h i) τs =
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs -
        ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc := by
  classical
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not U (fun i => v i ≤ h i)
      (fun i => consentSurplus (v i) (h i) τc - freeSurplus (v i) (h i) τs)]
  have h1 : ∑ i ∈ U.filter (fun i => v i ≤ h i), (consentSurplus (v i) (h i) τc - freeSurplus (v i) (h i) τs) =
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs :=
    Finset.sum_congr rfl fun i hi => harmful_use hc (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), (consentSurplus (v i) (h i) τc - freeSurplus (v i) (h i) τs) =
      - ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := beneficial_use (τc := τc) hs (le_of_lt (not_le.1 (Finset.mem_filter.1 hi).2))
    linarith
  rw [h1, h2]
  ring

theorem control_dominates {v h τs : ℝ} (hs : 0 ≤ τs) :
    freeSurplus v h τs ≤ consentSurplus v h 0 ∧ (v < h → 0 < τs → freeSurplus v h τs < consentSurplus v h 0) := by
  unfold consentSurplus freeSurplus
  rw [sub_zero]
  refine ⟨max_le (le_max_right _ _) (by linarith [le_max_left 0 (v - h)]), fun hvh hτ => ?_⟩
  rw [max_eq_left (by linarith : v - h ≤ 0)]
  exact max_lt (by linarith) (by linarith)

variable {W : World} {C : Contract W}

theorem exclusion_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hS : Contract.SharesGain C G lx lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, total C G lx s = κ s + excluded θ U p) (ho : ∀ s, total C G lo s = κ s + ∑ i ∈ U, θ i)
    (hθ : ∀ i ∈ U, 0 ≤ θ i) (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  hS.not_justified_of_total hout hx ho (exclusion_loss_strict hθ hloss)

theorem exclusion_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι}
    {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hR : Redistributable C G lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, total C G lx s = κ s + excluded θ U p) (ho : ∀ s, total C G lo s = κ s + ∑ i ∈ U, θ i)
    (hθ : ∀ i ∈ U, 0 ≤ θ i) (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  exclusion_not_justified_of_sharesGain
    (hR.sharesGain fun s => by rw [hx s, ho s]; linarith [exclusion_loss_strict hθ hloss]) hout hx ho hθ hloss

theorem free_use_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lf lc : C.Law}
    {U : Finset ι} {v h : ι → ℝ} {τc τs : ℝ} {κ : C.State → ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs)
    (hS : Contract.SharesGain C G lf lc) (hout : ∀ s b, b ∉ G → C.welfare lf s b ≤ C.welfare lc s b)
    (hf : ∀ s, total C G lf s = κ s + ∑ i ∈ U, freeSurplus (v i) (h i) τs)
    (hcl : ∀ s, total C G lc s = κ s + ∑ i ∈ U, consentSurplus (v i) (h i) τc)
    (hgain : ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc <
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs) : ¬ C.Justified lf := by
  refine hS.not_justified_of_total hout hf hcl ?_
  have := control_minus_free U v h hc hs
  linarith

theorem free_use_not_justified [Nonempty C.State] {G : Finset W.Being} {lf lc : C.Law} {U : Finset ι}
    {v h : ι → ℝ} {τc τs : ℝ} {κ : C.State → ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs) (hR : Redistributable C G lc)
    (hout : ∀ s b, b ∉ G → C.welfare lf s b ≤ C.welfare lc s b)
    (hf : ∀ s, total C G lf s = κ s + ∑ i ∈ U, freeSurplus (v i) (h i) τs)
    (hcl : ∀ s, total C G lc s = κ s + ∑ i ∈ U, consentSurplus (v i) (h i) τc)
    (hgain : ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc <
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs) : ¬ C.Justified lf := by
  have := control_minus_free U v h hc hs
  exact free_use_not_justified_of_sharesGain hc hs (hR.sharesGain fun s => by rw [hf s, hcl s]; linarith) hout hf hcl
    hgain

end Data

namespace Models

abbrev B5 := Fin 5

abbrev S4 := Fin 4

def kind5 : B5 → Kind := ![.human, .human, .human, .human, .animal]

def gen5 : B5 → ℕ := ![0, 0, 0, 1, 0]

abbrev world : World where
  Being := B5
  Entity := Empty
  kind := kind5
  substrate _ := .body
  place _ := .earth
  gen := gen5
  sentient _ := True
  party b := b ≠ 4
  actor b := b ≠ 4
  members e := e.elim
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B5
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kind5, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kind5]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

def bad5 (s : S4) (b : B5) : Prop := (b : ℕ) = (s : ℕ)

instance (s : S4) (b : B5) : Decidable (bad5 s b) := by unfold bad5; infer_instance

noncomputable def chance5 (b : B5) : ℝ := if b = 4 then 1 else 2

theorem bad_card : ∀ x : B5, x ≠ 4 → (Finset.univ.filter fun s : S4 => bad5 s x).card = 1 := by
  decide

noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S4 → B5 → ℝ) (pay : L → S4 → B5 → ℝ → ℝ)
    (act : L → S4 → B5 → ℝ) (hact : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hmax : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract world :=
  Assemble.assemble L feas
    { State := S4, states := Finset.univ, mem_states := Finset.mem_univ, prob := fun _ => 1,
      prob_pos := fun _ => one_pos, bad := bad5, bad_actor := by decide, some_bad := by decide,
      some_good := by decide, bad_possible := by decide,
      chance := chance5, chance_pos := fun b => by unfold chance5; split_ifs <;> norm_num, standing := chance5,
      standing_split := fun L => by simp, copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind5, chance5]
      animal_lower := fun b b' hb hb' => by apply le_of_lt; fin_cases b <;> fin_cases b' <;> simp_all [kind5, chance5] }
    (.table w fun _ _ _ h => (h trivial).elim) (.best _ _ act pay hact hmax)
    { Assemble.Institutions.basic (F := feas) (nd := ∅) with
      Measure := Empty, inForce := fun _ _ => False, without := fun _ m => m.elim,
      without_feasible := fun _ m _ _ => m.elim }

noncomputable abbrev mk0 (L : Type) (feas : Set L) (w : L → S4 → B5 → ℝ) : Contract world :=
  mk L feas w (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

inductive CLaw
  | openAccess
  | quota
  | costly
  deriving DecidableEq

noncomputable def cW : CLaw → S4 → B5 → ℝ
  | .openAccess, _, b => if b = 0 ∨ b = 1 then 1 else 0
  | .quota, _, b => if b = 0 ∨ b = 1 then 9 / 8 else 0
  | .costly, _, b => if b = 0 ∨ b = 1 then 7 / 8 else 0

noncomputable abbrev commonsM (F : Set CLaw) : Contract world := mk0 CLaw F cW

def users : Finset B5 := {0, 1}

theorem tot_users : tot users (fun _ => (1 : ℝ)) = 2 := by
  simp [tot, users]

theorem commons_premise (F : Set CLaw) :
    Commons (commonsM F) users .openAccess .quota (fun X => 4 - 1 * X) 1 (3 / 2) (-1) (fun _ => 1)
      (fun _ _ => 0) where
  actor := by decide
  two := ⟨0, by decide, 1, by decide, by decide⟩
  nash := by
    intro i _
    refine ⟨by norm_num, fun y _ => ?_⟩
    rw [tot_users]
    nlinarith [sq_nonneg (y - 1)]
  efficient := by
    have := linear_efficient (a := 4) (b := 1) (c := 1) one_pos (by norm_num)
    norm_num at this ⊢
    exact this
  used := by rw [tot_users]; norm_num
  smooth := by
    rw [tot_users]
    convert ((hasDerivAt_id' (2 : ℝ)).const_mul 1).const_sub 4 using 1
    norm_num
  crowding := by norm_num
  open_welfare := by
    intro s b hb
    rw [tot_users]
    have : b = 0 ∨ b = 1 := by simpa [users] using hb
    show cW .openAccess s b = _
    simp only [cW, ite_eq_left this]
    norm_num
  quota_welfare := by
    intro s b hb
    rw [tot_users]
    have : b = 0 ∨ b = 1 := by simpa [users] using hb
    show cW .quota s b = _
    simp only [cW, ite_eq_left this]
    norm_num
  outside := by
    intro s b hb
    have : ¬ (b = 0 ∨ b = 1) := by simpa [users] using hb
    show cW .openAccess s b ≤ cW .quota s b
    simp only [cW, ite_eq_right this]
    exact le_rfl

theorem commons_open_not_justified : ¬ (commonsM Set.univ).Justified .openAccess :=
  openAccess_not_justified (commons_premise Set.univ) trivial

theorem quota_le (l : CLaw) (s : S4) (b : B5) : cW l s b ≤ cW .quota s b := by
  cases l <;> simp only [cW] <;> split_ifs <;> norm_num

theorem commons_quota_justified : (commonsM Set.univ).Justified .quota :=
  ⟨trivial, fun l _ => Contract.not_superior_of_le fun s b => quota_le l s b⟩

theorem costly_rights_open_justified : (commonsM {.openAccess, .costly}).Justified .openAccess := by
  refine ⟨Or.inl rfl, fun l hl => Contract.not_superior_of_le fun s b => ?_⟩
  rcases hl with rfl | rfl
  · exact le_rfl
  · show cW .costly s b ≤ cW .openAccess s b
    simp only [cW]
    split_ifs <;> norm_num

abbrev KLaw := Bool × (S4 → ℝ)

noncomputable def kW (base : Bool → ℝ × ℝ) (l : KLaw) (s : S4) (b : B5) : ℝ :=
  if b = 0 then (base l.1).1 - l.2 s else if b = 1 then (base l.1).2 + l.2 s else 2

def tcBase : Bool → ℝ × ℝ
  | true => (5, 1)
  | false => (3, 2)

def zeroBase : Bool → ℝ × ℝ
  | true => (3, 1)
  | false => (1, 3)

noncomputable abbrev coaseM (base : Bool → ℝ × ℝ) : Contract world := mk0 KLaw Set.univ (kW base)

def parties : Finset B5 := {0, 1}

theorem sum_parties (f : B5 → ℝ) : ∑ b ∈ parties, f b = f 0 + f 1 :=
  Finset.sum_pair (by decide)

theorem coase_redistributable (base : Bool → ℝ × ℝ) (l : KLaw) : Redistributable (coaseM base) parties l := by
  intro τ hτ
  refine ⟨(l.1, fun s => l.2 s - τ s 0), trivial, fun s b => ?_⟩
  have h0 := hτ s
  rw [sum_parties] at h0
  show kW base (l.1, fun s => l.2 s - τ s 0) s b = kW base l s b + _
  by_cases hb0 : b = 0
  · subst hb0
    rw [ite_eq_left (by decide : (0 : B5) ∈ parties)]
    simp [kW]
    ring
  · by_cases hb1 : b = 1
    · subst hb1
      rw [ite_eq_left (by decide : (1 : B5) ∈ parties)]
      simp [kW]
      linarith
    · have : b ∉ parties := by simp [parties, hb0, hb1]
      rw [ite_eq_right this]
      simp [kW, hb0, hb1]

theorem total_kW (base : Bool → ℝ × ℝ) (l : KLaw) (s : S4) :
    total (coaseM base) parties l s = (base l.1).1 + (base l.1).2 := by
  unfold total
  rw [sum_parties]
  show kW base l s 0 + kW base l s 1 = _
  simp [kW]

theorem coase_tc_not_justified : ¬ (coaseM tcBase).Justified (false, fun _ => 0) := by
  have : Nonempty (coaseM tcBase).State := ⟨(0 : S4)⟩
  refine coase_veil (G := parties) (lr := (true, fun _ => 0)) (κ := fun _ => 4) (S := 2) (dw := 0) (τ := 1)
    (coase_redistributable tcBase _) (fun s b hb => ?_) (fun s => ?_) (fun s => ?_) one_pos (by norm_num)
  · have hb0 : b ≠ 0 := fun h => hb (by rw [h]; decide)
    have hb1 : b ≠ 1 := fun h => hb (by rw [h]; decide)
    show kW tcBase _ s b ≤ kW tcBase _ s b
    simp [kW, hb0, hb1]
  · rw [total_kW]
    simp [tcBase, reached]
    norm_num
  · rw [total_kW]
    simp [tcBase, reached]
    norm_num

theorem zero_tc_justified : (coaseM zeroBase).Justified (false, fun _ => -1) := by
  have hl : ∀ s b, (coaseM zeroBase).welfare (false, fun _ => -1) s b = 2 := by
    intro s b
    show kW zeroBase (false, fun _ => -1) s b = 2
    unfold kW
    split_ifs <;> simp [zeroBase] <;> norm_num
  refine ⟨trivial, fun l' _ => ?_⟩
  by_cases h : ∃ s b, (coaseM zeroBase).welfare l' s b < 2
  · exact Contract.not_superior_of_floor (fun s b => (hl s b).ge) h
  · push Not at h
    refine Contract.not_superior_of_le fun s b => ?_
    rw [hl]
    have h0 := h s 0
    have h1 := h s 1
    obtain ⟨r, t⟩ := l'
    change 2 ≤ kW zeroBase (r, t) s 0 at h0
    change 2 ≤ kW zeroBase (r, t) s 1 at h1
    change kW zeroBase (r, t) s b ≤ 2
    by_cases hb0 : b = 0
    · subst hb0
      cases r <;> simp [kW, zeroBase] at h0 h1 ⊢ <;> linarith
    · by_cases hb1 : b = 1
      · subst hb1
        cases r <;> simp [kW, zeroBase] at h0 h1 ⊢ <;> linarith
      · simp [kW, hb0, hb1]

noncomputable abbrev coaseNoR : Contract world := mk0 Bool Set.univ fun r s b => kW tcBase (r, fun _ => 0) s b

theorem no_redistribution_justified : coaseNoR.Justified false := by
  refine ⟨trivial, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · refine Contract.not_superior_of_floor (t := 2) (fun s b => ?_) ⟨(0 : S4), (1 : B5), ?_⟩
    · show 2 ≤ kW tcBase (false, fun _ => 0) s b
      unfold kW
      split_ifs <;> norm_num [tcBase]
    · show kW tcBase (true, fun _ => 0) 0 1 < 2
      simp [kW, tcBase]

noncomputable def clamp (a : ℝ) : ℝ := max 0 (min a 2)

theorem clamp_le (a : ℝ) : clamp a ≤ 2 := max_le (by norm_num) (min_le_right _ _)

theorem clamp_two : clamp 2 = 2 := by norm_num [clamp]

noncomputable def tW (k : ℝ) (l : Bool) (_ : S4) (b : B5) : ℝ :=
  if l then (if b = 0 ∨ b = 3 then 1 else 0) else (if b = 0 then k else if b = 3 then 2 - k else 0)

noncomputable abbrev trustM : Contract world :=
  mk Bool Set.univ (tW 2) (fun l s b a => if l = false ∧ b = 0 then clamp a else tW 2 l s b)
    (fun l _ b => if l = false ∧ b = 0 then 2 else 0)
    (fun l s b => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, clamp_two]
        simp [tW]
      · rw [ite_eq_right h])
    (fun l s b a => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, clamp_two]
        exact clamp_le a
      · rw [ite_eq_right h, ite_eq_right h])

theorem present_premise : PresentOwnership trustM false true 0 3 id id 2 clamp where
  owner_actor := by decide
  distinct := by decide
  equal_chance := by show chance5 0 = chance5 3; simp [chance5]
  range := fun a => ⟨le_max_left _ _, clamp_le a⟩
  onto := ⟨2, clamp_two⟩
  payoff := fun s a => by
    show (if false = false ∧ (0 : B5) = 0 then clamp a else tW 2 false s 0) = id (clamp a)
    rw [ite_eq_left (⟨rfl, rfl⟩ : false = false ∧ (0 : B5) = 0)]
    rfl
  self_only := strictMonoOn_id
  owner_welfare := fun s => by
    show tW 2 false s 0 = clamp (if false = false ∧ (0 : B5) = 0 then 2 else 0)
    simp [tW, clamp_two]
  later_welfare := fun s => by
    show tW 2 false s 3 = 2 - clamp (if false = false ∧ (0 : B5) = 0 then 2 else 0)
    simp [tW, clamp_two]
  trust_owner := fun s => by show tW 2 true s 0 = 2 / 2; simp [tW]
  trust_later := fun s => by show tW 2 true s 3 = 2 / 2; simp [tW]
  others := fun s b h0 h3 => by show tW 2 false s b = tW 2 true s b; simp [tW, h0, h3]
  concave := concaveOn_id (convex_Icc 0 2)
  increasing := by norm_num

theorem present_not_justified : ¬ trustM.Justified false :=
  presentOwnership_not_justified present_premise trivial

theorem trust_justified : trustM.Justified true := by
  refine ⟨trivial, fun l' _ => ?_⟩
  cases l'
  · intro hs
    exact Contract.superior_asymm (trusteeship_superior present_premise) hs
  · exact Contract.superior_irrefl _

theorem clamp_one : clamp 1 = 1 := by norm_num [clamp]

theorem min_half (x : ℝ) : min x (2 - x) ≤ 1 := by
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

noncomputable abbrev altruistM : Contract world :=
  mk Bool Set.univ (tW 1) (fun l s b a => if l = false ∧ b = 0 then min (clamp a) (2 - clamp a) else tW 1 l s b)
    (fun l _ b => if l = false ∧ b = 0 then 1 else 0)
    (fun l s b => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, clamp_one]
        norm_num [tW]
      · rw [ite_eq_right h])
    (fun l s b a => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, clamp_one,
          show min (1 : ℝ) (2 - 1) = 1 by norm_num]
        exact min_half _
      · rw [ite_eq_right h, ite_eq_right h])

theorem altruist_justified : altruistM.Justified false := by
  have heq : ∀ s b, altruistM.welfare false s b = altruistM.welfare true s b := by
    intro s b
    show tW 1 false s b = tW 1 true s b
    fin_cases b <;> norm_num [tW]
  refine ⟨trivial, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  cases l'
  · exact le_rfl
  · exact (heq s b).ge

inductive TkLaw
  | comp
  | uncomp
  deriving DecidableEq

noncomputable def Vt : S4 → ℝ := ![3, 1 / 2, 0, 0]

open Classical in

noncomputable def tkW (w : B5 → ℝ) (o : ℝ) : TkLaw → S4 → B5 → ℝ
  | .comp, s, b => if b = 0 ∨ b = 1 then
      w b + 1 + (if bad5 s 2 ∨ 1 < Vt s then (Vt s - 1) / 2 else 0) else o
  | .uncomp, s, b => if b = 0 ∨ b = 1 then
      w b + 1 - (if (bad5 s 2 ∨ 0 < Vt s) ∧ b = 0 then 1 else 0) + (if bad5 s 2 ∨ 0 < Vt s then Vt s / 2 else 0)
      else o

noncomputable abbrev takeM (w : B5 → ℝ) (o : ℝ) : Contract world := mk0 TkLaw Set.univ (tkW w o)

theorem card_parties : ((parties.card : ℕ) : ℝ) = 2 := by
  simp [parties]

theorem mem_parties {b : B5} : b ∈ parties ↔ b = 0 ∨ b = 1 := by
  simp [parties]

theorem takings_premise (w : B5 → ℝ) (o : ℝ) :
    Takings (takeM w o) parties .comp .uncomp 2 (fun _ => 0) Vt 1 w where
  official_actor := by decide
  equal_chance := fun b hb b' hb' => by
    show chance5 b = chance5 b'
    rw [mem_parties] at hb hb'
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [chance5]
  target_mem := fun _ => by decide
  two := by decide
  parcel := one_pos
  compensated := fun s b hb => by
    show tkW w o .comp s b = _
    rw [card_parties]
    simp only [tkW, ite_eq_left (mem_parties.1 hb)]
    congr 1
    split_ifs <;> rfl
  uncompensated := fun s b hb => by
    show tkW w o .uncomp s b = _
    rw [card_parties]
    simp only [tkW, ite_eq_left (mem_parties.1 hb)]
    congr 1
    · congr 1
      split_ifs <;> rfl
    · split_ifs <;> rfl
  outside := fun s b hb => by
    show tkW w o .uncomp s b = tkW w o .comp s b
    simp only [tkW, ite_eq_right (fun h => hb (mem_parties.2 h))]

theorem uncomp_not_justified : ¬ (takeM (fun _ => 0) 0).Justified .uncomp :=
  uncompensated_not_justified (takings_premise _ _) (w0 := 0) (fun _ _ => rfl) trivial

def richW : B5 → ℝ := ![4, 0, 0, 0, 0]

theorem rich_owner_justified : (takeM richW 10).Justified .uncomp := by
  refine ⟨trivial, fun l' _ => ?_⟩
  cases l'
  · refine Contract.not_superior_of_floor (t := 1) (fun s b => ?_) ⟨(2 : S4), (1 : B5), ?_⟩
    · show 1 ≤ tkW richW 10 .uncomp s b
      unfold tkW
      fin_cases s <;> fin_cases b <;> simp [richW, Vt, bad5] <;> norm_num
    · show tkW richW 10 .comp 2 1 < 1
      simp [tkW, richW, Vt, bad5]
      norm_num
  · exact Contract.superior_irrefl _

end Models

end Lex.Property

namespace Lex.Property

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedRedistributable total WithTransfers WithinReach)

theorem coase_zero_tc_veil_of_boundedRedistributable {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : BoundedRedistributable C G l') (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l s b))
    (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ (C.Justified l → C.Justified l'') := by
  classical
  have hτ : ∀ s, ∑ b ∈ G, (fun s b => C.welfare l s b - C.welfare l' s b) s b = 0 := by
    intro s
    simp only [Finset.sum_sub_distrib]
    have h1 := hl s
    have h2 := hl' s
    rw [reached_zero hd] at h1
    rw [reached_zero hd'] at h2
    unfold total at h1 h2
    linarith
  have hr : ∀ s, ∀ b ∈ G, WithinReach C s b
      (C.welfare l' s b + (fun s b => C.welfare l s b - C.welfare l' s b) s b) := by
    intro s b hb
    have e : C.welfare l' s b + (fun s b => C.welfare l s b - C.welfare l' s b) s b = C.welfare l s b := by
      show _ + (_ - _) = _; ring
    rw [e]
    exact hreach s b hb
  obtain ⟨l'', hl'', hw⟩ := hR.withTransfers _ hτ hr
  have heq : ∀ s b, C.welfare l'' s b = C.welfare l s b := by
    intro s b
    rw [hw s b]
    by_cases hb : b ∈ G
    · rw [ite_eq_left hb]
      ring
    · rw [ite_eq_right hb, add_zero, hout s b hb]
  exact ⟨l'', hl'', hw, heq, fun h => Contract.justified_congr h hl'' heq⟩

end Lex.Property
