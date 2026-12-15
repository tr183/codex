import Lex.Corporations
import Lex.CorporationsII
import Lex.Property
import Lex.MarketFailures

open Finset

namespace Lex.CivilGaps

section Shield

theorem shield_sum_le {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (n : ℕ) {w h a : ℝ} (ha : 0 ≤ a) (hah : a ≤ h) :
    φ (w - n * h) + n * φ w ≤ φ (w - n * a) + n * φ (w - h + a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases (ha.trans hah).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := le_antisymm (h0 ▸ hah) ha
    subst ha0
    rw [← h0]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set θ₁ := a / h with hθ₁
  set θ₂ := (h - a) / (n * h) with hθ₂
  have hnh : 0 < (n : ℝ) * h := mul_pos hn' hpos
  have t10 : 0 ≤ θ₁ := div_nonneg ha hpos.le
  have t11 : 0 ≤ 1 - θ₁ := by rw [sub_nonneg, hθ₁, div_le_one hpos]; exact hah
  have t20 : 0 ≤ θ₂ := div_nonneg (by linarith) hnh.le
  have t21 : 0 ≤ 1 - θ₂ := by
    rw [sub_nonneg, hθ₂, div_le_one hnh]
    nlinarith
  have c1 := hφ.2 (Set.mem_univ (w - n * h)) (Set.mem_univ w) t10 t11 (by ring)
  have c2 := hφ.2 (Set.mem_univ (w - n * h)) (Set.mem_univ w) t20 t21 (by ring)
  simp only [smul_eq_mul] at c1 c2
  have e1 : θ₁ * (w - n * h) + (1 - θ₁) * w = w - n * a := by rw [hθ₁]; field_simp; ring
  have e2 : θ₂ * (w - n * h) + (1 - θ₂) * w = w - h + a := by rw [hθ₂]; field_simp; ring
  rw [e1] at c1
  rw [e2] at c2
  have hs : θ₁ + n * θ₂ = 1 := by rw [hθ₁, hθ₂]; field_simp; ring
  have key : φ (w - n * h) + n * φ w =
      (θ₁ * φ (w - n * h) + (1 - θ₁) * φ w) + n * (θ₂ * φ (w - n * h) + (1 - θ₂) * φ w) := by
    linear_combination (φ w - φ (w - n * h)) * hs
  have := mul_le_mul_of_nonneg_left c2 hn'.le
  linarith

variable {W : World} {C : Contract W} {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {base : W.Being → ℝ}
  {h a : ℝ}

open Classical in

theorem gsum_states (hD : Corporations.PartialVehicle C k V lS lP base h a (fun _ => False)) (φ : ℝ → ℝ)
    (l : C.Law) : Contract.gsum C (insert k V) φ l =
      C.chance k * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s k) + ∑ v ∈ V, φ (C.welfare l s v)) := by
  rw [Contract.gsum_equal hD.equal]
  congr 1
  unfold Contract.expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, Finset.sum_insert hD.controller_not_victim]

theorem state_le (hD : Corporations.PartialVehicle C k V lS lP base h a (fun _ => False))
    (hbase : ∀ v ∈ V, base v = base k) (ha : 0 ≤ a) (hah : a ≤ h) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ Set.univ φ) (s : C.State) :
    φ (C.welfare lP s k) + ∑ v ∈ V, φ (C.welfare lP s v) ≤ φ (C.welfare lS s k) + ∑ v ∈ V, φ (C.welfare lS s v) := by
  by_cases hb : C.bad s k
  · obtain ⟨h1, h2⟩ := hD.shield_bad s hb
    obtain ⟨h3, h4⟩ := hD.pierced_paid s hb not_false
    have eP : ∑ v ∈ V, φ (C.welfare lP s v) = ∑ v ∈ V, φ (base k) :=
      Finset.sum_congr rfl fun v hv => by rw [h3 v hv, hbase v hv]
    have eS : ∑ v ∈ V, φ (C.welfare lS s v) = ∑ v ∈ V, φ (base k - h + a) :=
      Finset.sum_congr rfl fun v hv => by rw [h1 v hv, hbase v hv]
    rw [h2, h4, eP, eS, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact shield_sum_le hφ V.card ha hah
  · obtain ⟨h1, h2⟩ := hD.shield_good s hb
    obtain ⟨h3, h4⟩ := hD.pierced_quiet s (Or.inl hb)
    have eP : ∑ v ∈ V, φ (C.welfare lP s v) = ∑ v ∈ V, φ (base v) :=
      Finset.sum_congr rfl fun v hv => by rw [h3 v hv]
    have eS : ∑ v ∈ V, φ (C.welfare lS s v) = ∑ v ∈ V, φ (base v) :=
      Finset.sum_congr rfl fun v hv => by rw [h1 v hv]
    rw [h2, h4, eP, eS]

open Classical in

theorem shield_prefers (hD : Corporations.PartialVehicle C k V lS lP base h a (fun _ => False))
    (hbase : ∀ v ∈ V, base v = base k) (ha : 0 ≤ a) (hah : a ≤ h) : C.Prefers lS lP := by
  refine Contract.prefers_of_gsum (insert k V) (fun s b hb => hD.others s b hb) fun φ hφ => ?_
  rw [gsum_states hD, gsum_states hD]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (state_le hD hbase ha hah hφ.2 s) (C.prob_pos s).le) (C.chance_pos k).le

open Classical in

theorem shield_superior (hD : Corporations.PartialVehicle C k V lS lP base h a (fun _ => False))
    (hbase : ∀ v ∈ V, base v = base k) (ha : 0 < a) (hah : a < h) (hV : V.Nonempty) {s₀ : C.State}
    (hs₀ : C.bad s₀ k) : C.Superior lS lP := by
  set n : ℝ := (V.card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hV.card_pos
  set w := base k
  set m := min (w - n * a) (w - h + a) with hm
  refine Contract.superior_of_gsum (insert k V) (fun s b hb => hD.others s b hb)
    (fun φ hφ => ?_) (chooser_min m) ?_
  · rw [gsum_states hD, gsum_states hD]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (state_le hD hbase ha.le hah.le hφ.2 s) (C.prob_pos s).le) (C.chance_pos k).le
  · rw [gsum_states hD, gsum_states hD]
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left
      (state_le hD hbase ha.le hah.le (chooser_min m).2 s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩) (C.chance_pos k)
    obtain ⟨h1, h2⟩ := hD.shield_bad s₀ hs₀
    obtain ⟨h3, h4⟩ := hD.pierced_paid s₀ hs₀ not_false
    have eP : ∑ v ∈ V, min (C.welfare lP s₀ v) m = ∑ v ∈ V, min w m :=
      Finset.sum_congr rfl fun v hv => by rw [h3 v hv, hbase v hv]
    have eS : ∑ v ∈ V, min (C.welfare lS s₀ v) m = ∑ v ∈ V, min (w - h + a) m :=
      Finset.sum_congr rfl fun v hv => by rw [h1 v hv, hbase v hv]
    rw [h2, h4, eP, eS, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hn]
    have hm1 : m ≤ w - n * a := min_le_left _ _
    have hm2 : m ≤ w - h + a := min_le_right _ _
    have hlow : w - n * h < m := by
      rw [hm, lt_min_iff]
      constructor <;> nlinarith
    have hmw : m ≤ w := by nlinarith
    rw [min_eq_right hm1, min_eq_right hm2, min_eq_left hlow.le, min_eq_right hmw]
    nlinarith

end Shield

section SortingRule

variable {W : World} {C : Contract W}

structure SharedAlloc (C : Contract W) (G : Finset W.Being) (l : C.Law) {ι : Type*} (I : Finset ι)
    (base : C.State → W.Being → ℝ) (θ : W.Being → ℝ) (v : C.State → ι → ℝ) (go : C.State → ι → Prop) : Prop where
  welfare_eq : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + θ b * ∑ i ∈ I, Contract.gated (go s i) (v s i)

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → W.Being → ℝ} {θ : W.Being → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

def AllocFamily (C : Contract W) (G : Finset W.Being) {ι : Type*} (I : Finset ι) (base : C.State → W.Being → ℝ)
    (θ : W.Being → ℝ) (v : C.State → ι → ℝ) (lE : C.Law) : Set C.Law :=
  {l | (∃ go : C.State → ι → Prop, SharedAlloc C G l I base θ v go) ∧
    ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b}

theorem sorting_justifiedWithin {lE : C.Law} (hS : Contract.Sorting v ok) (hθ : ∀ b ∈ G, 0 ≤ θ b)
    (hE : SharedAlloc C G lE I base θ v ok) (hf : lE ∈ C.feasible) :
    C.JustifiedWithin (AllocFamily C G I base θ v lE) lE := by
  refine ⟨hf, ⟨⟨ok, hE⟩, fun _ _ _ => le_rfl⟩, fun l _ hl => Contract.not_superior_of_le fun s b => ?_⟩
  obtain ⟨⟨go, hX⟩, hout⟩ := hl
  by_cases hb : b ∈ G
  · rw [hX.welfare_eq s b hb, hE.welfare_eq s b hb]
    have hsum : ∑ i ∈ I, Contract.gated (go s i) (v s i) ≤ ∑ i ∈ I, Contract.gated (ok s i) (v s i) :=
      Finset.sum_le_sum fun i _ => Contract.gated_le (fun _ hn => hS.fail s i hn) (fun hp _ => hS.pass s i hp)
    have := mul_le_mul_of_nonneg_left hsum (hθ b hb)
    linarith
  · exact hout s b hb

theorem sorting_justified {lE : C.Law} (hS : Contract.Sorting v ok) (hθ : ∀ b ∈ G, 0 ≤ θ b)
    (hE : SharedAlloc C G lE I base θ v ok) (hf : lE ∈ C.feasible)
    (hall : C.feasible ⊆ AllocFamily C G I base θ v lE) : C.Justified lE :=
  ⟨hf, fun l hl => (sorting_justifiedWithin hS hθ hE hf).2.2 l hl (hall hl)⟩

theorem nonprofitRule_justifiedWithin {lE : C.Law} {unver : C.State → ι → Prop} (hS : Contract.Sorting v unver)
    (hθ : ∀ b ∈ G, 0 ≤ θ b) (hE : SharedAlloc C G lE I base θ v unver) (hf : lE ∈ C.feasible) :
    C.JustifiedWithin (AllocFamily C G I base θ v lE) lE :=
  sorting_justifiedWithin hS hθ hE hf

end SortingRule

section Commons

open Property

theorem overuse_one {ι : Type*} {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hX : IsEfficient A c Xs)
    (hA : StrictAntiOn A (Set.Ici 0)) {j : ι}
    (hbest : 0 ≤ e j ∧ ∀ y, 0 ≤ y → y * (A (y + (tot G e - e j)) - c) ≤ e j * (A (tot G e) - c))
    (hY : 0 < tot G e - e j) : Xs ≤ tot G e := by
  by_contra hlt
  push Not at hlt
  have hej := hbest.1
  have h1 := hbest.2 (Xs - (tot G e - e j)) (by linarith)
  rw [sub_add_cancel] at h1
  have hE0 : 0 ≤ tot G e := by linarith
  have h2 := hX.2 (tot G e) hE0
  have h3 : A Xs < A (tot G e) := hA (Set.mem_Ici.2 hE0) (Set.mem_Ici.2 (by linarith)) hlt
  unfold surplus at h2
  nlinarith [mul_pos hY (sub_pos.2 h3)]

variable {W : World} {C : Contract W}

structure OpenAccess (C : Contract W) (lo : C.Law) (G : Finset W.Being) (A : ℝ → ℝ) (c : ℝ)
    (lvl : C.Action → ℝ) (κ : C.State → W.Being → ℝ) : Prop where
  actor : ∀ b ∈ G, W.actor b
  level : Function.Surjective lvl
  effort_nonneg : ∀ s, ∀ b ∈ G, 0 ≤ lvl (C.act lo s b)
  payoff : ∀ s, ∀ b ∈ G, ∀ x, C.payoffIf lo s b x =
    κ s b + lvl x * (A (lvl x + (tot G (fun i => lvl (C.act lo s i)) - lvl (C.act lo s b))) - c)

def effort (lo : C.Law) (lvl : C.Action → ℝ) (s : C.State) : W.Being → ℝ := fun i => lvl (C.act lo s i)

theorem OpenAccess.overuse {lo : C.Law} {G : Finset W.Being} {A : ℝ → ℝ} {c : ℝ} {lvl : C.Action → ℝ}
    {κ : C.State → W.Being → ℝ} (hO : OpenAccess C lo G A c lvl κ) {Xs : ℝ} (hX : IsEfficient A c Xs)
    (hA : StrictAntiOn A (Set.Ici 0)) {s : C.State} {j : W.Being} (hj : j ∈ G) (hs : C.selfish s j)
    (hY : 0 < tot G (effort lo lvl s) - effort lo lvl s j) : Xs ≤ tot G (effort lo lvl s) := by
  refine overuse_one hX hA ⟨hO.effort_nonneg s j hj, fun y hy => ?_⟩ hY
  obtain ⟨x, rfl⟩ := hO.level y
  have hI := C.self_interest lo s j (hO.actor j hj) hs x
  rw [hO.payoff s j hj, hO.payoff s j hj] at hI
  have e : lvl (C.act lo s j) + (tot G (fun i => lvl (C.act lo s i)) - lvl (C.act lo s j)) =
      tot G (fun i => lvl (C.act lo s i)) := by ring
  rw [e] at hI
  unfold effort
  linarith

open Classical in

theorem OpenAccess.overuse_mostly {lo : C.Law} {G : Finset W.Being} {A : ℝ → ℝ} {c : ℝ} {lvl : C.Action → ℝ}
    {κ : C.State → W.Being → ℝ} (hO : OpenAccess C lo G A c lvl κ) {Xs : ℝ} (hX : IsEfficient A c Xs)
    (hA : StrictAntiOn A (Set.Ici 0)) {j : W.Being} (hj : j ∈ G)
    (hY : ∀ s, 0 < tot G (effort lo lvl s) - effort lo lvl s j) :
    ∑ s ∈ C.states, C.prob s < 2 * ∑ s ∈ C.states.filter (fun s => Xs ≤ tot G (effort lo lvl s)), C.prob s := by
  have h1 := C.mostly_selfish j (hO.actor j hj)
  have h2 : ∑ s ∈ C.states.filter (C.selfish · j), C.prob s ≤
      ∑ s ∈ C.states.filter (fun s => Xs ≤ tot G (effort lo lvl s)), C.prob s :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1,
        hO.overuse hX hA hj (Finset.mem_filter.1 hs).2 (hY s)⟩)
      (fun s _ _ => (C.prob_pos s).le)
  linarith

end Commons

section Hours

theorem market_hours_ge {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm) (hs : ∀ q, π q - H q ≤ π qs - H qs)
    (hH : StrictMono H) : qs ≤ qm := by
  by_contra hlt
  push Not at hlt
  have h1 := hm qs
  have h2 := hs qm
  have h3 := hH hlt
  linarith

variable {W : World} {C : Contract W}

structure HoursCap (C : Contract W) (G : Finset W.Being) (lf lc : C.Law) (b : W.Being) (lvl : C.Action → ℝ)
    (π H : ℝ → ℝ) (κ qs : ℝ) : Prop where
  actor : W.actor b
  level : Function.Surjective lvl
  payoff : ∀ s x, C.payoffIf lf s b x = π (lvl x)
  uncapped : ∀ s, Contract.total C G lf s = π (lvl (C.act lf s b)) - H (lvl (C.act lf s b)) + κ
  capped : ∀ s, Contract.total C G lc s =
    π (min (lvl (C.act lf s b)) qs) - H (min (lvl (C.act lf s b)) qs) + κ
  outside : ∀ s c, c ∉ G → C.welfare lf s c ≤ C.welfare lc s c
  efficient : ∀ q, π q - H q ≤ π qs - H qs
  smooth_payoff : Differentiable ℝ π
  smooth_harm : Differentiable ℝ H
  harm : ∀ q, 0 < deriv H q

theorem HoursCap.total_le {G : Finset W.Being} {lf lc : C.Law} {b : W.Being} {lvl : C.Action → ℝ}
    {π H : ℝ → ℝ} {κ qs : ℝ} (hC : HoursCap C G lf lc b lvl π H κ qs) (s : C.State) :
    Contract.total C G lf s ≤ Contract.total C G lc s := by
  rw [hC.uncapped, hC.capped]
  rcases le_total (lvl (C.act lf s b)) qs with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    linarith [hC.efficient (lvl (C.act lf s b))]

theorem HoursCap.not_justified {G : Finset W.Being} {lf lc : C.Law} {b : W.Being} {lvl : C.Action → ℝ}
    {π H : ℝ → ℝ} {κ qs : ℝ} (hC : HoursCap C G lf lc b lvl π H κ qs) (hTU : Contract.TU C G)
    (hlc : lc ∈ C.feasible) : ¬ C.Justified lf := by
  obtain ⟨s₀, hs₀⟩ := Contract.exists_selfish (C := C) hC.actor
  refine MarketFailures.not_justified_of_total_lt hTU hlc hC.outside hC.total_le ⟨s₀, ?_⟩
  have hm := MarketFailures.act_level_max hC.actor hs₀ hC.level (hC.payoff s₀)
  have hge := market_hours_ge hm hC.efficient (strictMono_of_deriv_pos hC.harm)
  have hlt := MarketFailures.market_inefficient hm hC.efficient (hC.smooth_payoff _) (hC.smooth_harm _)
    (hC.harm _)
  rw [hC.uncapped, hC.capped, min_eq_right hge]
  linarith

end Hours

end Lex.CivilGaps
