import Lex.Space
import Lex.Property
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.PropertyII

open Contract

section FirstPossession

variable {W : World} {C : Contract W}

theorem firstPossession_not_justified [Nonempty C.State] {G : Finset W.Being} {lr : C.Law} {base : W.Being → ℝ}
    {V : ℝ} {c : ℝ → ℝ} {win : C.State → W.Being} {t : C.State → ℝ} {e : C.State → W.Being → ℝ}
    (hR : Space.Race C G lr base V c win t e) {la : C.Law} (hla : la ∈ C.feasible)
    (hgain : ∀ s b, b ∈ G → base b < C.welfare la s b)
    (hout : ∀ s b, b ∉ G → C.welfare lr s b ≤ C.welfare la s b) : ¬ C.Justified lr :=
  hR.not_justified hla hgain hout

def searchPay (p R k : ℝ) : ℝ := p * R - k

theorem searches_iff {p R k : ℝ} (hp : 0 < p) : 0 ≤ searchPay p R k ↔ k / p ≤ R := by
  unfold searchPay
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem noReward_no_search {p k : ℝ} (hk : 0 < k) : searchPay p 0 k < 0 := by
  unfold searchPay
  linarith

theorem firstPossession_discovery_efficient {p V k : ℝ} : 0 ≤ searchPay p V k ↔ k ≤ p * V := by
  unfold searchPay
  constructor <;> intro h <;> linarith

theorem leastReward_le_iff {p V k : ℝ} (hp : 0 < p) : k / p ≤ V ↔ k ≤ p * V := by
  rw [div_le_iff₀ hp, mul_comm]

theorem noReward_not_justified {lN lR : C.Law} (hR : lR ∈ C.feasible) {f : W.Being}
    (hle : ∀ s b, C.welfare lN s b ≤ C.welfare lR s b) (hf : ∃ s, C.welfare lN s f < C.welfare lR s f) :
    ¬ C.Justified lN := by
  obtain ⟨s, hs⟩ := hf
  exact not_justified_of_better hR hle ⟨s, f, hs⟩

theorem leastReward_superior [Nonempty C.State] [DecidableEq W.Being] {G : Finset W.Being} {f : W.Being} (hf : f ∈ G)
    (h2 : 2 ≤ G.card) {lR lT : C.Law} {w0 x g : ℝ} (hg : 0 < g) (hch : ∀ b ∈ G, C.chance b = w0)
    (hRf : ∀ s, C.welfare lR s f = x + g) (hRo : ∀ s b, b ∈ G → b ≠ f → C.welfare lR s b = x)
    (hT : ∀ s b, b ∈ G → C.welfare lT s b = x + g / G.card)
    (hout : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lT s b) : C.Superior lT lR := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast (show 0 < G.card by omega)
  refine superior_of_equalize hch (m := fun _ => x + g / G.card) (fun s b hb => hT s b hb) (fun s => ?_) hout ?_
  · show ∑ b ∈ G, C.welfare lR s b ≤ (G.card : ℝ) * (x + g / G.card)
    rw [← Finset.add_sum_erase G _ hf, hRf s,
      Finset.sum_congr rfl fun b hb => hRo s b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb),
      Finset.sum_const, Finset.card_erase_of_mem hf, nsmul_eq_mul, Nat.cast_sub (by omega)]
    apply le_of_eq
    field_simp
    push_cast
    ring
  · obtain ⟨s₀⟩ := ‹Nonempty C.State›
    have : ∃ b ∈ G, b ≠ f := by
      by_contra hne
      push Not at hne
      have : G ⊆ {f} := fun b hb => Finset.mem_singleton.2 (hne b hb)
      have := Finset.card_le_card this
      simp at this
      omega
    obtain ⟨b, hb, hbf⟩ := this
    refine ⟨s₀, b, hb, ?_⟩
    rw [hRo s₀ b hb hbf]
    show x < x + g / G.card
    have : 0 < g / G.card := div_pos hg hc
    linarith

theorem returns_iff {r c : ℝ} : 0 ≤ r - c ↔ c ≤ r := sub_nonneg

theorem reward_not_justified {lN lR : C.Law} (hR : lR ∈ C.feasible) {o fi : W.Being} {xo xf v c : ℝ}
    (hcv : c < v) (hNo : ∀ s, C.welfare lN s o = xo - v) (hRo : ∀ s, C.welfare lR s o = xo - c)
    (hNf : ∀ s, C.welfare lN s fi = xf) (hRf : ∀ s, C.welfare lR s fi = xf)
    (hout : ∀ s b, b ≠ o → b ≠ fi → C.welfare lN s b ≤ C.welfare lR s b) [Nonempty C.State] :
    ¬ C.Justified lN := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  have hp := Contract.paretoBetter_of_pair (fun s => by rw [hNo, hRo]; linarith) (fun s => by rw [hNf, hRf]) hout
    ⟨s₀, Or.inl (by rw [hNo, hRo]; linarith)⟩
  exact not_justified_of_better hR hp.1 hp.2

theorem reward_beats_keeping {φ : ℝ → ℝ} (hφ : Chooser φ) {x c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hv : u + c ≤ v) : φ (x - v) + φ (x + u) ≤ φ (x - c) + φ x :=
  spread_le hφ (by linarith) (by linarith) (by linarith)

end FirstPossession

section GoodFaith

variable {W : World} {C : Contract W}

noncomputable def borne (a L : ℝ) : ℝ := min a L

theorem cheaper_avoider_le {a b L : ℝ} (hab : a ≤ b) : borne a L ≤ borne b L :=
  min_le_min_right L hab

theorem cheaper_avoider_lt {a b L : ℝ} (hab : a < b) (haL : a < L) : borne a L < borne b L := by
  unfold borne
  rw [min_eq_left haL.le]
  exact lt_min hab haL

theorem goodFaith_rule_cost (aO kB L : ℝ) :
    (if aO < kB then borne aO L else borne kB L) = min (borne aO L) (borne kB L) := by
  unfold borne
  split_ifs with h
  · exact (min_eq_left (min_le_min_right L h.le)).symm
  · exact (min_eq_right (min_le_min_right L (not_lt.1 h))).symm

theorem dearerAvoider_not_justified_of_sharesGain [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    {lD lC : C.Law} (hS : Contract.SharesGain C {o, bu} lD lC) {κ : C.State → ℝ} {a b L : ℝ} (hab : a < b)
    (haL : a < L) (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ s, Contract.total C {o, bu} lD s = κ s - borne b L)
    (hCt : ∀ s, Contract.total C {o, bu} lC s = κ s - borne a L) : ¬ C.Justified lD :=
  hS.costlier_not_justified hout hD hCt (cheaper_avoider_lt hab haL)

theorem dearerAvoider_not_justified [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being} (hT : Transfers C {o, bu}) {lD lC : C.Law}
    (hC : lC ∈ C.feasible) {κ : C.State → ℝ} {a b L : ℝ} (hab : a < b) (haL : a < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ s, total C {o, bu} lD s = κ s - borne b L) (hCt : ∀ s, total C {o, bu} lC s = κ s - borne a L) :
    ¬ C.Justified lD :=
  dearerAvoider_not_justified_of_sharesGain
    (hT.sharesGain hC fun s => by rw [hD s, hCt s]; linarith [cheaper_avoider_lt hab haL]) hab haL hout hD hCt

theorem registry_pays_iff (n k kr R : ℝ) : 0 ≤ n * (k - kr) - R ↔ R ≤ n * (k - kr) := sub_nonneg

theorem register_conclusive {m k L : ℝ} (hmk : m < k) (hmL : m < L) : borne m L < borne k L :=
  cheaper_avoider_lt hmk hmL

end GoodFaith

section Adverse

theorem period_mono {a g : ℝ → ℝ} {D : Set ℝ} (ha : StrictAntiOn a D) {c c' T T' : ℝ} (hcc : c' < c)
    (hTD : T ∈ D) (hT'D : T' ∈ D) (hT : ∀ S ∈ D, c * a T + g T ≤ c * a S + g S)
    (hT' : ∀ S ∈ D, c' * a T' + g T' ≤ c' * a S + g S) : T' ≤ T := by
  by_contra h
  push Not at h
  have h1 := hT T' hT'D
  have h2 := hT' T hTD
  have h3 : a T' < a T := ha hTD hT'D h
  nlinarith [mul_pos (sub_pos.2 hcc) (sub_pos.2 h3)]

theorem period_anti_proof {a g : ℝ → ℝ} {D : Set ℝ} (hg : StrictMonoOn g D) {lam lam' T T' : ℝ}
    (hll : lam < lam') (hTD : T ∈ D) (hT'D : T' ∈ D) (hT : ∀ S ∈ D, a T + lam * g T ≤ a S + lam * g S)
    (hT' : ∀ S ∈ D, a T' + lam' * g T' ≤ a S + lam' * g S) : T' ≤ T := by
  by_contra h
  push Not at h
  have h1 := hT T' hT'D
  have h2 := hT' T hTD
  have h3 : g T < g T' := hg hTD hT'D h
  nlinarith [mul_pos (sub_pos.2 hll) (sub_pos.2 h3)]

theorem registered_no_best {a : ℝ → ℝ} (ha : StrictAnti a) {c g0 : ℝ} (hc : 0 < c) (T : ℝ) :
    c * a (T + 1) + g0 < c * a T + g0 := by
  have := ha (show T < T + 1 by linarith)
  nlinarith

theorem period_instance :
    (∀ S ∈ (Set.univ : Set ℝ), 2 * (-(1 : ℝ)) + 1 ^ 2 ≤ 2 * (-S) + S ^ 2) ∧
      (∀ S ∈ (Set.univ : Set ℝ), 0 * (-(0 : ℝ)) + 0 ^ 2 ≤ 0 * (-S) + S ^ 2) := by
  refine ⟨fun S _ => by nlinarith [sq_nonneg (S - 1)], fun S _ => by nlinarith [sq_nonneg S]⟩

end Adverse

section Servitudes

variable {W : World} {C : Contract W}

theorem servitude_at_creation {S d τ0 τ1 : ℝ} (hd : d < S - τ0) (hτ : τ0 < τ1) :
    Property.reached S d τ1 < Property.reached S d τ0 := by
  unfold Property.reached
  rw [max_eq_right hd.le]
  exact max_lt hd (by linarith)

theorem dead_cannot_bargain {S d τ : ℝ} (h : S - d ≤ τ) : Property.reached S d τ = d :=
  Property.reached_absent h

theorem terminate_at_lapse_ge {v c : ℕ → ℝ} {T0 : ℕ} (hlapse : ∀ t, T0 ≤ t → v t ≤ c t) (N : ℕ) :
    ∑ t ∈ range N, (v t - c t) ≤ ∑ t ∈ range (min T0 N), (v t - c t) :=
  General.sum_range_le_sum_range_min (f := fun t => v t - c t) (fun t ht => by linarith [hlapse t ht]) N

theorem terminate_at_lapse_gt {v c : ℕ → ℝ} {T0 : ℕ} (hlapse : ∀ t, T0 ≤ t → v t ≤ c t) {N t1 : ℕ}
    (h1 : T0 ≤ t1) (h1N : t1 < N) (hlt : v t1 < c t1) :
    ∑ t ∈ range N, (v t - c t) < ∑ t ∈ range (min T0 N), (v t - c t) :=
  General.sum_range_lt_sum_range_min (f := fun t => v t - c t) (fun t ht => by linarith [hlapse t ht]) h1 h1N
    (by linarith)

theorem perpetual_not_justified (D : Disapproval C) {lP lM : C.Law} {h : W.Being} (hM : lM ∈ C.feasible)
    (hO : D.Only lP lM h) (hle : ∀ s, C.welfare lP s h ≤ C.welfare lM s h)
    (hlt : ∃ s, C.welfare lP s h < C.welfare lM s h) : ¬ C.Justified lP :=
  not_justified_of_unharmed hM (fun s b hb => D.welfare_le_of_only hO s b hb) hle hlt

end Servitudes

section Zoning

variable {W : World} {C : Contract W}

open Classical in

theorem zoning_capture_test {G : Finset W.Being} {lf lz : C.Law} {base : W.Being → ℝ} {m : ℝ}
    {y : C.State → ℝ} (hR : Contract.Regulation C G lf lz base m y) (h : C.Justified lz)
    (hlf : lf ∈ C.feasible) (hG : G.Nonempty) {r : W.Being} {Sstar Rgood Rbad : ℝ}
    (hgood : ∀ s, ¬ C.bad s r → y s = Sstar - Rgood) (hbadr : ∀ s, C.bad s r → y s = Sstar - Rbad) :
    (∑ s ∈ C.states.filter (C.bad · r), C.prob s) * Rbad +
      (∑ s ∈ C.states.filter (¬ C.bad · r), C.prob s) * Rgood ≤
      (∑ s ∈ C.states, C.prob s) * (Sstar - m) :=
  hR.capture_test h hlf hG hgood hbadr

structure Exclusion [DecidableEq W.Being] (C : Contract W) (I M : Finset W.Being) (lo lz : C.Law) (g d mid : ℝ) : Prop where
  disj : Disjoint I M
  hg : 0 ≤ g
  hd : 0 ≤ d
  inc : ∀ s b, b ∈ I → C.welfare lz s b = C.welfare lo s b + g
  mov : ∀ s b, b ∈ M → C.welfare lz s b = C.welfare lo s b - d
  out : ∀ s b, b ∉ I ∪ M → C.welfare lz s b = C.welfare lo s b
  inc_above : ∀ s b, b ∈ I → mid ≤ C.welfare lo s b
  mov_below : ∀ s b, b ∈ M → C.welfare lo s b ≤ mid

theorem local_gain_pos {I : Finset W.Being} {g : ℝ} (hg : 0 < g) (hI : I.Nonempty) : 0 < (I.card : ℝ) * g :=
  mul_pos (by exact_mod_cast hI.card_pos) hg

variable [DecidableEq W.Being] {I M : Finset W.Being} {lo lz : C.Law} {g d mid : ℝ}

theorem Exclusion.regressive (hE : Exclusion C I M lo lz g d mid) : Regressive C lz lo mid := by
  intro s b
  unfold Contract.Sorted
  by_cases hI : b ∈ I
  · rw [hE.inc s b hI]
    exact ⟨fun _ => hE.inc_above s b hI, fun h => absurd h (by linarith [hE.hg])⟩
  · by_cases hM : b ∈ M
    · rw [hE.mov s b hM]
      exact ⟨fun h => absurd h (by linarith [hE.hd]), fun _ => hE.mov_below s b hM⟩
    · rw [hE.out s b (by simp only [Finset.mem_union, not_or]; exact ⟨hI, hM⟩)]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

theorem Exclusion.netGain (hE : Exclusion C I M lo lz g d mid) {w0 : ℝ} (hch : ∀ b ∈ I ∪ M, C.chance b = w0) :
    ∀ᶠ T in atTop, netGain C lz lo T = (∑ s ∈ C.states, C.prob s) * w0 * (I.card * g - M.card * d) := by
  filter_upwards [eventually_value_sub (I ∪ M) (fun s b hb => hE.out s b hb) id] with T hT
  rw [← value_id_sub, hT]
  unfold Contract.delta
  have key : ∀ s, ∑ b ∈ I ∪ M, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
      C.prob s * w0 * (I.card * g - M.card * d) := by
    intro s
    rw [Finset.sum_union hE.disj]
    have h1 : ∑ b ∈ I, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
        ∑ _b ∈ I, C.prob s * w0 * g := Finset.sum_congr rfl fun b hb => by
      rw [hch b (Finset.mem_union_left _ hb)]
      simp only [id, hE.inc s b hb]
      ring
    have h2 : ∑ b ∈ M, C.prob s * C.chance b * (id (C.welfare lz s b) - id (C.welfare lo s b)) =
        ∑ _b ∈ M, C.prob s * w0 * (-d) := Finset.sum_congr rfl fun b hb => by
      rw [hch b (Finset.mem_union_right _ hb)]
      simp only [id, hE.mov s b hb]
      ring
    rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun s _ => key s, ← Finset.sum_mul, ← Finset.sum_mul]

theorem Exclusion.not_justified [Nonempty C.State] (hE : Exclusion C I M lo lz g d mid) {w0 : ℝ}
    (hch : ∀ b ∈ I ∪ M, C.chance b = w0) (hlo : lo ∈ C.feasible) (hd : 0 < d) (hM : M.Nonempty)
    (hnet : (I.card : ℝ) * g ≤ M.card * d) : ¬ C.Justified lz := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  obtain ⟨b₀, hb₀⟩ := hM
  have hw0 : 0 ≤ w0 := by rw [← hch b₀ (Finset.mem_union_right _ hb₀)]; exact (C.chance_pos b₀).le
  have hP : 0 ≤ ∑ s ∈ C.states, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  refine not_justified_of_regressive hlo hE.regressive ⟨s₀, b₀, by rw [hE.mov s₀ b₀ hb₀]; linarith⟩ ?_
  filter_upwards [hE.netGain hch] with T hT
  rw [hT]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP hw0) (by linarith)

end Zoning

section Tenancy

theorem ceiling_supply_le {S : ℝ → ℝ} (hS : Monotone S) {pc ps : ℝ} (h : pc ≤ ps) : S pc ≤ S ps := hS h

theorem ceiling_supply_lt {S : ℝ → ℝ} (hS : StrictMono S) {pc ps : ℝ} (h : pc < ps) : S pc < S ps := hS h

theorem ceiling_shortage {S D : ℝ → ℝ} (hS : StrictMono S) (hD : StrictAnti D) {pc ps : ℝ} (heq : S ps = D ps)
    (h : pc < ps) : S pc < D pc := by
  have h1 := hS h
  have h2 := hD h
  linarith

theorem swap_gain {ι : Type*} [DecidableEq ι] {A : Finset ι} {v : ι → ℝ} {i j : ι} (hi : i ∈ A)
    (hij : v i < v j) : ∑ b ∈ A, v b < ∑ b ∈ A.erase i, v b + v j := by
  rw [← Finset.add_sum_erase A v hi]
  linarith

def keeps (atWill : Bool) (z : ℝ) : ℝ := if atWill then 0 else z

theorem stays_iff {z δ : ℝ} : 0 ≤ z - δ ↔ δ ≤ z := sub_nonneg

theorem atWill_heldUp {k z : ℝ} (hk : 0 < k) : keeps true z - k < 0 := by
  simp only [keeps, ↓reduceIte]
  linarith

theorem indexed_invests_iff {k z : ℝ} : 0 ≤ keeps false z - k ↔ k ≤ z := by
  simp only [keeps, Bool.false_eq_true, ↓reduceIte]
  exact sub_nonneg

noncomputable def evictGain (f q K : ℝ) : ℝ := if K < f then f - q else 0

theorem compensated_eviction_best (f q K : ℝ) : evictGain f q K ≤ evictGain f q q := by
  unfold evictGain
  split_ifs with h1 h2 h2 <;> linarith

theorem atWill_evicts_too_often {f q : ℝ} (hf : 0 < f) (hfq : f < q) : evictGain f q 0 < evictGain f q q := by
  have hn : ¬ q < f := not_lt.2 hfq.le
  simp only [evictGain, hf, hn, ↓reduceIte]
  linarith

theorem ban_evicts_too_rarely {f q : ℝ} (h : q < f) : 0 < evictGain f q q := by
  simp only [evictGain, h, ↓reduceIte]
  linarith

variable {W : World} {C : Contract W}

structure TenureGain (C : Contract W) (lA lS : C.Law) (ll tn : W.Being) : Prop where
  ne : ll ≠ tn
  tenant_le : ∀ s, C.welfare lA s tn ≤ C.welfare lS s tn
  tenant_lt : ∃ s, C.welfare lA s tn < C.welfare lS s tn
  landlord_le : ∀ s, C.welfare lA s ll ≤ C.welfare lS s ll
  others_le : ∀ s c, c ≠ tn → c ≠ ll → C.welfare lA s c ≤ C.welfare lS s c

theorem TenureGain.toTenancy {lA lS : C.Law} {ll tn : W.Being} (h : TenureGain C lA lS ll tn) :
    Contract.Tenancy C lA lS ll tn :=
  ⟨h.ne, h.tenant_le, h.tenant_lt, h.landlord_le, h.others_le⟩

theorem TenureGain.not_justified {lA lS : C.Law} {ll tn : W.Being} (h : TenureGain C lA lS ll tn)
    (hS : lS ∈ C.feasible) : ¬ C.Justified lA :=
  h.toTenancy.not_justified hS

theorem rentControl_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lc lm : C.Law}
    (hS : Contract.SharesGain C G lc lm) {κ : C.State → ℝ} {dw : ℝ} (hdw : 0 < dw)
    (hout : ∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) (hc : ∀ s, Contract.total C G lc s = κ s - dw)
    (hmk : ∀ s, Contract.total C G lm s = κ s) : ¬ C.Justified lc :=
  hS.costlier_not_justified hout hc (y := 0) (fun s => by rw [hmk s]; ring) hdw

theorem rentControl_not_justified [Nonempty C.State] {G : Finset W.Being} (hT : Transfers C G) {lc lm : C.Law}
    (hm : lm ∈ C.feasible) {κ : C.State → ℝ} {dw : ℝ} (hdw : 0 < dw)
    (hout : ∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) (hc : ∀ s, total C G lc s = κ s - dw)
    (hmk : ∀ s, total C G lm s = κ s) : ¬ C.Justified lc :=
  rentControl_not_justified_of_sharesGain (hT.sharesGain hm fun s => by rw [hc s, hmk s]; linarith) hdw hout hc hmk

end Tenancy

section Congestion

variable {W : World} {C : Contract W}

theorem congestion_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lO lC : C.Law} {n : ℕ}
    {a h t : ℝ} (hC : lC ∈ C.feasible) (ht : t ≠ ((n : ℝ) - 1) * h) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hO : ∀ s b, b ∈ G → C.welfare lO s b = CostBenefit.commonsW n a h (a - t))
    (hCw : ∀ s b, b ∈ G → C.welfare lC s b = CostBenefit.commonsW n a h (a - ((n : ℝ) - 1) * h))
    (hout : ∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) : ¬ C.Justified lO :=
  CostBenefit.charge_not_justified hC ht hb₀ hO hCw hout

theorem peak_loss_pos {n : ℕ} {h1 h2 t : ℝ} (hn : (n : ℝ) ≠ 1) (hh : h1 ≠ h2) :
    0 < (t - ((n : ℝ) - 1) * h1) ^ 2 / 2 + (t - ((n : ℝ) - 1) * h2) ^ 2 / 2 := by
  have hne : t - ((n : ℝ) - 1) * h1 ≠ 0 ∨ t - ((n : ℝ) - 1) * h2 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hh
    have : ((n : ℝ) - 1) * (h1 - h2) = 0 := by linarith [hc.1, hc.2]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith : (n : ℝ) = 1) hn
    · linarith
  rcases hne with h | h
  · have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (t - ((n : ℝ) - 1) * h2)]
  · have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg (t - ((n : ℝ) - 1) * h1)]

theorem uniform_charge_not_justified [Nonempty C.State] {G : Finset W.Being} {lU lV : C.Law} {n : ℕ}
    {a1 a2 h1 h2 t : ℝ} (hV : lV ∈ C.feasible) (hn : (n : ℝ) ≠ 1) (hh : h1 ≠ h2) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hU : ∀ s b, b ∈ G → C.welfare lU s b =
      CostBenefit.commonsW n a1 h1 (a1 - t) + CostBenefit.commonsW n a2 h2 (a2 - t))
    (hVw : ∀ s b, b ∈ G → C.welfare lV s b =
      CostBenefit.commonsW n a1 h1 (a1 - ((n : ℝ) - 1) * h1) +
        CostBenefit.commonsW n a2 h2 (a2 - ((n : ℝ) - 1) * h2))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lV s b) : ¬ C.Justified lU := by
  have e1 := CostBenefit.commons_gain n a1 h1 t
  have e2 := CostBenefit.commons_gain n a2 h2 t
  have hpos := peak_loss_pos (t := t) hn hh
  exact General.not_justified_of_group_const hU hVw (by linarith) hout hb₀ (Classical.arbitrary _) hV

end Congestion

namespace Models

open Worlds.Space4

def ownerF (s : Fin 4) : B4 := if s.val < 2 then 0 else 1

def finderF (s : Fin 4) : B4 := if s.val < 2 then 1 else 0

noncomputable def wFind (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = ownerF s then (if l then -1 else -4) else if b = finderF s then (if l then 0 else 2) else 0

theorem wFind_state (φ : ℝ → ℝ) (l : Bool) (s : Fin 4) :
    ∑ b : B4, φ (wFind l s b) = φ (if l then -1 else -4) + φ (if l then 0 else 2) + 2 * φ 0 := by
  fin_cases s <;> simp [wFind, ownerF, finderF, Fin.sum_univ_four] <;> ring

theorem finder_consistent :
    (spaceC Bool Set.univ wFind fun _ _ => 2).Superior true false ∧
      ¬ (spaceC Bool Set.univ wFind fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wFind fun _ _ => 2) := by
  have hsup : (spaceC Bool Set.univ wFind fun _ _ => 2).Superior true false := by
    refine ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => ?_⟩, id, chooser_id,
      Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩⟩
    · rw [spaceC_value hT, spaceC_value hT]
      simp only [wFind_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      have := reward_beats_keeping hφ (x := 0) (c := 1) (u := 2) (v := 4) (by norm_num) (by norm_num)
        (by norm_num)
      norm_num at this
      push_cast
      linarith
    · rw [spaceC_value hT, spaceC_value hT]
      simp only [wFind_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      norm_num
  exact ⟨hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, spaceC_badMinority⟩

noncomputable def wFind2 (l : Bool) (s : Fin 4) (b : B4) : ℝ :=
  if b = ownerF s then (if l then -1 else -2) else if b = finderF s then (if l then 0 else 3) else 0

theorem wFind2_state (φ : ℝ → ℝ) (l : Bool) (s : Fin 4) :
    ∑ b : B4, φ (wFind2 l s b) = φ (if l then -1 else -2) + φ (if l then 0 else 3) + 2 * φ 0 := by
  fin_cases s <;> simp [wFind2, ownerF, finderF, Fin.sum_univ_four] <;> ring

theorem finder_needed : (spaceC Bool Set.univ wFind2 fun _ _ => 2).Justified false ∧
    (spaceC Bool Set.univ wFind2 fun _ _ => 2).Justified true := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      simp only [wFind2_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Bool.false_eq_true, ↓reduceIte]
      norm_num
  · cases l'
    · refine not_superior_of_floor (t := -1) (fun s b => ?_) ⟨0, 0, ?_⟩
      · show (-1 : ℝ) ≤ wFind2 true s b
        unfold wFind2; split_ifs <;> simp_all
      · show wFind2 false 0 0 < -1
        simp [wFind2, ownerF]
    · exact superior_irrefl _

noncomputable def wDisc (l : Fin 3) (_ : Fin 4) (b : B4) : ℝ :=
  if l = 0 then 0 else if l = 1 then (if b = 0 then 4 else 0) else 1

theorem discovery_consistent :
    ¬ (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).Justified 0 ∧
      (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).Superior 2 1 ∧
      (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).Justified 2 ∧
      BadMinority (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2) := by
  have : Nonempty (spaceC (Fin 3) Set.univ wDisc fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨noReward_not_justified (lR := 1) (f := 0) (Set.mem_univ _) (fun s b => ?_) ⟨0, ?_⟩, ?_, ?_,
    spaceC_badMinority⟩
  · show wDisc 0 s b ≤ wDisc 1 s b
    by_cases hb : b = 0 <;> simp [wDisc, hb]
  · show wDisc 0 0 0 < wDisc 1 0 0
    norm_num [wDisc]
  · refine leastReward_superior (G := (Finset.univ : Finset B4)) (f := (0 : B4)) (Finset.mem_univ _) (by simp) (w0 := 1) (x := 0)
      (g := 4) (by norm_num) (fun _ _ => rfl) (fun s => ?_) (fun s b _ hb => ?_) (fun s b _ => ?_)
      (fun s b hb => absurd (Finset.mem_univ b) hb)
    · show wDisc 1 s 0 = 0 + 4
      norm_num [wDisc]
    · show wDisc 1 s b = 0
      simp [wDisc, hb]
    · show wDisc 2 s b = 0 + 4 / (Finset.univ : Finset B4).card
      simp [wDisc, Finset.card_univ]
  · refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    fin_cases l'
    · exact not_superior_of_floor (t := 1) (fun s b => by show (1 : ℝ) ≤ wDisc 2 s b; simp [wDisc])
        ⟨0, 0, by show wDisc 0 0 0 < 1; simp [wDisc]⟩
    · exact not_superior_of_floor (t := 1) (fun s b => by show (1 : ℝ) ≤ wDisc 2 s b; simp [wDisc])
        ⟨0, 1, by show wDisc 1 0 1 < 1; simp [wDisc]⟩
    · exact superior_irrefl _

noncomputable def wDead (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 2 else if b = 2 then (if l then 3 else 1) else 0

noncomputable def dDead : Disapproval (spaceC Bool Set.univ wDead fun _ _ => 2) where
  felt l s b := if l = true ∧ b = 0 then 1 else wDead l s b
  disapproval l _ b := if l = true ∧ b = 0 then 1 else 0
  disapproval_nonneg := fun l _ b => by split_ifs <;> simp_all
  welfare_eq := fun l s b => by
    show wDead l s b = _ + _
    by_cases h : l = true ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [wDead]
    · simp only [h, ↓reduceIte, add_zero]

theorem deadHand_consistent : dDead.Only false true 2 ∧
    ¬ (spaceC Bool Set.univ wDead fun _ _ => 2).Justified false ∧
    BadMinority (spaceC Bool Set.univ wDead fun _ _ => 2) := by
  have hO : dDead.Only false true 2 := by
    intro s c hc2
    show (if false = true ∧ c = 0 then 1 else wDead false s c) - (if true = true ∧ c = 0 then 1 else wDead true s c)
      ≤ (if true = true ∧ c = 0 then 1 else 0) - (if false = true ∧ c = 0 then 1 else 0)
    by_cases hc : c = 0
    · subst hc; norm_num [wDead]
    · simp [hc, hc2, wDead]
  refine ⟨hO, perpetual_not_justified dDead (lM := true) (Set.mem_univ _) hO (fun s => ?_) ⟨0, ?_⟩,
    spaceC_badMinority⟩
  · show wDead false s 2 ≤ wDead true s 2
    norm_num [wDead]
  · show wDead false 0 2 < wDead true 0 2
    norm_num [wDead]

noncomputable def wDead2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 1 then (if l then 0 else 3) else if b = 2 then (if l then 3 else 1) else 0

theorem deadHand_needed : (spaceC Bool Set.univ wDead2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wDead2, Fin.sum_univ_four]

noncomputable def wZon (g d : ℝ) (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 ∨ b = 1 then (if l then 3 + g else 3) else (if l then 1 - d else 1)

theorem wZon_exclusion {g d : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) :
    Exclusion (spaceC Bool Set.univ (wZon g d) fun _ _ => 2) {0, 1} {2, 3} false true g d 2 where
  disj := by decide
  hg := hg
  hd := hd
  inc := fun s b hb => by
    show wZon g d true s b = wZon g d false s b + g
    have : b = 0 ∨ b = 1 := by simpa using hb
    simp [wZon, this]
  mov := fun s b hb => by
    show wZon g d true s b = wZon g d false s b - d
    have : b = 2 ∨ b = 3 := by simpa using hb
    rcases this with rfl | rfl <;> simp [wZon]
  out := fun s b hb => by
    exfalso; apply hb; fin_cases b <;> simp
  inc_above := fun s b hb => by
    show (2 : ℝ) ≤ wZon g d false s b
    have : b = 0 ∨ b = 1 := by simpa using hb
    simp [wZon, this]
    norm_num
  mov_below := fun s b hb => by
    show wZon g d false s b ≤ 2
    have : b = 2 ∨ b = 3 := by simpa using hb
    rcases this with rfl | rfl <;> simp [wZon]

theorem exclusion_consistent :
    ¬ (spaceC Bool Set.univ (wZon 1 2) fun _ _ => 2).Justified true ∧
      BadMinority (spaceC Bool Set.univ (wZon 1 2) fun _ _ => 2) := by
  have : Nonempty (spaceC Bool Set.univ (wZon 1 2) fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  refine ⟨(wZon_exclusion (by norm_num) (by norm_num)).not_justified (w0 := 1) (fun _ _ => rfl)
    (Set.mem_univ _) (by norm_num) ⟨2, by simp⟩ ?_, spaceC_badMinority⟩
  simp

theorem exclusion_band : (spaceC Bool Set.univ (wZon 3 1) fun _ _ => 2).Justified true ∧
    (spaceC Bool Set.univ (wZon 3 1) fun _ _ => 2).Justified false := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      simp [wZon, Fin.sum_univ_four]
      norm_num
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_floor (t := 1) (fun s b => ?_) ⟨0, 2, ?_⟩
      · show (1 : ℝ) ≤ wZon 3 1 false s b
        unfold wZon; split_ifs <;> simp_all
      · show wZon 3 1 true 0 2 < 1
        simp [wZon]

noncomputable def wRent (l : Fin 3) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l = 0 then 4 else if l = 1 then 2 else 9 / 4)
  else if b = 1 then (if l = 0 then 1 else if l = 1 then 5 / 2 else 11 / 4) else 2

theorem rentControl_consistent :
    ¬ (spaceC (Fin 3) Set.univ wRent fun _ _ => 2).Justified 1 ∧
      BadMinority (spaceC (Fin 3) Set.univ wRent fun _ _ => 2) := by
  refine ⟨not_justified_of_better (l' := 2) (Set.mem_univ _) (fun s b => ?_) ⟨0, 0, ?_⟩, spaceC_badMinority⟩
  · show wRent 1 s b ≤ wRent 2 s b
    unfold wRent; split_ifs <;> simp_all <;> norm_num
  · show wRent 1 0 0 < wRent 2 0 0
    norm_num [wRent]

theorem rentControl_needs_transfers :
    (spaceC (Fin 3) {0, 1} wRent fun _ _ => 2).Justified 0 ∧
      (spaceC (Fin 3) {0, 1} wRent fun _ _ => 2).Justified 1 := by
  refine ⟨⟨Or.inl rfl, fun l' hl' => ?_⟩, ⟨Or.inr rfl, fun l' hl' => ?_⟩⟩
  · rcases hl' with rfl | rfl
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [spaceC_value hT, spaceC_value hT]
      simp [wRent, Fin.sum_univ_four]
      norm_num
  · rcases hl' with rfl | rfl
    · refine not_superior_of_floor (t := 2) (fun s b => ?_) ⟨0, 1, ?_⟩
      · show (2 : ℝ) ≤ wRent 1 s b
        unfold wRent; split_ifs <;> simp_all; norm_num
      · show wRent 0 0 1 < 2
        norm_num [wRent]
    · exact superior_irrefl _

noncomputable def wTen (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then 3 else if b = 1 then (if l then 2 else 1) else 0

theorem tenure_consistent :
    TenureGain (spaceC Bool Set.univ wTen fun _ _ => 2) false true 0 1 ∧
      ¬ (spaceC Bool Set.univ wTen fun _ _ => 2).Justified false ∧
      BadMinority (spaceC Bool Set.univ wTen fun _ _ => 2) := by
  have h : TenureGain (spaceC Bool Set.univ wTen fun _ _ => 2) false true 0 1 :=
    { ne := by decide
      tenant_le := fun s => by show wTen false s 1 ≤ wTen true s 1; norm_num [wTen]
      tenant_lt := ⟨0, by show wTen false 0 1 < wTen true 0 1; norm_num [wTen]⟩
      landlord_le := fun s => by show wTen false s 0 ≤ wTen true s 0; norm_num [wTen]
      others_le := fun s c hc hl => by show wTen false s c ≤ wTen true s c; simp [wTen, hc, hl] }
  exact ⟨h, h.not_justified (Set.mem_univ _), spaceC_badMinority⟩

noncomputable def wTen2 (l : Bool) (_ : Fin 4) (b : B4) : ℝ :=
  if b = 0 then (if l then 1 else 3) else if b = 1 then (if l then 2 else 1) else 0

theorem tenure_needed : (spaceC Bool Set.univ wTen2 fun _ _ => 2).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    rw [spaceC_value hT, spaceC_value hT]
    simp [wTen2, Fin.sum_univ_four]
    norm_num

def GF : Finset B4 := {0, 1}

abbrev LGF := Bool × (Fin 4 → B4 → ℝ)

noncomputable def baseGF (r : Bool) (b : B4) : ℝ := if r then (if b = 1 then -1 else 0) else (if b = 0 then -3 else 0)

noncomputable def wGF (l : LGF) (s : Fin 4) (b : B4) : ℝ := baseGF l.1 b + l.2 s b

def FGF : Set LGF := {l | (∀ s, ∑ b ∈ GF, l.2 s b = 0) ∧ ∀ s b, b ∉ GF → l.2 s b = 0}

theorem transfers_GF : Transfers (spaceC LGF FGF wGF fun _ _ => 2) GF := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + if b ∈ GF then τ s b else 0), ⟨fun s => ?_, fun s b hb => ?_⟩,
    fun s b => ?_⟩
  · show ∑ b ∈ GF, (l'.2 s b + if b ∈ GF then τ s b else 0) = 0
    rw [Finset.sum_add_distrib, hl'.1 s, zero_add]
    refine (Finset.sum_congr rfl fun b hb => ?_).trans (hτ s)
    simp only [hb, ↓reduceIte]
  · show l'.2 s b + (if b ∈ GF then τ s b else 0) = 0
    simp only [hb, ↓reduceIte, hl'.2 s b hb, add_zero]
  · show wGF _ s b = wGF l' s b + _
    unfold wGF
    by_cases hb : b ∈ GF <;> simp only [hb, ↓reduceIte, add_zero, add_assoc]

theorem goodFaith_consistent :
    ¬ (spaceC LGF FGF wGF fun _ _ => 2).Justified (false, fun _ _ => 0) ∧
      BadMinority (spaceC LGF FGF wGF fun _ _ => 2) := by
  have : Nonempty (spaceC LGF FGF wGF fun _ _ => 2).State := ⟨(0 : Fin 4)⟩
  have h0 : ((true, fun _ _ => 0) : LGF) ∈ FGF := ⟨fun s => by simp, fun _ _ _ => rfl⟩
  refine ⟨dearerAvoider_not_justified (o := (0 : B4)) (bu := (1 : B4)) transfers_GF h0 (κ := fun _ => 0) (a := 1) (b := 3)
    (L := 5) (by norm_num) (by norm_num) (fun s c hc => ?_) (fun s => ?_) (fun s => ?_), spaceC_badMinority⟩
  · show wGF _ s c ≤ wGF _ s c
    have : c ≠ 0 ∧ c ≠ 1 := by simpa using hc
    simp [wGF, baseGF, this.1, this.2]
  · show ∑ b ∈ ({0, 1} : Finset B4), wGF (false, fun _ _ => 0) s b = 0 - borne 3 5
    rw [Finset.sum_pair (by decide)]
    norm_num [wGF, baseGF, borne]
  · show ∑ b ∈ ({0, 1} : Finset B4), wGF (true, fun _ _ => 0) s b = 0 - borne 1 5
    rw [Finset.sum_pair (by decide)]
    norm_num [wGF, baseGF, borne]

end Models

@[deprecated (since := "2026-12-11")] alias costlier_not_justified := Contract.costlier_not_justified

end Lex.PropertyII
