/-
Lex.CivilGaps: results for paragraphs of the civil chapter (Chapter 3) that the earlier modules left without a
theorem. Each section names the article it supports.

1. Piercing where it deters in no state (V88(4)): the contract-level form. Every chooser weakly prefers the shield
   over the whole veil, for any number of victims of equal base, and a cautious chooser strictly where the entity
   pays part of the harm.
2. The sorting rule itself (V82(3), and every rule that applies a `Contract.Sorting` test): among the laws that differ
   only in which items go ahead, the gain shared by fixed shares, the rule that lets through exactly what passes the
   test is justified (no such law is superior to it).
3. The commons under I2 (V3(1), (2)): overuse needs only one self-interested user; under I2 open access overuses with
   chance above one half wherever the others use the resource.
4. Caps on hours (V179(2)): a cap at the efficient level prices the fatigue externality: a self-interested being
   works at least the efficient hours without it; with the gain shared out the uncapped law is not justified (every
   chooser, given TU).
-/
import Lex.Corporations
import Lex.CorporationsII
import Lex.Property
import Lex.MarketFailures

open Finset

namespace Lex.CivilGaps

/-! ## 1. Piercing where it deters in no state (V88(4)) -/

section Shield

/-- **The shield's sharing of the loss, for `n` victims** (every concave chooser). Under piercing that deters in no
state, the bad controller pays the victims' whole harm: positions `w − n h` and `n` times `w`. Under the shield the
entity pays each victim `a ≤ h`: positions `w − n a` and `n` times `w − h + a`. The total is the same, and every
concave `φ` values the shield's positions at least as much: each is a mixture of `w − n h` and `w`. -/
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
/-- The group sum of a chooser's expectations over the controller and the victims, state by state. -/
theorem gsum_states (hD : Corporations.PartialVehicle C k V lS lP base h a (fun _ => False)) (φ : ℝ → ℝ)
    (l : C.Law) : Contract.gsum C (insert k V) φ l =
      C.chance k * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s k) + ∑ v ∈ V, φ (C.welfare l s v)) := by
  rw [Contract.gsum_equal hD.equal]
  congr 1
  unfold Contract.expect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, Finset.sum_insert hD.controller_not_victim]

/-- Each state, for every concave chooser: the shield is at least as good for the controller and the victims. -/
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
/-- **Where piercing deters in no state, every chooser weakly prefers the shield** (V88(4); the contract-level
`Prefers` form of `Corporations.transfer_not_favoured`). Under premise D' with deterrence in no state
(`Corporations.PartialVehicle` with `det` false), with the controller and its victims of equal base and the entity
paying each victim `a`, `0 ≤ a ≤ h`, every increasing concave chooser weakly prefers the shield over the whole veil,
for any number of victims. -/
theorem shield_prefers (hD : Corporations.PartialVehicle C k V lS lP base h a (fun _ => False))
    (hbase : ∀ v ∈ V, base v = base k) (ha : 0 ≤ a) (hah : a ≤ h) : C.Prefers lS lP := by
  refine Contract.prefers_of_gsum (insert k V) (fun s b hb => hD.others s b hb) fun φ hφ => ?_
  rw [gsum_states hD, gsum_states hD]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (state_le hD hbase ha hah hφ.2 s) (C.prob_pos s).le) (C.chance_pos k).le

open Classical in
/-- **And strictly for a cautious chooser where the entity pays part of the harm** (V88(4)): with a victim, a state
in which the controller is bad, and `0 < a < h`, the shield is superior to piercing that deters in no state (every
chooser weakly, the chooser `min (·, m)` strictly, `m` the lower of the shield's two positions). -/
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

/-! ## 2. The sorting rule is justified among the allocation rules -/

section SortingRule

variable {W : World} {C : Contract W}

/-- **Premise shape: an allocation shared by fixed shares.** Under the law `l` each being `b` of the group `G` gets,
in the state `s`, a base `base s b` plus the share `θ b ≥ 0` of the value of the items of `I` that go ahead
(`go s i`). The laws of the family differ only in which items go ahead; how the value is shared is the same. -/
structure SharedAlloc (C : Contract W) (G : Finset W.Being) (l : C.Law) {ι : Type*} (I : Finset ι)
    (base : C.State → W.Being → ℝ) (θ : W.Being → ℝ) (v : C.State → ι → ℝ) (go : C.State → ι → Prop) : Prop where
  welfare_eq : ∀ s, ∀ b ∈ G, C.welfare l s b = base s b + θ b * ∑ i ∈ I, Contract.gated (go s i) (v s i)

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → W.Being → ℝ} {θ : W.Being → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

/-- The allocation rules of the family: the laws that share the items' value by `θ` with some rule `go` of which
items go ahead, and leave every being outside `G` as `lE` does at most. -/
def AllocFamily (C : Contract W) (G : Finset W.Being) {ι : Type*} (I : Finset ι) (base : C.State → W.Being → ℝ)
    (θ : W.Being → ℝ) (v : C.State → ι → ℝ) (lE : C.Law) : Set C.Law :=
  {l | (∃ go : C.State → ι → Prop, SharedAlloc C G l I base θ v go) ∧
    ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b}

/-- **The sorting rule is justified among the allocation rules** (every chooser; V82(3) and every article that
applies a `Contract.Sorting` test). If the test sorts (what passes has no negative value, what fails no positive
value) and the shares are not negative, the law `lE` that lets through exactly what passes is at least as good for
every being, in every state, as every law of the family; so no law of the family is superior to it. -/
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

/-- **Where every feasible law is an allocation rule of the family, the sorting rule is justified** (every chooser). -/
theorem sorting_justified {lE : C.Law} (hS : Contract.Sorting v ok) (hθ : ∀ b ∈ G, 0 ≤ θ b)
    (hE : SharedAlloc C G lE I base θ v ok) (hf : lE ∈ C.feasible)
    (hall : C.feasible ⊆ AllocFamily C G I base θ v lE) : C.Justified lE :=
  ⟨hf, fun l hl => (sorting_justifiedWithin hS hθ hE hf).2.2 l hl (hall hl)⟩

/-- **The non-profit rule is justified among the rules on the form** (every chooser; V82(3)). The items are the
activities; `v s i` is what the non-profit form adds over the best for-profit form; Hansmann's test `unver` (quality
unverifiable, slack small) sorts. Among the laws that differ only in where the form may be used, its value shared by
fixed shares, the law that allows the form exactly where the test passes is not beaten by any: the ban
(`CorporationsII.nonprofitBan_not_justified`) and the mandate (`CorporationsII.nonprofitMandate_not_justified`) are
rejected, and this rule stands. -/
theorem nonprofitRule_justifiedWithin {lE : C.Law} {unver : C.State → ι → Prop} (hS : Contract.Sorting v unver)
    (hθ : ∀ b ∈ G, 0 ≤ θ b) (hE : SharedAlloc C G lE I base θ v unver) (hf : lE ∈ C.feasible) :
    C.JustifiedWithin (AllocFamily C G I base θ v lE) lE :=
  sorting_justifiedWithin hS hθ hE hf

end SortingRule

/-! ## 3. The commons under I2 (V3(1), (2)) -/

section Commons

open Property

/-- **Overuse needs one self-interested user** (clean). If a single user `j` best-responds (its effort is not
negative and no other nonnegative effort gives it more, the others' efforts as they are), the others' use is
positive, `A` strictly decreases and `Xs` is an efficient total, the total effort is at least `Xs`. The other users'
efforts may be anything: `Property.overuse` asks every user to best-respond, but its proof uses only `j`. -/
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

/-- **Premise shape: open access in the contract.** Under the law `lo` each user of `G` (an actor) sets its effort
through its action (`lvl`, onto the reals); its effort is not negative; its payoff is a part `κ` that its own effort
does not change plus its rent `y (A (y + Y) − c)`, `Y` the others' efforts. Nothing is assumed about the users that
are not self-interested in a state. -/
structure OpenAccess (C : Contract W) (lo : C.Law) (G : Finset W.Being) (A : ℝ → ℝ) (c : ℝ)
    (lvl : C.Action → ℝ) (κ : C.State → W.Being → ℝ) : Prop where
  actor : ∀ b ∈ G, W.actor b
  level : Function.Surjective lvl
  effort_nonneg : ∀ s, ∀ b ∈ G, 0 ≤ lvl (C.act lo s b)
  payoff : ∀ s, ∀ b ∈ G, ∀ x, C.payoffIf lo s b x =
    κ s b + lvl x * (A (lvl x + (tot G (fun i => lvl (C.act lo s i)) - lvl (C.act lo s b))) - c)

/-- The users' efforts in the state `s`. -/
def effort (lo : C.Law) (lvl : C.Action → ℝ) (s : C.State) : W.Being → ℝ := fun i => lvl (C.act lo s i)

/-- **In every state in which one user is self-interested, open access overuses** (I1), wherever the others use the
resource: the total effort is at least the efficient total. -/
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
/-- **Under I2 open access overuses with chance above one half** (V3(1), (2), under the author's premise I2 rather
than `Property.Commons`' every user self-interested in every state). Wherever the others use the resource, the states
in which the total effort is at least the efficient total carry more than half the chance: they include every state
in which the one user `j` is self-interested, and by I2 those do. -/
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

/-! ## 4. Caps on hours (V179(2)) -/

section Hours

/-- **Without a cap a self-interested being works at least the efficient hours** (clean, no calculus). If `qm`
maximizes its own payoff `π`, `qs` maximizes `π − H` (`H` the harm its fatigue does to others), and `H` strictly
increases with the hours, then `qs ≤ qm`. -/
theorem market_hours_ge {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm) (hs : ∀ q, π q - H q ≤ π qs - H qs)
    (hH : StrictMono H) : qs ≤ qm := by
  by_contra hlt
  push Not at hlt
  have h1 := hm qs
  have h2 := hs qm
  have h3 := hH hlt
  linarith

variable {W : World} {C : Contract W}

/-- **Premise shape: a cap on hours.** Under the uncapped law `lf` the being `b` (an actor) chooses its hours through
its action (`lvl`, onto); its payoff is `π` of its hours, and the group `G` (the being and those its fatigue
endangers) has the total `π − H` at the hours it works, plus `κ`. Under the capped law `lc` the hours are the same
where they do not exceed the cap `qs`, and `qs` where they do: the cap changes nothing else. `qs` is the efficient
level; non-members are no worse off under `lc`; `π` and `H` are differentiable and the marginal harm positive. -/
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

/-- **The cap never lowers the group's total** in any state. -/
theorem HoursCap.total_le {G : Finset W.Being} {lf lc : C.Law} {b : W.Being} {lvl : C.Action → ℝ}
    {π H : ℝ → ℝ} {κ qs : ℝ} (hC : HoursCap C G lf lc b lvl π H κ qs) (s : C.State) :
    Contract.total C G lf s ≤ Contract.total C G lc s := by
  rw [hC.uncapped, hC.capped]
  rcases le_total (lvl (C.act lf s b)) qs with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    linarith [hC.efficient (lvl (C.act lf s b))]

/-- **A cap on hours at the efficient level prices the fatigue externality** (V179(2); every chooser, given TU). In a
state in which the being is self-interested (I2 gives one), it works the hours that maximize its own payoff, at least
the efficient hours (`market_hours_ge`), and wastes surplus (`MarketFailures.market_inefficient`); the cap brings it to
the efficient level and never lowers the total. With the gain shared out (TU), the uncapped law is not justified
where the cap is feasible. -/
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
