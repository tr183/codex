import Lex.BareTwoSides
import Lex.IP
import Lex.CivilGaps

namespace Lex.BareAccounts

open Finset Contract Filter

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem surplus_always (l : C.Law) (x : ℝ) : ∃ k0, Surplus C G k0 l x := ⟨fun s => total C G l s - x, fun s => by ring⟩

theorem alloc_always {ι : Type*} (l : C.Law) (I : Finset ι) (v : C.State → ι → ℝ) (go : C.State → ι → Prop) :
    ∃ base, Alloc C G l I base v go := ⟨fun s => total C G l s - ∑ i ∈ I, gated (go s i) (v s i), ⟨fun s => by ring⟩⟩

theorem sharedAlloc_always {ι : Type*} (l : C.Law) (I : Finset ι) (θ : W.Being → ℝ) (v : C.State → ι → ℝ)
    (go : C.State → ι → Prop) : ∃ base, CivilGaps.SharedAlloc C G l I base θ v go :=
  ⟨fun s b => C.welfare l s b - θ b * ∑ i ∈ I, gated (go s i) (v s i), ⟨fun s b _ => by ring⟩⟩

theorem selects_always {ι : Type*} (l : C.Law) (I : Finset ι) (w v : ι → ℝ) (d : ι → Bool) :
    ∃ κ, Selects C G I w v κ l d := ⟨fun s => total C G l s - Selection.gain I w v d, ⟨fun s => by ring⟩⟩

theorem pairCost_always (l l' : C.Law) (x y : W.Being) (c : C.State → ℝ) :
    ∃ κ c' : C.State → ℝ, (∀ s, C.welfare l s x + C.welfare l s y = κ s - c s) ∧
      ∀ s, C.welfare l' s x + C.welfare l' s y = κ s - c' s :=
  ⟨fun s => C.welfare l s x + C.welfare l s y + c s,
    fun s => C.welfare l s x + C.welfare l s y + c s - (C.welfare l' s x + C.welfare l' s y),
    fun s => by ring, fun s => by ring⟩

theorem surplus_pair_iff : (∃ k0 x y, Surplus C G k0 l x ∧ Surplus C G k0 l' y ∧ x < y) ↔
    ∃ d, 0 < d ∧ ∀ s, total C G l' s = total C G l s + d := by
  constructor
  · rintro ⟨k0, x, y, hx, hy, hxy⟩
    exact ⟨y - x, sub_pos.2 hxy, fun s => by rw [hx s, hy s]; ring⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨total C G l, 0, d, fun s => by ring, h, hd⟩

theorem alloc_pair_iff {ι : Type*} {I : Finset ι} {v : C.State → ι → ℝ} {go go' : C.State → ι → Prop} :
    (∃ base, Alloc C G l I base v go ∧ Alloc C G l' I base v go') ↔
      ∀ s, total C G l' s - total C G l s = ∑ i ∈ I, gated (go' s i) (v s i) - ∑ i ∈ I, gated (go s i) (v s i) := by
  constructor
  · rintro ⟨base, h, h'⟩ s
    rw [h.total_eq, h'.total_eq]; ring
  · intro h
    exact ⟨fun s => total C G l s - ∑ i ∈ I, gated (go s i) (v s i), ⟨fun s => by ring⟩, ⟨fun s => by linarith [h s]⟩⟩

theorem selects_pair_iff {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {d d' : ι → Bool} :
    (∃ κ, Selects C G I w v κ l d ∧ Selects C G I w v κ l' d') ↔
      ∀ s, total C G l' s - total C G l s = Selection.gain I w v d' - Selection.gain I w v d := by
  constructor
  · rintro ⟨κ, h, h'⟩ s
    rw [h.total_eq, h'.total_eq]; ring
  · intro h
    exact ⟨fun s => total C G l s - Selection.gain I w v d, ⟨fun s => by ring⟩, ⟨fun s => by linarith [h s]⟩⟩

theorem jointCost_iff {x y : W.Being} : (∃ κ c c', JointCost C x y l l' κ c c' ∧ (∀ s, c' s ≤ c s) ∧ ∃ s, c' s < c s) ↔
    (∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) ∧
      (∀ s, C.welfare l s x + C.welfare l s y ≤ C.welfare l' s x + C.welfare l' s y) ∧
      ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y := by
  constructor
  · rintro ⟨κ, c, c', h, hle, s, hs⟩
    exact ⟨h.rest, fun s => by linarith [h.pair s, h.pair' s, hle s], s, by linarith [h.pair s, h.pair' s]⟩
  · rintro ⟨h1, h2, s, hs⟩
    exact ⟨0, fun s => -(C.welfare l s x + C.welfare l s y), fun s => -(C.welfare l' s x + C.welfare l' s y),
      ⟨fun s => by simp, fun s => by simp, h1⟩, fun s => neg_le_neg (h2 s), s, neg_lt_neg hs⟩

theorem jointCost_iff_waste [DecidableEq W.Being] {x y : W.Being} (hxy : x ≠ y) :
    (∃ κ c c', JointCost C x y l l' κ c c' ∧ (∀ s, c' s ≤ c s) ∧ ∃ s, c' s < c s) ↔ Waste C {x, y} l l' := by
  have ht : ∀ (m : C.Law) s, total C {x, y} m s = C.welfare m s x + C.welfare m s y := fun m s => Finset.sum_pair hxy
  rw [jointCost_iff]
  constructor
  · rintro ⟨h1, h2, s, hs⟩
    refine ⟨fun s b hb => ?_, fun s => by rw [ht, ht]; exact h2 s, s, by rw [ht, ht]; exact hs⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h1 s b hb.1 hb.2
  · rintro ⟨h1, h2, s, hs⟩
    refine ⟨fun s b hx hy => h1 s b (by simp [hx, hy]), fun s => by rw [← ht, ← ht]; exact h2 s, s, by rw [← ht, ← ht]; exact hs⟩

theorem socialCost_iff : (∃ κ x y, SocialCost C G l l' κ x y ∧ y < x) ↔
    (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ d, 0 < d ∧ ∀ s, total C G l' s = total C G l s + d := by
  constructor
  · rintro ⟨κ, x, y, h, hxy⟩
    exact ⟨h.out, x - y, sub_pos.2 hxy, fun s => by rw [h.total_l, h.total_l']; ring⟩
  · rintro ⟨h1, d, hd, h⟩
    exact ⟨total C G l, 0, -d, ⟨fun s => by ring, fun s => by rw [h s]; ring, h1⟩, by linarith⟩

theorem waste_stands (hG : BareTwoSides.EqualStanding C G) (h : Waste C G l l') :
    ¬ C.Superior l l' ∧ ∀ cap, ¬ C.SuperiorAPG cap l l' := BareTwoSides.stands hG h.out h.le h.lt

theorem waste_iff_costlier : Waste C G l l' ↔ ∃ κ, Costlier C G l l' κ :=
  ⟨fun h => ⟨fun s => total C G l' s - total C G l s, h.out, fun s => by linarith, fun s => sub_nonneg.2 (h.le s),
    h.lt.imp fun s hs => sub_pos.2 hs⟩, fun ⟨_, h⟩ => h.waste⟩

theorem waste_iff_burns : Waste C G l l' ↔ ∃ L, Burns C G l l' L :=
  ⟨fun h => ⟨fun s => total C G l' s - total C G l s, h.out, fun s => by ring, fun s => sub_nonneg.2 (h.le s),
    h.lt.imp fun s hs => sub_pos.2 hs⟩, fun ⟨_, h⟩ => h.waste⟩

theorem burns_unique {L L' : C.State → ℝ} (h : Burns C G l l' L) (h' : Burns C G l l' L') : L = L' :=
  funext fun s => by linarith [h.total_eq s, h'.total_eq s]

theorem common_cost_iff {J : Type*} [Nonempty J] {r : J → C.Law} : (∃ κ, ∀ j, Costlier C G (r j) l' κ) ↔
    (∀ j s b, b ∉ G → C.welfare (r j) s b ≤ C.welfare l' s b) ∧ (∀ j s, total C G (r j) s ≤ total C G l' s) ∧
      ∃ s, ∃ ε, 0 < ε ∧ ∀ j, total C G (r j) s + ε ≤ total C G l' s := by
  classical
  constructor
  · rintro ⟨κ, h⟩
    obtain ⟨s, hs⟩ := (h (Classical.arbitrary J)).pos
    exact ⟨fun j => (h j).out, fun j s => by linarith [(h j).cost s, (h j).nonneg s], s, κ s, hs, fun j => (h j).cost s⟩
  · rintro ⟨h1, h2, s, ε, hε, h3⟩
    refine ⟨fun x => if x = s then ε else 0, fun j => ⟨h1 j, fun x => ?_, fun x => ?_, s, by simpa using hε⟩⟩
    · by_cases hx : x = s
      · subst hx; simpa using h3 j
      · simpa [hx] using h2 j x
    · by_cases hx : x = s
      · simpa [hx] using hε.le
      · simp [hx]

theorem prefers_of_gsum_le (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hG : ∀ φ, Chooser φ → gsum C G φ l ≤ gsum C G φ l') : C.Prefers l' l := by
  classical
  refine (Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT φ hφ => ?_
  have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have hval : ∀ m : C.Law, C.value T φ m = gsum C G φ m +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare m s b) := fun m => by
    unfold Contract.value gsum Contract.expect
    rw [Finset.sum_congr rfl fun s _ => (Finset.sum_sdiff hsub).symm, Finset.sum_add_distrib, add_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hval, hval]
  refine add_le_add (hG φ hφ) (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb => ?_)
  exact mul_le_mul_of_nonneg_left (hφ.1 (hout s b (Finset.mem_sdiff.1 hb).2)) (C.weight_pos s b).le

theorem cut_prefers {D : Finset W.Being} {lN lF : C.Law} {t : W.Being → ℝ} (h1 : ∀ s, ∀ b ∈ D, t b ≤ C.welfare lF s b)
    (h2 : ∀ s, ∀ b ∈ D, C.welfare lN s b < C.welfare lF s b → C.welfare lF s b = t b)
    (h3 : ∀ b ∈ D, ∑ s ∈ C.states, C.prob s * C.welfare lN s b ≤ ∑ s ∈ C.states, C.prob s * C.welfare lF s b)
    (hout : ∀ s b, b ∉ D → C.welfare lN s b ≤ C.welfare lF s b) : C.Prefers lF lN :=
  prefers_of_gsum_le hout fun φ hφ => Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (by
    rw [expect_eq_lot, expect_eq_lot]
    exact cut_le prob_nonneg' hφ (t := t b) (fun s _ => h1 s b hb) (fun s _ hs => h2 s b hb hs) (h3 b hb))
    (C.chance_pos b).le

theorem pool_prefers {lR lP : C.Law} {v : ℝ} (h1 : ∀ s, ∀ b ∈ G, C.welfare lP s b = v)
    (h2 : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) ≤ 0)
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lP s b) : C.Prefers lP lR :=
  prefers_of_gsum_le hout fun _ hφ => gsum_le_of_sure h1 h2 hφ

theorem fair_prefers {lU lF : C.Law} {v : W.Being → ℝ} (h1 : ∀ s, ∀ b ∈ G, C.welfare lF s b = v b)
    (h2 : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare lU s b ≤ mass C * v b)
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lF s b) : C.Prefers lF lU :=
  prefers_of_gsum_le hout fun _ hφ => Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
    (expect_le_of_floor (x := v b) (fun s => (h1 s b hb).ge) (h2 b hb) hφ) (C.chance_pos b).le

theorem value_concave {K : Set ℝ} {pol : ℝ → C.Law} (hK : Convex ℝ K)
    (h : ∀ s b, ConcaveOn ℝ K fun u => C.welfare (pol u) s b) (T : ℕ) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ConcaveOn ℝ K fun u => C.value T φ (pol u) := by
  refine ⟨hK, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Contract.value, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 := (h s c).2 hx hy ha hb hab
  have h2 := hφ.2.2 (Set.mem_univ (C.welfare (pol x) s c)) (Set.mem_univ (C.welfare (pol y) s c)) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  have h3 := h2.trans (hφ.1 h1)
  have h4 := mul_le_mul_of_nonneg_left h3 (C.weight_pos s c).le
  linarith

theorem payments_between {K : Set ℝ} {pol : ℝ → C.Law} (hK : Convex ℝ K)
    (h : ∀ s b, ConcaveOn ℝ K fun u => C.welfare (pol u) s b) {p q u : ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hpl : C.Prefers (pol p) l) (hql : C.Prefers (pol q) l) (h1 : p ≤ u) (h2 : u ≤ q) : C.Prefers (pol u) l := by
  filter_upwards [hpl, hql] with T hT hT' φ hφ
  have hu : u ∈ segment ℝ p q := by rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩
  have := (value_concave hK h T hφ).ge_on_segment hp hq hu
  exact (le_min (hT φ hφ) (hT' φ hφ)).trans this

theorem middle_wins {K : Set ℝ} {pol : ℝ → C.Law} (hK : Convex ℝ K)
    (h : ∀ s b, ConcaveOn ℝ K fun u => C.welfare (pol u) s b) {p q u : ℝ} (hp : p ∈ K) (hq : q ∈ K)
    (hpl : C.Prefers (pol p) l) (hql : C.Prefers (pol q) l) (h1 : p ≤ u) (h2 : u ≤ q) (hu : C.Superior (pol u) l) :
    C.Superior (pol ((p + q) / 2)) l := by
  have hm1 : p ≤ (p + q) / 2 := by linarith
  have hm2 : (p + q) / 2 ≤ q := by linarith
  refine ⟨payments_between hK h hp hq hpl hql hm1 hm2, ?_⟩
  obtain ⟨φ, hφ, hs⟩ := hu.2
  refine ⟨φ, hφ, ?_⟩
  have huK : u ∈ K := hK.ordConnected.out hp hq ⟨h1, h2⟩

  have key : ∀ e, e ∈ K → C.Prefers (pol e) l → (∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * u + b * e = (p + q) / 2) →
      ∀ᶠ T in atTop, C.value T φ l < C.value T φ (pol ((p + q) / 2)) := by
    rintro e heK he ⟨a, b, ha, hb, hab, hm⟩
    filter_upwards [hs, he] with T hT hT'
    have hc := (value_concave hK h T hφ).2 huK heK ha.le hb hab
    simp only [smul_eq_mul] at hc
    rw [hm] at hc
    have h3 := mul_lt_mul_of_pos_left hT ha
    have h4 := mul_le_mul_of_nonneg_left (hT' φ hφ) hb
    have h5 : C.value T φ l = a * C.value T φ l + b * C.value T φ l := by rw [← add_mul, hab, one_mul]
    linarith
  rcases le_total u ((p + q) / 2) with hle | hle
  · rcases (sub_nonneg.2 (hle.trans hm2)).eq_or_lt with h0 | hpos
    · exact key q hq hql ⟨1, 0, one_pos, le_rfl, by ring, by linarith⟩
    · refine key q hq hql ⟨(q - (p + q) / 2) / (q - u), ((p + q) / 2 - u) / (q - u), ?_, div_nonneg (by linarith) hpos.le, ?_, ?_⟩
      · refine div_pos ?_ hpos
        by_contra hn
        have : p = q := by linarith
        subst this; linarith
      · rw [← add_div, div_eq_one_iff_eq hpos.ne']; ring
      · field_simp; ring
  · rcases (sub_nonneg.2 (hm1.trans hle)).eq_or_lt with h0 | hpos
    · exact key p hp hpl ⟨1, 0, one_pos, le_rfl, by ring, by linarith⟩
    · refine key p hp hpl ⟨((p + q) / 2 - p) / (u - p), (u - (p + q) / 2) / (u - p), ?_, div_nonneg (by linarith) hpos.le, ?_, ?_⟩
      · refine div_pos ?_ hpos
        by_contra hn
        have : p = q := by linarith
        subst this; linarith
      · rw [← add_div, div_eq_one_iff_eq hpos.ne']; ring
      · field_simp; ring

theorem one_payment_iff {M : Type*} {W : M → World} {C : ∀ i, Contract (W i)} {pol : ∀ i, ℝ → (C i).Law} {l : ∀ i, (C i).Law}
    {K : Set ℝ} (hK : Convex ℝ K) (h : ∀ i s b, ConcaveOn ℝ K fun u => (C i).welfare (pol i u) s b) {p q : ℝ}
    (hpq : ∀ u, (u ∈ K ∧ ∀ i, (C i).Prefers (pol i u) (l i)) ↔ p ≤ u ∧ u ≤ q) :
    (∃ u ∈ K, (∀ i, (C i).Prefers (pol i u) (l i)) ∧ ∃ i, (C i).Superior (pol i u) (l i)) ↔
      p ≤ q ∧ ∃ i, (C i).Superior (pol i ((p + q) / 2)) (l i) := by
  constructor
  · rintro ⟨u, hu, hw, i, hi⟩
    obtain ⟨h1, h2⟩ := (hpq u).1 ⟨hu, hw⟩
    have hle := h1.trans h2
    obtain ⟨hpK, hpw⟩ := (hpq p).2 ⟨le_rfl, hle⟩
    obtain ⟨hqK, hqw⟩ := (hpq q).2 ⟨hle, le_rfl⟩
    exact ⟨hle, i, middle_wins hK (h i) hpK hqK (hpw i) (hqw i) h1 h2 hi⟩
  · rintro ⟨hle, i, hi⟩
    obtain ⟨hmK, hmw⟩ := (hpq ((p + q) / 2)).2 ⟨by linarith, by linarith⟩
    exact ⟨_, hmK, hmw, i, hi⟩

theorem no_common_payment : (∃ u : ℝ, 0 ≤ min (u - 2) (5 - u) ∧ 2 ≤ (u - 2) + (5 - u)) ∧
    (∃ u : ℝ, 0 ≤ min (u + 2) (1 - u) ∧ 2 ≤ (u + 2) + (1 - u)) ∧
      ¬ ∃ u : ℝ, 0 ≤ min (u - 2) (5 - u) ∧ 0 ≤ min (u + 2) (1 - u) := by
  refine ⟨⟨3, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨u, h1, h2⟩
  have := (le_min_iff.1 h1).1
  have := (le_min_iff.1 h2).2
  linarith

theorem exitCap_iff {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} : (∃ base loss, ExitCap C lN lE R e base loss) ↔
    (∀ s, ∀ r ∈ R, C.welfare lN s r ≤ C.welfare lE s r) ∧ ∀ s b, b ∉ R → C.welfare lE s b = C.welfare lN s b := by
  constructor
  · rintro ⟨base, loss, h⟩
    exact ⟨fun s r hr => by rw [h.stay s r hr, h.leave s r hr]; linarith [min_le_left (loss s r) e], h.out⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s r => C.welfare lE s r + e, fun s r => e + (C.welfare lE s r - C.welfare lN s r), ⟨fun s r _ => by ring, ?_, h2⟩⟩
    intro s r hr
    rw [min_eq_right (by linarith [h1 s r hr])]; ring

theorem saving_iff {d : W.Being} : (∃ κ, Saving C l l' d κ) ↔
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s d < C.welfare l' s d := by
  constructor
  · rintro ⟨κ, h⟩
    exact ⟨h.paretoBetter.1, h.pos.imp fun s hs => by linarith [h.gain s]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun s => C.welfare l' s d - C.welfare l s d,
      ⟨fun s => by linarith, fun s b _ => h1 s b, fun s => by linarith [h1 s d], h2.imp fun s hs => by linarith⟩⟩

theorem harmless_iff {D : Disapproval C} {P : Finset W.Being} : Harmless C D P l l' ↔
    (∀ s b, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s b, b ∈ P ∧ C.welfare l s b < C.welfare l' s b := by
  constructor
  · exact fun h => ⟨h.le, h.gain⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun s b _ => h1 s b, h2, fun s c _ => ?_⟩
    have := h1 s c
    rw [D.welfare_eq, D.welfare_eq] at this
    linarith

theorem lower_rate_better {own own' paid paid' : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare l s b = own s b + paid s b)
    (h' : ∀ s b, C.welfare l' s b = own' s b + paid' s b) (ho : ∀ s b, own s b ≤ own' s b) (hp : ∀ s b, paid s b ≤ paid' s b)
    (hs : ∃ s b, own s b < own' s b) (hf : l' ∈ C.feasible) : ¬ C.Justified l := by
  obtain ⟨s, b, hs⟩ := hs
  exact not_justified_of_better hf (fun s b => by rw [h, h']; linarith [ho s b, hp s b]) ⟨s, b, by rw [h, h']; linarith [hp s b]⟩

end Lex.BareAccounts
