import Lex.BareCounting
import Lex.LongRun
import Lex.ConstPremises
import Lex.SmallTable

open Finset Filter Topology

namespace Lex.BareLasting

open Contract Catastrophe LongRun BareCounting

variable {W : World} {C : Contract W}

theorem own_leaky (Z : Hazard C) {lV : C.Law} {g w : ℝ} (hV : Leaky Z lV g w) (φ : ℝ → ℝ) (b : W.Being) :
    ∑ s ∈ C.states, C.prob s * φ (C.welfare lV s b) =
      (Z.q (W.gen b) * φ w + (1 - Z.q (W.gen b)) * φ g) * ∑ s ∈ C.states, C.prob s := by
  have h1 := Z.uniform b
  have h2 : ∑ s ∈ C.states, C.prob s * φ (C.welfare lV s b) =
      ∑ s ∈ C.states, ((if Z.after s b then C.prob s else 0) * (φ w - φ g) + C.prob s * φ g) :=
    Finset.sum_congr rfl fun s _ => by
      rw [hV s b]
      split_ifs <;> ring
  rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter, h1]
  ring

theorem noWorse_of_recurs (Z : Hazard C) (hR : Recurs Z) {lV lP : C.Law} {g w z : ℝ} (hV : Leaky Z lV g w) (hP : Sure C lP z)
    (hwz : w < z) : ∃ N, NoWorseOutside C (W.upto N) lP lV := by
  have hlim : Tendsto (fun n => Z.q n * w + (1 - Z.q n) * g) atTop (𝓝 (1 * w + (1 - 1) * g)) :=
    (hR.mul_const w).add ((tendsto_const_nhds.sub hR).mul_const g)
  rw [show (1 : ℝ) * w + (1 - 1) * g = w by ring] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hwz)
  refine ⟨N, fun b hb φ hφ => ?_⟩
  have hn : N ≤ W.gen b := le_of_lt (not_le.1 fun h => hb (W.mem_upto.2 h))
  have hq := Z.q_mem (W.gen b)
  have hz : ∑ s ∈ C.states, C.prob s * φ (C.welfare lP s b) = φ z * ∑ s ∈ C.states, C.prob s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hP s b, mul_comm]
  rw [own_leaky Z hV, hz]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)
  have hc := hφ.2.2 (Set.mem_univ w) (Set.mem_univ g) hq.1 (sub_nonneg.2 hq.2) (by ring)
  simp only [smul_eq_mul] at hc
  exact hc.trans (hφ.1 (hN _ hn).le)

theorem prohibition_every (Z : Hazard C) (hR : Recurs Z) (hF : Contract.Continues C) {lV lP : C.Law} {g w z : ℝ} (hV : Leaky Z lV g w)
    (hP : Sure C lP z) (hwz : w < z) (hwg : w ≤ g) : Every C lP lV := by
  obtain ⟨N, hN⟩ := noWorse_of_recurs Z hR hV hP hwz
  exact every_of_superior (LongRun.prohibition_superior Z hR hF hV hP hwz hwg) hN

theorem repeal_every [Nonempty C.State] {lR lK : C.Law} {m F : ℝ} (hW : Representation.EveryLaterHuman W)
    (hR : Contract.Regressive C lR lK m) (hF : 0 < F) (hlater : ∀ s b, W.gen b ≠ 0 → C.welfare lR s b ≤ C.welfare lK s b)
    (hharm : ∀ s b, W.gen b ≠ 0 → W.kind b = .human → C.welfare lR s b + F ≤ C.welfare lK s b) : Every C lK lR :=
  every_of_superior (ConstPremises.unamendable_unbounded hW hR hF hlater hharm) (N := 0)
    (noWorse_of_le fun b hb s => hlater s b fun h => hb (W.mem_upto.2 h.le))

theorem sustaining_every {S₀ : Finset W.Being} {l lS : C.Law} {t : ℝ} (hS : ∀ b ∈ S₀, ∀ s, t ≤ C.welfare lS s b)
    (hneg : ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) < 0) (ho : NoWorseOutside C S₀ lS l) :
    Every C lS l := by
  have key : ∀ φ, Chooser φ → ∃ k, 0 ≤ k ∧ worth C S₀ φ l ≤ worth C S₀ φ lS +
      k * ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) := fun φ hφ => by
    obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ t
    refine ⟨k, hk0, ?_⟩
    unfold worth
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    have h1 : ∑ s ∈ C.states, C.prob s * φ (C.welfare l s b) ≤ ∑ s ∈ C.states, C.prob s * φ (C.welfare lS s b) +
        k * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have h2 := mul_le_mul_of_nonneg_left (hk (C.welfare l s b)) (C.prob_pos s).le
      have h3 := mul_le_mul_of_nonneg_left (hφ.1 (hS b hb s)) (C.prob_pos s).le
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 (C.chance_pos b).le
    nlinarith
  refine every_of_span (fun φ hφ => ?_) ⟨id, chooser_id, ?_⟩ ho
  · obtain ⟨k, hk0, hk⟩ := key φ hφ
    nlinarith
  · unfold worth
    have h1 : ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * id (C.welfare l s b) =
        ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) + ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by simp only [id]; ring
    have h2 : ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * t ≤ ∑ b ∈ S₀, C.chance b * ∑ s ∈ C.states, C.prob s * id (C.welfare lS s b) :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hS b hb s) (C.prob_pos s).le) (C.chance_pos b).le
    linarith

theorem sustaining_of_ends {N : ℕ} (hN : Ends W N) {l lS : C.Law} {t : ℝ} (hS : ∀ s b, t ≤ C.welfare lS s b)
    (hneg : ∑ b ∈ W.upto N, C.chance b * ∑ s ∈ C.states, C.prob s * (C.welfare l s b - t) < 0) : C.Superior lS l :=
  superior_of_every (sustaining_every (fun b _ s => hS s b) hneg fun b hb => absurd (W.mem_upto.2 (hN b)) hb)

open Classical in

noncomputable def genOf (W : World) (n : ℕ) : Finset W.Being := (W.upto n).filter fun b => W.gen b = n

open Classical in

noncomputable def gens (W : World) (G : Finset ℕ) : Finset W.Being := G.biUnion (genOf W)

theorem mem_genOf {n : ℕ} {b : W.Being} : b ∈ genOf W n ↔ W.gen b = n := by
  classical
  unfold genOf
  rw [Finset.mem_filter, W.mem_upto]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem mem_gens {G : Finset ℕ} {b : W.Being} : b ∈ gens W G ↔ W.gen b ∈ G := by
  classical
  unfold gens
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨n, hn, hb⟩ => by rwa [mem_genOf.1 hb], fun h => ⟨_, h, mem_genOf.2 rfl⟩⟩

theorem gens_range (T : ℕ) : gens W (range (T + 1)) = W.upto T := by
  ext b
  rw [mem_gens, W.mem_upto, Finset.mem_range]
  omega

theorem worth_gens (G : Finset ℕ) (φ : ℝ → ℝ) (l : C.Law) : worth C (gens W G) φ l = ∑ n ∈ G, worth C (genOf W n) φ l := by
  classical
  unfold worth gens
  exact Finset.sum_biUnion fun n _ m _ hne => Finset.disjoint_left.2 fun b h1 h2 => hne ((mem_genOf.1 h1).symm.trans (mem_genOf.1 h2))

def EveryOrder (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ G₀ : Finset ℕ, (∀ G, G₀ ⊆ G → ∀ φ, Chooser φ → worth C (gens W G) φ l' ≤ worth C (gens W G) φ l) ∧
    ∃ φ, Chooser φ ∧ ∀ G, G₀ ⊆ G → worth C (gens W G) φ l' < worth C (gens W G) φ l

theorem every_order_of_superior {l l' : C.Law} (h : C.Superior l l') {N : ℕ}
    (hN : ∀ n, N < n → ∀ φ, Chooser φ → worth C (genOf W n) φ l' ≤ worth C (genOf W n) φ l) : EveryOrder C l l' := by
  classical
  obtain ⟨hp, φ, hφ, hs⟩ := h
  obtain ⟨T, ⟨h1, h2⟩, hT⟩ := ((hp.and hs).and (eventually_ge_atTop N)).exists
  have key : ∀ ψ, Chooser ψ → ∀ G, range (T + 1) ⊆ G →
      worth C (W.upto T) ψ l - worth C (W.upto T) ψ l' ≤ worth C (gens W G) ψ l - worth C (gens W G) ψ l' := fun ψ hψ G hG => by
    rw [← gens_range T, worth_gens, worth_gens, worth_gens, worth_gens, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg hG fun n _ hn => sub_nonneg.2 (hN n ?_ ψ hψ)
    have h' : ¬ n < T + 1 := fun h => hn (Finset.mem_range.2 h)
    omega
  refine ⟨range (T + 1), fun G hG ψ hψ => ?_, φ, hφ, fun G hG => ?_⟩
  · have := h1 ψ hψ
    rw [value_eq_worth, value_eq_worth] at this
    linarith [key ψ hψ G hG]
  · rw [value_eq_worth, value_eq_worth] at h2
    linarith [key φ hφ G hG]

theorem superior_iff_every_date {l l' : C.Law} : C.Superior l l' ↔
    ∃ T₀, (∀ T, T₀ ≤ T → ∀ φ, Chooser φ → worth C (W.upto T) φ l' ≤ worth C (W.upto T) φ l) ∧
      ∃ φ, Chooser φ ∧ ∀ T, T₀ ≤ T → worth C (W.upto T) φ l' < worth C (W.upto T) φ l := by
  simp only [← value_eq_worth]
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.and hs)
    exact ⟨N, fun T hT => (hN T hT).1, φ, hφ, fun T hT => (hN T hT).2⟩
  · rintro ⟨N, h1, φ, hφ, h2⟩
    exact ⟨eventually_atTop.2 ⟨N, h1⟩, φ, hφ, eventually_atTop.2 ⟨N, h2⟩⟩

example : Every LongRun.Models.CR false true :=
  prohibition_every LongRun.Models.ZR (LongRun.Models.recurring_model 0).1 (LongRun.Models.recurring_model 0).2.2.2.2.1
    (lV := true) (lP := false) (g := 1) (w := 0) (z := 1 / 4) (fun _ _ => rfl) (fun _ _ => rfl) (by norm_num) (by norm_num)

example : ∃ T₀, (∀ T, T₀ ≤ T → ∀ φ, Chooser φ → worth LongRun.Models.CR (World.upto _ T) φ true ≤ worth LongRun.Models.CR (World.upto _ T) φ false) ∧
    ∃ φ, Chooser φ ∧ ∀ T, T₀ ≤ T → worth LongRun.Models.CR (World.upto _ T) φ true < worth LongRun.Models.CR (World.upto _ T) φ false :=
  superior_iff_every_date.1 (LongRun.Models.recurring_model 0).2.2.2.2.2.1

example : Every Representation.Models.contractD false true :=
  every_of_superior ConstPremises.Models.modelD (N := 0) (noWorse_of_le fun b hb s => by
    have h : ¬ Representation.Present Representation.Models.worldD b := fun h => hb (World.mem_upto _ |>.2 (le_of_eq h))
    rw [Representation.Models.twoGroupD.law, Representation.Models.twoGroupD.alt, ite_eq_right h, ite_eq_right h]
    norm_num)

noncomputable def tab (l : Fin 2) (_ : Fin 3) (b : Fin 5) : ℝ := if l = 0 then 5 else if b = 0 then 9 else 1

theorem small_ends : Ends Checks.TwoOffices.world 0 := fun _ => le_rfl

theorem tab_superior : (SmallTable.mk tab).Superior (0 : Fin 2) (1 : Fin 2) := by
  refine sustaining_of_ends small_ends (t := 5) (fun s b => le_of_eq ?_) ?_
  · show (5 : ℝ) = tab 0 s b
    simp [tab]
  · rw [Checks.TwoOffices.upto_eq 0]
    show ∑ b : Fin 5, (1 : ℝ) * ∑ s : Fin 3, 1 * (tab 1 s b - 5) < 0
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, tab]
    norm_num

example : EveryOrder (SmallTable.mk tab) (0 : Fin 2) (1 : Fin 2) :=
  every_order_of_superior tab_superior (N := 0) fun n hn φ _ => by
    have h : genOf Checks.TwoOffices.world n = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
      have h1 := mem_genOf.1 hb
      have h2 := small_ends b
      omega
    rw [h]
    simp [worth]

end Lex.BareLasting
