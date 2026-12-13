/-
Lex.SharesGain: a local, bounded transfers premise in place of the global, unbounded one.

Every chooser means every increasing concave `φ` (`Chooser`).

**Why.** The core's transfers premise `Contract.Transfers C G` asks that every feasible law, combined with every
budget-balanced scheme of welfare transfers within `G` (of any size), be a feasible law. With two or more members that
makes every member's feasible welfare unbounded above and below (`Transfers.exists_welfare_eq`). Two other premises of
the Codex bound welfare, so neither can hold beside it:
- the present environment as a given fact (`PresentEnv`, the premise of Article M14 and Const. Art. 126): a being of
  the present generation then has welfare at most `good b (regen e0) e0` under every law (`welfare_le_of_presentEnv`),
  so `Transfers` fails for every group holding such a being and one other (`not_transfers_of_presentEnv`);
- a non-sentient member (an AI that cannot suffer): its welfare is at least `good b 0 0` under every law
  (`welfare_ge_of_not_sentient`), so `Transfers` fails for every group holding it and one other
  (`not_transfers_of_not_sentient`; equivalently, `Transfers` makes every member of a larger group sentient,
  `Transfers.sentient`).

**The local premise.** `SharesGain C G l l'`: the gain of `l'` over `l` can be shared out within `G` so that every
member is at least as well off as under `l`, by one feasible law: `l'` with one budget-balanced scheme of transfers
within `G`, every being outside `G` as under `l'`. It speaks only of the two laws compared, and the transfers it uses
are bounded by them: each member ends between its welfare under `l` and that plus the group's gain
(`SharesGain.bounds`).
- It is what every "given transfers" rejection uses (`SharesGain.not_justified`, `SharesGain.not_justified_of_waste`),
  and every such rejection of the core is re-proved under it below, as a new theorem.
- Nothing proved under `Transfers` is lost: `Transfers` gives `SharesGain` for every feasible `l'` whose group total
  is at least `l`'s in every state (`Transfers.sharesGain`), as do the core's premise R (`Redistributable.sharesGain`)
  and premise TU (`TU.sharesGain`).
- It is satisfiable beside both premises that defeat `Transfers` (section `Model`): a world of three beings of the
  present generation on Earth, one of them a non-sentient AI, with the present environment fixed, in which every gain
  of the group's total can be shared (`model_sharesGains`), `Transfers` fails (`model_not_transfers`), the premise
  bites (`model_waste_not_justified`), and the justified laws are exactly the equal splits of the whole environment
  (`model_justified_iff`).
-/
import Lex.Axioms

open Finset

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

/-! ## The local premise -/

/-- **Premise: the gain can be shared** (local and bounded). The gain of `l'` over `l` can be shared out within the
group `G` so that every member of `G` is at least as well off as under `l`: some feasible law is `l'` with one scheme
of transfers among the members of `G` that sums to zero in every state, and under it every member of `G` has at least
its welfare under `l`, in every state. Beings outside `G` are as under `l'`. The transfers are bounded by the two laws
compared (`SharesGain.bounds`). It replaces the global transfers premise (`Transfers`) wherever a rejection uses one
transfer scheme for one pair of laws. -/
def SharesGain (C : Contract W) (G : Finset W.Being) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, ∃ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) ∧
    WithTransfers C G l'' l' τ ∧ ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b

/-- **The premise for every pair** (the bounded counterpart of `TU`): every gain of `G`'s total, from one feasible law
to another, can be shared so that every member is at least as well off as under the first. -/
def SharesGains (C : Contract W) (G : Finset W.Being) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, (∀ s, total C G l s ≤ total C G l' s) → SharesGain C G l l'

variable {G : Finset W.Being} {l l' l'' : C.Law}

/-- The sum over `G` of a law with transfers is the sum under the law plus the transfers. -/
theorem total_withTransfers {τ : C.State → W.Being → ℝ} (h : WithTransfers C G l'' l' τ) (s : C.State) :
    total C G l'' s = total C G l' s + ∑ b ∈ G, τ s b := by
  unfold total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b hb => by rw [h s b, ite_eq_left hb]

/-- **The premise without the transfers named.** The gain can be shared exactly when some feasible law gives every
being outside `G` its welfare under `l'`, gives `G` the same total as `l'` in every state, and gives every member of
`G` at least its welfare under `l`. -/
theorem sharesGain_iff : SharesGain C G l l' ↔ ∃ l'' ∈ C.feasible,
    (∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b) ∧ (∀ s, total C G l'' s = total C G l' s) ∧
    ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b := by
  classical
  constructor
  · rintro ⟨l'', hl'', τ, hτ, hw, hge⟩
    refine ⟨l'', hl'', fun s b hb => ?_, fun s => ?_, hge⟩
    · rw [hw s b, ite_eq_right hb, add_zero]
    · rw [total_withTransfers hw s, hτ s, add_zero]
  · rintro ⟨l'', hl'', hout, htot, hge⟩
    refine ⟨l'', hl'', fun s b => C.welfare l'' s b - C.welfare l' s b, fun s => ?_, fun s b => ?_, hge⟩
    · rw [Finset.sum_sub_distrib]
      have := htot s
      unfold total at this
      linarith
    · by_cases hb : b ∈ G
      · rw [ite_eq_left hb]; ring
      · rw [ite_eq_right hb, hout s b hb, add_zero]

/-- **The transfers are bounded by the two laws compared.** Under the sharing law every member of `G` has at least its
welfare under `l` and at most that plus the whole gain of `G`'s total; so the premise never asks for more welfare
than the two laws provide between them. -/
theorem SharesGain.bounds (h : SharesGain C G l l') : ∃ l'' ∈ C.feasible,
    (∀ s b, b ∉ G → C.welfare l'' s b = C.welfare l' s b) ∧
    ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l'' s b ∧
      C.welfare l'' s b ≤ C.welfare l s b + (total C G l' s - total C G l s) := by
  classical
  obtain ⟨l'', hl'', hout, htot, hge⟩ := sharesGain_iff.1 h
  refine ⟨l'', hl'', hout, fun s b hb => ⟨hge s b hb, ?_⟩⟩
  have hsplit : total C G l'' s - C.welfare l'' s b = ∑ c ∈ G.erase b, C.welfare l'' s c := by
    unfold total; rw [← Finset.add_sum_erase G _ hb]; ring
  have hsplit' : total C G l s - C.welfare l s b = ∑ c ∈ G.erase b, C.welfare l s c := by
    unfold total; rw [← Finset.add_sum_erase G _ hb]; ring
  have hrest : ∑ c ∈ G.erase b, C.welfare l s c ≤ ∑ c ∈ G.erase b, C.welfare l'' s c :=
    Finset.sum_le_sum fun c hc => hge s c (Finset.mem_of_mem_erase hc)
  have := htot s
  linarith

/-- Where the gain can be shared, `G`'s total under `l'` is at least its total under `l`, in every state. -/
theorem SharesGain.total_le (h : SharesGain C G l l') (s : C.State) : total C G l s ≤ total C G l' s := by
  obtain ⟨l'', -, -, htot, hge⟩ := sharesGain_iff.1 h
  rw [← htot s]
  exact Finset.sum_le_sum fun b hb => hge s b hb

/-! ## The rejection under the local premise -/

/-- **Sharing a gain is a Pareto improvement.** If the gain of `l'` over `l` can be shared within `G`, every being
outside `G` is no worse off under `l'`, and `G`'s total is higher under `l'` in some state, then some feasible law is
better than `l` for some being and worse for none. -/
theorem SharesGain.paretoBetter (h : SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hgt : ∃ s, total C G l s < total C G l' s) :
    ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l := by
  obtain ⟨l'', hl'', hout'', htot, hge⟩ := sharesGain_iff.1 h
  refine ⟨l'', hl'', fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · exact hge s b hb
    · rw [hout'' s b hb]; exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    rw [← htot s] at hs
    obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt hs
    exact ⟨s, b, hb⟩

/-- **The veil rejects a law whose group total a shareable gain beats (every chooser).** If the gain of `l'` over `l`
can be shared within `G` (`SharesGain`), no being outside `G` is worse off under `l'`, and `G`'s total is higher under
`l'` in some state, then `l` is not justified. This is the compensation principle with compensation of the stated
size feasible; it is the local form of the core's `not_justified_of_redistribution`, and supports every article whose
status reads "given transfers". -/
theorem SharesGain.not_justified (h : SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Justified l := fun hj =>
  hj.efficient (h.paretoBetter hout hgt)

/-- **Waste is rejected where its gain can be shared (every chooser).** The local form of `Waste.not_justified`: a
law that wastes against `l'` is not justified where the gain of `l'` over it can be shared within the group. -/
theorem SharesGain.not_justified_of_waste (hS : SharesGain C G l l') (h : Waste C G l l') : ¬ C.Justified l :=
  hS.not_justified h.out h.lt

/-! ## Bridges: the old premises give the new one -/

/-- **Premise R gives the local premise.** If every budget-balanced scheme of transfers within `G` can be added to
`l'` (the core's premise R, `Redistributable`), and `G`'s total under `l'` is at least its total under `l` in every
state, the gain can be shared: `l'` with each member given its welfare under `l` plus an equal share of the gain. -/
theorem Redistributable.sharesGain (hR : Redistributable C G l')
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  classical
  rcases G.eq_empty_or_nonempty with hG | hG
  · obtain ⟨l'', hl'', hw⟩ := hR (fun _ _ => 0) fun s => by simp
    exact ⟨l'', hl'', fun _ _ => 0, fun s => by simp, hw, fun s b hb => by simp [hG] at hb⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set τ : C.State → W.Being → ℝ := fun s b =>
    C.welfare l s b - C.welfare l' s b + (total C G l' s - total C G l s) / G.card with hτdef
  have hτ : ∀ s, ∑ b ∈ G, τ s b = 0 := by
    intro s
    simp only [hτdef]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne']
    simp only [total]
    ring
  obtain ⟨l'', hl'', hw⟩ := hR τ hτ
  refine ⟨l'', hl'', τ, hτ, hw, fun s b hb => ?_⟩
  rw [hw s b, ite_eq_left hb]
  simp only [hτdef]
  have : 0 ≤ (total C G l' s - total C G l s) / G.card := div_nonneg (sub_nonneg.2 (hge s)) hn.le
  linarith

/-- **The global transfers premise gives the local one** (nothing proved under `Transfers` is lost). Where
`Transfers C G` holds, `l'` is feasible, and `G`'s total under `l'` is at least its total under `l` in every state,
the gain of `l'` over `l` can be shared. -/
theorem Transfers.sharesGain (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' :=
  Redistributable.sharesGain (hT l' hl') hge

/-- The global transfers premise gives the local premise for every pair (`SharesGains`). -/
theorem Transfers.sharesGains (hT : Transfers C G) : SharesGains C G :=
  fun _ _ _ hl' hge => hT.sharesGain hl' hge

/-- **A compensating law gives the local premise.** If a feasible law gives each member of `G` its welfare under `l`
plus an equal share of what `l'` adds to `G`'s total, and each other being its welfare under `l'` (`Compensates`),
and the gain is nowhere negative, the gain can be shared. -/
theorem Compensates.sharesGain (hc : Compensates C G l'' l' l) (hl'' : l'' ∈ C.feasible)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : SharesGain C G l l' := by
  classical
  refine sharesGain_iff.2 ⟨l'', hl'', fun s b hb => by rw [hc s b, ite_eq_right hb], fun s => ?_, fun s b hb => ?_⟩
  · rcases G.eq_empty_or_nonempty with hG | hG
    · simp [total, hG]
    have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
    unfold total
    rw [Finset.sum_congr rfl fun b hb => by rw [hc s b, ite_eq_left hb], Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]
    unfold total
    ring
  · rw [hc s b, ite_eq_left hb]
    have : 0 ≤ (total C G l' s - total C G l s) / G.card := div_nonneg (sub_nonneg.2 (hge s)) (Nat.cast_nonneg _)
    linarith

/-- **Premise TU gives the local premise for every pair.** -/
theorem TU.sharesGains (hTU : TU C G) : SharesGains C G := by
  intro l hl l' hl' hge
  obtain ⟨l'', hl'', hc⟩ := hTU l hl l' hl' hge
  exact hc.sharesGain hl'' hge

/-- **No transfer is needed where no member loses.** If `l'` is feasible and every member of `G` is at least as well
off under `l'` as under `l`, the gain can be shared (by `l'` itself, with no transfers). -/
theorem sharesGain_of_le (hl' : l' ∈ C.feasible) (hle : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b) :
    SharesGain C G l l' :=
  ⟨l', hl', fun _ _ => 0, fun _ => by simp, fun s b => by simp, hle⟩

/-! ## The boundary: why the global premise had to go -/

/-- **The global premise makes welfare unbounded.** Under `Transfers C G`, for any two distinct members `a` and `c` of
`G`, any feasible law, any state and any number `M`, some feasible law gives `a` exactly `M` in that state. -/
theorem Transfers.exists_welfare_eq (hT : Transfers C G) {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G)
    (hac : a ≠ c) (hl : l ∈ C.feasible) (s₀ : C.State) (M : ℝ) : ∃ l'' ∈ C.feasible, C.welfare l'' s₀ a = M := by
  classical
  set d : C.State → ℝ := fun s => M - C.welfare l s a with hd
  obtain ⟨l'', hl'', hw⟩ := hT l hl (fun s b => (if b = a then d s else 0) - if b = c then d s else 0) (by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' G a, Finset.sum_ite_eq' G c, ite_eq_left ha, ite_eq_left hc, sub_self])
  refine ⟨l'', hl'', ?_⟩
  rw [hw s₀ a]
  simp [ha, hac, hd]

/-- **The present environment as a given fact bounds welfare.** Where Earth's environment in the present generation
is `e0` under every law and in every state (`PresentEnv`, the premise of Article M14), every being of the present
generation has welfare at most `good b (regen e0) e0` under every law and in every state: its share is at most what
its generation takes (E3), which is at most what regrows from `e0` (E2), and suffering is never negative (S1). -/
theorem welfare_le_of_presentEnv {e0 : ℝ} (hP : PresentEnv C e0) {b : W.Being} (hb : W.gen b = 0) (l : C.Law)
    (s : C.State) : C.welfare l s b ≤ C.good b (C.regen .earth e0) e0 := by
  have hpl : W.place b = .earth := W.earth_now b hb
  have hsh : C.share l s b ≤ C.use l s .earth 0 := by
    have := C.budget l s .earth 0 {b} (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact ⟨hpl, hb⟩)
    rwa [Finset.sum_singleton] at this
  have huse : C.use l s .earth 0 ≤ C.regen .earth e0 := by
    have h1 := C.env_step l s .earth 0
    have h2 := C.env_nonneg l s .earth 1
    rw [hP.present l s] at h1
    linarith
  have hw := C.welfare_eq l s b
  rw [hpl, hb, hP.present l s] at hw
  have hg : C.good b (C.share l s b) e0 ≤ C.good b (C.regen .earth e0) e0 :=
    C.good_mono_share b e0 (hsh.trans huse)
  linarith [C.suffering_nonneg l s b]

/-- **A non-sentient being's welfare is bounded below.** It never suffers (S1), and its share and its environment are
never negative (E2, E3), so its welfare is at least `good b 0 0` under every law and in every state. -/
theorem welfare_ge_of_not_sentient {b : W.Being} (hb : ¬ W.sentient b) (l : C.Law) (s : C.State) :
    C.good b 0 0 ≤ C.welfare l s b := by
  rw [C.welfare_eq l s b, C.suffering_sentient l s b hb, sub_zero]
  exact (C.good_mono_env b 0 (C.env_nonneg l s _ _)).trans (C.good_mono_share b _ (C.share_nonneg l s b))

/-- **The global transfers premise cannot hold beside a fixed present environment.** If Earth's present environment
is a given fact (`PresentEnv`), some law is feasible and there is a state, then `Transfers C G` fails for every group
`G` holding a being of the present generation and any other being. (The Codex cites both premises; read as world facts
at once they have no model. `SharesGain` has one: `model_presentEnv`, `model_sharesGains`.) -/
theorem not_transfers_of_presentEnv [Nonempty C.State] {e0 : ℝ} (hP : PresentEnv C e0) {a c : W.Being}
    (ha : a ∈ G) (hc : c ∈ G) (hac : a ≠ c) (hgen : W.gen a = 0) (hne : C.feasible.Nonempty) :
    ¬ Transfers C G := by
  intro hT
  obtain ⟨l, hl⟩ := hne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  obtain ⟨l'', -, hw⟩ := hT.exists_welfare_eq ha hc hac hl s (C.good a (C.regen .earth e0) e0 + 1)
  have := welfare_le_of_presentEnv hP hgen l'' s
  linarith

/-- **The global transfers premise cannot hold for a group with a non-sentient member and another being** (where some
law is feasible and there is a state): it would push the non-sentient member's welfare below `good b 0 0`. -/
theorem not_transfers_of_not_sentient [Nonempty C.State] {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G) (hac : a ≠ c)
    (hs : ¬ W.sentient a) (hne : C.feasible.Nonempty) : ¬ Transfers C G := by
  intro hT
  obtain ⟨l, hl⟩ := hne
  obtain ⟨s⟩ := ‹Nonempty C.State›
  obtain ⟨l'', -, hw⟩ := hT.exists_welfare_eq ha hc hac hl s (C.good a 0 0 - 1)
  have := welfare_ge_of_not_sentient (C := C) hs l'' s
  linarith

/-- **The global transfers premise makes every member of a larger group sentient** (where some law is feasible and
there is a state). Nothing in the premise's statement says so; the Codex places non-sentient AIs in groups it applies
it to. -/
theorem Transfers.sentient [Nonempty C.State] (hT : Transfers C G) {a c : W.Being} (ha : a ∈ G) (hc : c ∈ G)
    (hac : a ≠ c) (hne : C.feasible.Nonempty) : W.sentient a := by
  by_contra hs
  exact not_transfers_of_not_sentient ha hc hac hs hne hT


/-! ## The core's "given transfers" rejections, re-proved under the local premise

Each theorem below is the core theorem named in its docstring with the global premise `Transfers C G` and the
feasibility of the better law replaced by `SharesGain C G l l'` (which carries its own feasible law). Hypotheses the
local premise makes redundant (that the better law's total is nowhere lower) are dropped. -/

/-- **Waste is rejected where its gain can be shared (every chooser)**: `Waste.not_justified` under the local
premise. -/
theorem Waste.not_justified_of_sharesGain (h : Waste C G l l') (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste h

/-- **The veil keeps the larger surplus and shares it (every chooser)**: `Transfers.not_justified_of_surplus` under
the local premise. A law whose surplus is lower than another law's, which leaves nobody outside `G` better off, is not
justified where the gain of the other law over it can be shared within `G`. -/
theorem SharesGain.not_justified_of_surplus [Nonempty C.State] {k0 : C.State → ℝ} {x y : ℝ}
    (hS : SharesGain C G l l') (hx : Surplus C G k0 l x) (hy : Surplus C G k0 l' y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hxy : x < y) : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by rw [hx s, hy s]; linarith⟩

/-- **A lower total is rejected where the gain can be shared (every chooser)**: `Transfers.not_justified_of_total`
under the local premise. -/
theorem SharesGain.not_justified_of_total [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hS : SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) :
    ¬ C.Justified l :=
  hS.not_justified_of_surplus hl hl'' hout hxy

/-- **The veil picks the cheaper regime where the saving can be shared (every chooser)**: `costlier_not_justified`
under the local premise. If the group's total is `κ s - x` under `l` and `κ s - y` under `l'`, with `y < x`, nobody
outside `G` is worse off under `l'`, and the saving can be shared within `G`, `l` is not justified. -/
theorem SharesGain.costlier_not_justified [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (hS : SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s - x) (hlc : ∀ s, total C G l' s = κ s - y) (hxy : y < x) :
    ¬ C.Justified l :=
  hS.not_justified_of_total (x := -x) (y := -y) hout (fun s => by rw [hl s]; ring)
    (fun s => by rw [hlc s]; ring) (neg_lt_neg hxy)

/-- **The regime with the higher social cost is rejected where the saving can be shared (every chooser)**:
`SocialCost.not_justified` under the local premise. -/
theorem SocialCost.not_justified_of_sharesGain [Nonempty C.State] {κ : C.State → ℝ} {x y : ℝ}
    (h : SocialCost C G l l' κ x y) (hS : SharesGain C G l l') (hxy : y < x) : ¬ C.Justified l :=
  hS.costlier_not_justified h.out h.total_l h.total_l' hxy

/-- **A costlier law is rejected where the saving can be shared (every chooser)**: `Costlier.not_justified` under the
local premise. -/
theorem Costlier.not_justified_of_sharesGain {κ : C.State → ℝ} (h : Costlier C G l l' κ)
    (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste h.waste

/-- **The law that burns a cost is rejected where the saving can be shared (every chooser)**: `Burns.not_justified`
under the local premise. -/
theorem Burns.not_justified_of_sharesGain {L : C.State → ℝ} (h : Burns C G l l' L) (hS : SharesGain C G l l') :
    ¬ C.Justified l :=
  hS.not_justified_of_waste h.waste

/-- **The regime that loses less is kept where the gain can be shared (every chooser)**:
`Transfers.not_justified_of_loss` under the local premise. -/
theorem SharesGain.not_justified_of_loss [Nonempty C.State] {k0 : C.State → ℝ} {x L L' : ℝ}
    (hS : SharesGain C G l l') (hl : Surplus C G k0 l (x - L)) (hlS : Surplus C G k0 l' (x - L'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hLL : L' < L) : ¬ C.Justified l :=
  hS.not_justified_of_surplus hl hlS hout (by linarith)

/-- **The same with welfare per item (every chooser)**: `Transfers.not_justified_of_per_item` under the local
premise. -/
theorem SharesGain.not_justified_of_per_item [Nonempty C.State] {k0 : C.State → ℝ} {x n w w' : ℝ}
    (hS : SharesGain C G l l') (hl : Surplus C G k0 l (x + n * w)) (hlS : Surplus C G k0 l' (x + n * w'))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hn : 0 < n) (hw : w < w') : ¬ C.Justified l :=
  hS.not_justified_of_surplus hl hlS hout (by nlinarith)

open Selection in
/-- **A law that decides some case against its social value is rejected where the gain can be shared (every
chooser)**: `Selects.not_justified` under the local premise. -/
theorem Selects.not_justified_of_sharesGain {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ}
    {d : ι → Bool} [Nonempty C.State] (h : Selects C G I w v κ l d) (h' : Selects C G I w v κ l' (best v))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀) (hm : Mismatch v d i₀) (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste (h.waste h' hw hout hi hw₀ hm)

section Allocations

variable {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX goE ok : C.State → ι → Prop}

/-- **The rule that corrects another's errors is preferred where the gain can be shared (every chooser)**:
`Alloc.not_justified_of` under the local premise. -/
theorem Alloc.not_justified_of_corrects_sharesGain (hX : Alloc C G l I base v goX)
    (hE : Alloc C G l' I base v goE) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hXE : ∀ s, ∀ i ∈ I, goX s i → ¬ goE s i → v s i ≤ 0)
    (hEX : ∀ s, ∀ i ∈ I, goE s i → ¬ goX s i → 0 ≤ v s i)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ goE s i ∧ v s i < 0) ∨ (goE s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste (Alloc.waste_of hX hE hout hXE hEX herr)

/-- **Every rule that errs is rejected in favour of the efficient one where the gain can be shared (every chooser)**:
`Alloc.not_justified` under the local premise. -/
theorem Alloc.not_justified_of_sharesGain (hX : Alloc C G l I base v goX)
    (hE : Alloc C G l' I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ v s i < 0) ∨ (¬ goX s i ∧ 0 < v s i)) (hS : SharesGain C G l l') :
    ¬ C.Justified l :=
  hS.not_justified_of_waste (Alloc.waste hX hE hout herr)

/-- **A rule that errs against a sorting test is rejected where the gain can be shared (every chooser)**:
`Sorting.not_justified` under the local premise. -/
theorem Sorting.not_justified_of_sharesGain (hSo : Sorting v ok) (hX : Alloc C G l I base v goX)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, (goX s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ goX s i ∧ 0 < v s i))
    (hS : SharesGain C G l l') : ¬ C.Justified l :=
  hS.not_justified_of_waste (hSo.waste hX hE hout herr)

/-- **A rule that lets everything through is rejected where the gain can be shared (every chooser)**:
`Sorting.all_not_justified` under the local premise. -/
theorem Sorting.all_not_justified_of_sharesGain (hSo : Sorting v ok) (hX : Alloc C G l I base v fun _ _ => True)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ ok s i ∧ v s i < 0) (hS : SharesGain C G l l') : ¬ C.Justified l := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inl ⟨trivial, h1, h2⟩⟩ hS

/-- **A rule that stops everything is rejected where the gain can be shared (every chooser)**:
`Sorting.none_not_justified` under the local premise. -/
theorem Sorting.none_not_justified_of_sharesGain (hSo : Sorting v ok) (hX : Alloc C G l I base v fun _ _ => False)
    (hE : Alloc C G l' I base v ok) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) (hS : SharesGain C G l l') : ¬ C.Justified l := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr ⟨h1, not_false, h2⟩⟩ hS

end Allocations

section Pairs

variable [DecidableEq W.Being] {x y : W.Being}

/-- **A larger total for a pair rejects the smaller where the pair can share the gain (every chooser)**:
`not_justified_of_pairTotal` under the local premise. -/
theorem SharesGain.not_justified_of_pairTotal (hxy : x ≠ y) (hS : SharesGain C {x, y} l l')
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∃ s, C.welfare l s x + C.welfare l s y < C.welfare l' s x + C.welfare l' s y) : ¬ C.Justified l := by
  have ht : ∀ (k : C.Law) s, total C {x, y} k s = C.welfare k s x + C.welfare k s y :=
    fun k s => by unfold total; rw [Finset.sum_pair hxy]
  refine hS.not_justified (fun s b hb => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hrest s b hb.1 hb.2
  · obtain ⟨s, hs⟩ := hgt
    exact ⟨s, by rw [ht, ht]; exact hs⟩

/-- **The cheaper default is chosen where the parties can share the saving (every chooser)**: `JointCost.not_justified`
under the local premise. -/
theorem JointCost.not_justified_of_sharesGain {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c')
    (hxy : x ≠ y) (hS : SharesGain C {x, y} l l') (hlt : ∃ s, c' s < c s) : ¬ C.Justified l := by
  refine hS.not_justified_of_pairTotal hxy h.rest ?_
  obtain ⟨s, hs⟩ := hlt
  exact ⟨s, by rw [h.pair, h.pair']; linarith⟩

end Pairs


/-! ## A sure total: the local premise in its insurance form

The core's `not_justified_of_sure` (a sure group total beats a risky one with a lower mean) uses the global premise
for a different scheme: each member is paid, for sure, its mean welfare under the risky law plus an equal share of the
gain. Its local form is `SharesSure`. -/

/-- **Premise: the gain can be shared as a sure payment** (local and bounded). Some feasible law is `l'` with one
budget-balanced scheme of transfers within `G` under which every member of `G` gets a sure welfare (the same in every
state) whose mean is at least its mean welfare under `l`. Beings outside `G` are as under `l'`. -/
def SharesSure (C : Contract W) (G : Finset W.Being) (l l' : C.Law) : Prop :=
  ∃ l'' ∈ C.feasible, ∃ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) ∧
    WithTransfers C G l'' l' τ ∧ ∃ c : W.Being → ℝ, ∀ b ∈ G, (∀ s, C.welfare l'' s b = c b) ∧
      ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b

/-- **A sure total beats a risky one with a lower mean, where the gain can be shared as a sure payment (every
chooser)**: the core's `not_justified_of_sure` under the local premise. If `l'` gives `G` the same total `τ0` in every
state, every being outside `G` at least what `l` gives it, and the mean of `G`'s total under `l` is below `τ0`, then
`l` is not justified. -/
theorem SharesSure.not_justified {τ0 : ℝ} (h : SharesSure C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hsure : ∀ s, total C G l' s = τ0)
    (hmean : ∑ s ∈ C.states, C.prob s * total C G l s < mass C * τ0) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', τ, hτ, hw, c, hc⟩ := h
  have hst : C.states.Nonempty := by
    rcases C.states.eq_empty_or_nonempty with he | hne
    · exfalso; simp [he, mass] at hmean
    · exact hne
  obtain ⟨s0, -⟩ := hst
  have htot : τ0 = ∑ b ∈ G, c b := by
    rw [← hsure s0, ← add_zero (total C G l' s0), ← hτ s0, ← total_withTransfers hw s0]
    exact Finset.sum_congr rfl fun b hb => (hc b hb).1 s0
  have hswap : ∑ s ∈ C.states, C.prob s * total C G l s =
      ∑ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hlt : ∑ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b < ∑ b ∈ G, mass C * c b := by
    rw [← hswap, ← Finset.mul_sum, ← htot]; exact hmean
  obtain ⟨b0, hb0, hlt0⟩ := Finset.exists_lt_of_sum_lt hlt
  have hO : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b, ite_eq_right hb, add_zero]; exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · exact expect_le_of_floor (x := c b) (fun s => ((hc b hb).1 s).ge) (hc b hb).2 hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO s b hb)) (C.prob_pos s).le
  have hstrict : C.expect id l b0 < C.expect id l'' b0 := by
    have e1 : C.expect id l'' b0 = mass C * c b0 := by
      show ∑ s ∈ C.states, C.prob s * id (C.welfare l'' s b0) = mass C * c b0
      rw [mass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by simp only [id, (hc b0 hb0).1 s]
    rw [e1]
    exact hlt0
  exact not_justified_of_superior hl'' (superior_of_expect' hle chooser_id hstrict)

/-- **Premise R gives the sure form of the local premise** (nothing proved under the global premise is lost). If every
budget-balanced scheme of transfers within `G` can be added to `l'`, `l'` gives `G` the sure total `τ0`, and the mean
of `G`'s total under `l` is at most `τ0`, then the gain can be shared as a sure payment: each member gets its mean
under `l` plus an equal share of the gain. -/
theorem Redistributable.sharesSure [Nonempty C.State] {τ0 : ℝ} (hR : Redistributable C G l')
    (hsure : ∀ s, total C G l' s = τ0) (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ0) :
    SharesSure C G l l' := by
  classical
  rcases G.eq_empty_or_nonempty with hG | hG
  · obtain ⟨l'', hl'', hw⟩ := hR (fun _ _ => 0) fun s => by simp
    exact ⟨l'', hl'', fun _ _ => 0, fun s => by simp, hw, fun _ => 0, fun b hb => by simp [hG] at hb⟩
  have hP : 0 < mass C := by
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩
  have hn : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  set M : W.Being → ℝ := fun b => (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C with hM
  have hMm : ∀ b, M b * mass C = ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b =>
    div_mul_cancel₀ _ hP.ne'
  have hsumM : (∑ b ∈ G, M b) * mass C = ∑ s ∈ C.states, C.prob s * total C G l s := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun b _ => hMm b, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [total, Finset.mul_sum]
  have hA : ∑ b ∈ G, M b ≤ τ0 := by
    have : (∑ b ∈ G, M b) * mass C ≤ τ0 * mass C := by rw [hsumM]; linarith
    exact le_of_mul_le_mul_right this hP
  set δ : ℝ := (τ0 - ∑ b ∈ G, M b) / G.card with hδ
  have hδnn : 0 ≤ δ := div_nonneg (by linarith) hn.le
  have hcardδ : (G.card : ℝ) * δ = τ0 - ∑ b ∈ G, M b := by rw [hδ]; field_simp
  have hτ : ∀ s, ∑ b ∈ G, (M b + δ - C.welfare l' s b) = 0 := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardδ]
    have := hsure s
    simp only [total] at this
    rw [this]
    ring
  obtain ⟨l'', hl'', hw⟩ := hR _ hτ
  refine ⟨l'', hl'', _, hτ, hw, fun b => M b + δ, fun b hb => ⟨fun s => ?_, ?_⟩⟩
  · rw [hw s b, ite_eq_left hb]; ring
  · rw [← hMm b]; nlinarith

/-- **The global transfers premise gives the sure form of the local one.** -/
theorem Transfers.sharesSure [Nonempty C.State] {τ0 : ℝ} (hT : Transfers C G) (hl' : l' ∈ C.feasible)
    (hsure : ∀ s, total C G l' s = τ0) (hmean : ∑ s ∈ C.states, C.prob s * total C G l s ≤ mass C * τ0) :
    SharesSure C G l l' :=
  Redistributable.sharesSure (hT l' hl') hsure hmean

/-- **A risk that can be insured away is rejected where the group can pay its members for sure (every chooser
weakly, the cautious chooser strictly)**: the core's `not_justified_of_insurable` under the local premise. If the gain
of `l'` over `l` can be shared as a sure payment within `G` (`SharesSure`, which also holds where the means are
equal), no being outside `G` is worse off under `l'`, and some member's welfare under `l` varies with the state, then
`l` is not justified. -/
theorem SharesSure.not_justified_of_risk (h : SharesSure C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l := by
  obtain ⟨l'', hl'', τ, -, hw, c, hc⟩ := h
  have hO : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l'' s b := fun s b hb => by
    rw [hw s b, ite_eq_right hb, add_zero]; exact hout s b hb
  have hle : ∀ φ, Chooser φ → ∀ b, C.expect φ l b ≤ C.expect φ l'' b := by
    intro φ hφ b
    by_cases hb : b ∈ G
    · exact expect_le_of_floor (x := c b) (fun s => ((hc b hb).1 s).ge) (hc b hb).2 hφ
    · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (hO s b hb)) (C.prob_pos s).le
  have hbelow : ∃ s, C.welfare l s b₀ < c b₀ := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hz : ∑ s ∈ C.states, C.prob s * (C.welfare l s b₀ - c b₀) ≤ 0 := by
      have e : ∀ s ∈ C.states, C.prob s * (C.welfare l s b₀ - c b₀) =
          C.prob s * C.welfare l s b₀ - C.prob s * c b₀ := fun s _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have := (hc b₀ hb₀).2
      rw [mass] at this
      linarith
    have hnn : ∀ s ∈ C.states, 0 ≤ C.prob s * (C.welfare l s b₀ - c b₀) := fun s _ =>
      mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hno s))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hz (Finset.sum_nonneg hnn))
    have q : ∀ s, C.welfare l s b₀ = c b₀ := fun s => by
      rcases mul_eq_zero.1 (hall s (C.mem_states s)) with h | h
      · exact absurd h (C.prob_pos s).ne'
      · linarith
    exact hrisk ((q s₁).trans (q s₂).symm)
  obtain ⟨s₀, hs₀⟩ := hbelow
  have hstrict : C.expect (fun z => min z (c b₀)) l b₀ < C.expect (fun z => min z (c b₀)) l'' b₀ := by
    unfold expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · rw [(hc b₀ hb₀).1 s]; simp only [min_self]; exact min_le_right _ _
    · rw [(hc b₀ hb₀).1 s₀]; simp only [min_self, min_eq_left hs₀.le]; exact hs₀
  exact not_justified_of_superior hl'' (superior_of_expect' hle (chooser_min _) hstrict)

/-- **A sure cost below a risky cost's mean is chosen where the saving can be paid for sure (every chooser)**:
`JointCost.not_justified_of_mean` under the local premise. -/
theorem JointCost.not_justified_of_mean_sharesSure [DecidableEq W.Being] {x y : W.Being} {κ c c' : C.State → ℝ}
    (h : JointCost C x y l l' κ c c') (hxy : x ≠ y) (hS : SharesSure C {x, y} l l') {k f : ℝ} (hk : ∀ s, κ s = k)
    (hsure : ∀ s, c' s = f) (hmean : mass C * f < ∑ s ∈ C.states, C.prob s * c s) : ¬ C.Justified l := by
  have ht : ∀ (m : C.Law) s, total C {x, y} m s = C.welfare m s x + C.welfare m s y :=
    fun m s => by unfold Contract.total; rw [Finset.sum_pair hxy]
  refine hS.not_justified (τ0 := k - f) (fun s b hb => ?_) (fun s => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  · rw [ht, h.pair', hk, hsure]
  · have e : ∑ s ∈ C.states, C.prob s * total C {x, y} l s =
        mass C * k - ∑ s ∈ C.states, C.prob s * c s := by
      rw [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [ht, h.pair, hk]; ring
    rw [e, mul_sub]
    linarith

end Contract

end Lex

/-! ## Model: the local premise beside a fixed present environment and a non-sentient member

Three beings of the present generation on Earth: two individuals (0 and 2) and an AI (1) that cannot suffer. A law is
a division, in each of three states, of the resource the present environment offers (3 units, the environment being
3 under every law) among the three; welfare is the share. Every axiom of `Lex.Axioms` holds. -/

namespace Lex.SharesGainModel

open Finset Contract

/-- The kinds: an individual, an AI, an individual. -/
def kindM : Fin 3 → Kind := ![.human, .ai, .human]

/-- The substrates: a body, cyberspace, a body. -/
def substrateM : Fin 3 → Substrate := ![.body, .cyber, .body]

/-- The model's world: three beings of the present generation on Earth, each a lineage of one, all actors and parties;
the AI (being 1) is not sentient. -/
abbrev world : World where
  Being := Fin 3
  Entity := Empty
  kind := kindM
  substrate := substrateM
  place _ := .earth
  gen _ := 0
  sentient b := b ≠ 1
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 3
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindM, substrateM, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient := fun b hb => by fin_cases b <;> simp_all [kindM]
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

/-- The laws: in each state (first index) a division among the beings (second index) of at most the 3 units the
present environment offers, no share negative. -/
abbrev Division := {x : Fin 3 → Fin 3 → ℝ // (∀ s b, 0 ≤ x s b) ∧ ∀ s, ∑ b, x s b ≤ 3}

/-- **The model.** Three equally likely states, in each of which the being of the same index is bad (G1, G2); every
actor self-interested with one action (I1, I2); welfare is the share; no being suffers; the environment is 3 in the
present generation under every law and what is left after the present generation's take thereafter. -/
noncomputable abbrev contract : Contract world where
  Law := Division
  feasible := Set.univ
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := s = b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s, rfl⟩
  some_good s := ⟨s + 1, trivial, by show ¬ (s = s + 1); fin_cases s <;> decide⟩
  bad_possible b _ := ⟨⟨b, rfl⟩, ⟨b + 1, by show ¬ (b + 1 = b); fin_cases b <;> decide⟩⟩
  bad_chance_eq b b' _ _ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_three]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    have h : (world.finite_lineage L).toFinset = {L} := by
      ext x
      simp
    rw [h, Finset.sum_singleton]
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp_all [kindM]
  welfare l s b := l.1 s b
  suffering _ _ _ := 0
  share l s b := l.1 s b
  good _ x _ := x
  env l s _ n := if n = 0 then 3 else 3 - ∑ b, l.1 s b
  use l s _ n := if n = 0 then ∑ b, l.1 s b else 0
  regen _ x := x
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ _ := rfl
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (sub_zero _).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ := monotone_const
  use_nonneg l s _ n := by
    split_ifs
    · exact Finset.sum_nonneg fun b _ => l.2.1 s b
    · exact le_rfl
  env_nonneg l s _ n := by
    split_ifs
    · norm_num
    · linarith [l.2.2 s]
  env_step l s _ n := by cases n <;> simp
  regen_mono _ _ _ h := h
  share_nonneg l s b := l.2.1 s b
  budget l s p n g hg := by
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun b _ _ => l.2.1 s b
    · rw [Finset.sum_eq_zero fun b hb => absurd (hg b hb).2.symm hn]
      simp [hn]
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := l.1 s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act l s b := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by
    have h : (0 : ℝ) < ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) := by norm_num
    simp only [Finset.filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ h := h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- **The present environment is a given fact** (`PresentEnv`, Article M14's premise): 3 under every law. -/
theorem model_presentEnv : PresentEnv contract 3 := ⟨fun _ _ => by simp⟩

/-- The AI of the model cannot suffer. -/
theorem model_not_sentient : ¬ world.sentient 1 := fun h => h rfl

/-- **The local premise holds for every pair of laws** in the model, for the group of all three beings: a gain of the
total can always be shared out equally, since the shared division still divides at most 3. -/
theorem model_sharesGains : SharesGains contract Finset.univ := by
  intro l _ l' _ hge
  set g : Fin 3 → ℝ := fun s => (total contract univ l' s - total contract univ l s) / 3 with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => div_nonneg (sub_nonneg.2 (hge s)) (by norm_num)
  have htot : ∀ (m : contract.Law) s, total contract univ m s = ∑ b, m.1 s b := fun _ _ => rfl
  let l'' : contract.Law := ⟨fun s b => l.1 s b + g s, fun s b => add_nonneg (l.2.1 s b) (hg0 s), fun s => by
    have h1 := l'.2.2 s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [hg, htot]
    push_cast
    linarith⟩
  refine sharesGain_iff.2 ⟨l'', Set.mem_univ _, fun s b hb => absurd (Finset.mem_univ b) hb, fun s => ?_,
    fun s b _ => ?_⟩
  · show ∑ b, (l.1 s b + g s) = total contract univ l' s
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [hg, htot]
    push_cast
    ring
  · show l.1 s b ≤ l.1 s b + g s
    linarith [hg0 s]

/-- **The global transfers premise fails in the model** for the group of all three, because the present environment is
fixed (`not_transfers_of_presentEnv`). -/
theorem model_not_transfers : ¬ Transfers contract Finset.univ :=
  not_transfers_of_presentEnv model_presentEnv (a := (0 : Fin 3)) (c := 1) (mem_univ _) (mem_univ _)
    (by decide) rfl ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp⟩, Set.mem_univ _⟩

/-- **It fails a second time**, because the AI cannot suffer (`not_transfers_of_not_sentient`): either premise alone
defeats it, while the local premise holds beside both (`model_sharesGains`). -/
theorem model_not_transfers_of_ai : ¬ Transfers contract Finset.univ :=
  not_transfers_of_not_sentient (a := (1 : Fin 3)) (c := 0) (mem_univ _) (mem_univ _) (by decide)
    model_not_sentient ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => by simp⟩, Set.mem_univ _⟩

/-- The division `(1, 1, 1/2)` in every state: it leaves half a unit unused. -/
noncomputable def lWaste : contract.Law :=
  ⟨fun _ => ![1, 1, 1 / 2], fun _ b => by fin_cases b <;> norm_num, fun _ => by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- The division `(3, 0, 0)` in every state: everything to the first individual. -/
noncomputable def lAll : contract.Law :=
  ⟨fun _ => ![3, 0, 0], fun _ b => by fin_cases b <;> norm_num, fun _ => by simp [Fin.sum_univ_three]⟩

/-- **The local premise bites in the model.** The wasteful division `(1, 1, 1/2)` is not justified: `(3, 0, 0)` gives
the group a larger total, and its gain can be shared (`model_sharesGains`), though `(3, 0, 0)` itself is worse for two
of the three beings. -/
theorem model_waste_not_justified : ¬ contract.Justified lWaste := by
  have htot : ∀ s, total contract univ lWaste s < total contract univ lAll s := fun s => by
    show ∑ b, lWaste.1 s b < ∑ b, lAll.1 s b
    simp [lWaste, lAll, Fin.sum_univ_three]; norm_num
  exact (model_sharesGains lWaste (Set.mem_univ _) lAll (Set.mem_univ _) fun s => (htot s).le).not_justified
    (fun s b hb => absurd (mem_univ b) hb) ⟨0, htot 0⟩

/-- The equal division `(1, 1, 1)` in every state. -/
noncomputable def lEqual : contract.Law :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

/-- The veil's value in the model: the sum over states and beings. -/
theorem model_value (T : ℕ) (φ : ℝ → ℝ) (l : contract.Law) :
    contract.value T φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (l.1 s b) := by
  have hU : world.upto T = Finset.univ := Finset.eq_univ_of_forall fun _ => (World.mem_upto world).2 (Nat.zero_le T)
  simp only [Contract.value, hU]
  simp

/-- Every chooser values the equal division at least as much as any division. -/
theorem model_value_le_equal {φ : ℝ → ℝ} (hφ : Chooser φ) (T : ℕ) (l : contract.Law) :
    contract.value T φ l ≤ contract.value T φ lEqual := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ 1
  rw [model_value, model_value]
  refine Finset.sum_le_sum fun s _ => ?_
  have h3 := l.2.2 s
  simp only [Fin.sum_univ_three] at h3 ⊢
  have e0 := hk (l.1 s 0)
  have e1 := hk (l.1 s 1)
  have e2 := hk (l.1 s 2)
  have : k * (l.1 s 0 - 1) + k * (l.1 s 1 - 1) + k * (l.1 s 2 - 1) ≤ 0 := by nlinarith
  show φ (l.1 s 0) + φ (l.1 s 1) + φ (l.1 s 2) ≤ φ 1 + φ 1 + φ 1
  linarith

/-- **The justified laws of the model are exactly the equal divisions of the whole environment** (every chooser).
Under the local premise the veil rejects every division that leaves something unused (it can be shared); among the
divisions that use it all, every chooser prefers the equal one, and the cautious chooser `min(·, 1)` strictly. So a
law is justified if and only if it gives every being one unit in every state. -/
theorem model_justified_iff (l : contract.Law) : contract.Justified l ↔ ∀ s b, l.1 s b = 1 := by
  constructor
  · intro hj
    by_contra hne
    obtain ⟨s0, b0, hb0⟩ : ∃ s b, l.1 s b ≠ 1 := by simpa [not_forall] using hne
    have hlt : ∑ b, min (l.1 s0 b) 1 < 3 := by
      by_contra hge
      replace hge := not_lt.1 hge
      have h3 := l.2.2 s0
      simp only [Fin.sum_univ_three] at hge h3
      have m0 := min_le_left (l.1 s0 0) 1
      have m1 := min_le_left (l.1 s0 1) 1
      have m2 := min_le_left (l.1 s0 2) 1
      have n0 := min_le_right (l.1 s0 0) 1
      have n1 := min_le_right (l.1 s0 1) 1
      have n2 := min_le_right (l.1 s0 2) 1
      have : l.1 s0 b0 = 1 := by fin_cases b0 <;> simp <;> linarith
      exact hb0 this
    refine hj.2 lEqual (Set.mem_univ _) ⟨fun φ hφ => Filter.Eventually.of_forall fun T =>
      model_value_le_equal hφ T l, _, chooser_min 1, Filter.Eventually.of_forall fun T => ?_⟩
    rw [model_value, model_value]
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
    · exact Finset.sum_le_sum fun b _ => by simp [lEqual]
    · simpa [lEqual] using hlt
  · intro h
    have hl : l = lEqual := Subtype.ext (funext fun s => funext fun b => h s b)
    subst hl
    refine ⟨Set.mem_univ _, fun l' _ ⟨_, φ, hφ, hev⟩ => ?_⟩
    obtain ⟨T, hT⟩ := hev.exists
    exact absurd (model_value_le_equal hφ T l') (not_le.2 hT)

end Lex.SharesGainModel

