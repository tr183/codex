/-
Copyright (c) 2026 the author of the Codex Veli. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lex.Suffering
import Lex.VeilRanked

/-!
# Open choices put to the test

The Codex lists points its derivation leaves open. This module tests fifteen of them.

1. A split is not the end: where the choosers split, both laws are justified, and the order of decision (Const.
   Art. 63) goes on. Step 1 compares the gravest suffering each law causes that the other would spare; on a tie, step 2
   chooses the freer law wherever the utilitarian weakly prefers it (`two_steps`, `weighing_fails`). Both branches occur
   in a world meeting every axiom (`Confinement.cascade_confines`, `Confinement.cascade_fines`).
2. The core's step 1 is silenced by any being that suffers greatly under every law (`bystander_silences`).
   `ProtectsAffected` counts only beings the law in question spares, as Const. Art. 21(2) says ("to spare others").
3. Several exposed beings (`confinement_many`), the threshold of proof under doubt (`threshold_iff`), the choice among
   several clearing houses (`houses_prefer`), the exposure cap (`cap_iff`), a hearing on request (`request_prefers`),
   standing before there is any welfare (`standing_idle`), claims that are not liberties (`no_lift_of_incompatible`),
   and a period set in ignorance (`default_period`).
-/

namespace Lex
namespace ChoicesSettled

open Contract Filter VeilRanked

/-! ## 1. Step 1, counting only those the law spares -/

section Steps

variable {W : World} {C : Contract W}

/-- **Protection from suffering, the affected form.** As `Contract.ProtectsExAnte`, but the being whose equal suffering
excuses the law must be one the law spares: it would suffer more under the other law. -/
def ProtectsAffected (C : Contract W) (l : C.Law) : Prop :=
  ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨
      ∃ b', expSuffering C l b' < expSuffering C l' b' ∧ expSuffering C l b ≤ expSuffering C l' b'

/-- The affected form implies the core's. -/
theorem ProtectsAffected.exAnte {l : C.Law} (h : ProtectsAffected C l) : ProtectsExAnte C l :=
  fun s b l' hl' hlt => (h s b l' hl' hlt).imp_right fun h => h.imp_right fun ⟨b', _, hb'⟩ => ⟨b', hb'⟩

/-- **A bystander silences the core's test.** If one being `z` suffers, under every feasible law, at least as much as
anyone suffers under `l`, then `l` passes `ProtectsExAnte`, whatever it does to anyone else. -/
theorem bystander_silences {l : C.Law} {z : W.Being}
    (h : ∀ l' ∈ C.feasible, ∀ b, expSuffering C l b ≤ expSuffering C l' z) : ProtectsExAnte C l :=
  fun _ b l' hl' _ => Or.inr (Or.inr ⟨z, h l' hl' b⟩)

/-- A law fails the affected test if it makes `x` suffer, without consent and against its good, more than the other law
makes anyone suffer whom the first would spare. -/
theorem affected_fails {l l' : C.Law} (hf : l' ∈ C.feasible) {s : C.State} {x : W.Being}
    (hs : C.suffering l' s x < C.suffering l s x) (hc : ¬ C.consents l s x)
    (hw : C.expWelfare l x < C.expWelfare l' x)
    (hall : ∀ y, expSuffering C l y < expSuffering C l' y → expSuffering C l' y < expSuffering C l x) :
    ¬ ProtectsAffected C l := by
  intro h
  rcases h s x l' hf hs with h | h | ⟨y, h1, h2⟩
  · exact hc h
  · linarith
  · linarith [hall y h1]

/-- Between two laws, a law passes the affected test if whoever it makes suffer more is matched by a being it spares at
least as much. -/
theorem affected_passes {l l' : C.Law} (hf : ∀ k ∈ C.feasible, k = l ∨ k = l')
    (h : ∀ s x, C.suffering l' s x < C.suffering l s x →
      ∃ y, expSuffering C l y < expSuffering C l' y ∧ expSuffering C l x ≤ expSuffering C l' y) :
    ProtectsAffected C l := by
  intro s b k hk hlt
  rcases hf k hk with rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · exact Or.inr (Or.inr (h s b hlt))

/-- **A curtailment the utilitarian would lift fails the freedom step.** -/
theorem weighing_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {lK lF : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lK b x) (hl : lift lK b x = lF)
    (hf : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) :
    ¬ WeighedFreedomStrict C compt lift lK := by
  intro h
  have h1 := h b x hx (hl ▸ hf)
  rw [hl] at h1
  obtain ⟨T, h1, h2⟩ := (h1.and hu).exists
  have h3 : C.value T id lF ≤ valueP C T id (judged C compt lK lF b) := by
    unfold Contract.value valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.prob_pos s).le (C.chance_pos c).le)
    simp only [id, judged]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  linarith

/-- **Two surviving laws, two steps.** Let only `lK` (which curtails) and `lF` (which frees) be left, and let `lK` fail
the freedom step `Q` and `lF` pass it. If `lK` passes the suffering test `P` and `lF` fails it, the two steps leave
exactly `lK`; in every other case they leave exactly `lF`. -/
theorem two_steps {S : Set C.Law} {lK lF : C.Law} (hS : S = {lK, lF}) (P Q : C.Law → Prop) (hQK : ¬ Q lK)
    (hQF : Q lF) :
    (P lK ∧ ¬ P lF → filterOr C (filterOr C S P) Q = {lK}) ∧
      (¬ (P lK ∧ ¬ P lF) → filterOr C (filterOr C S P) Q = {lF}) := by
  subst hS
  constructor
  · rintro ⟨hK, hF⟩
    have e : filterOr C {lK, lF} P = {lK} := by
      ext l
      simp only [filterOr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h | h⟩
        · rfl
        · rfl
        · exact absurd h hF
        · exact absurd hK (h lK (Or.inl rfl))
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl hK⟩
    rw [e]
    ext l
    simp only [filterOr, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inr fun l' hl' => by rw [hl']; exact hQK⟩⟩
  · intro hn
    have hF : lF ∈ filterOr C {lK, lF} P := by
      by_cases h : P lF
      · exact ⟨Or.inr rfl, Or.inl h⟩
      · refine ⟨Or.inr rfl, Or.inr fun l' hl' hP => ?_⟩
        rcases hl' with rfl | hl'
        · exact hn ⟨hP, h⟩
        · rw [Set.mem_singleton_iff] at hl'
          exact h (hl' ▸ hP)
    ext l
    constructor
    · rintro ⟨hl, h⟩
      rcases h with h | h
      · rcases hl.1 with rfl | hl'
        · exact absurd h hQK
        · exact hl'
      · exact absurd hQF (h lF hF)
    · intro hl
      rw [Set.mem_singleton_iff] at hl
      subst hl
      exact ⟨hF, Or.inl hQF⟩

/-- If steps 1 and 2 leave one law, the whole cascade leaves exactly that law. -/
theorem cascade_of_two_steps {I : Institutions C} {t : ℝ} {l : C.Law}
    (h : stepFreedom C I {l | C.Justified l} = {l}) : C.Cascade I t = {l} := by
  have hs : C.Cascade I t ⊆ {l} := h ▸ stepFloor_subset_freedom I t _
  have hj : C.Justified l := by
    have : l ∈ stepFreedom C I {l | C.Justified l} := h ▸ rfl
    exact filterOr_subset _ _ (filterOr_subset _ _ this)
  obtain ⟨k, hk⟩ := stepFloor_nonempty (C := C) I t (S := {l | C.Justified l}) ⟨l, hj⟩
  exact Set.eq_singleton_iff_unique_mem.2 ⟨(show k = l from hs hk) ▸ hk, fun k hk => hs hk⟩

/-- **A claim against another's liberty is not a liberty.** If no law leaves `b` free to have `x` and `c` free to have
`y` together, while some law leaves `c` free to have `y`, then nothing can lift the curtailment of `x` with every other
liberty kept: no lift exists. -/
theorem no_lift_of_incompatible {b c : W.Being} {x y : W.Liberty} (hinc : ∀ l, ¬ (C.free l b x ∧ C.free l c y))
    {l : C.Law} (hy : C.free l c y) (lift : C.Law → W.Being → W.Liberty → C.Law) : ¬ IsLift C lift :=
  fun h => hinc (lift l b x) ⟨h.frees l b x, h.keeps l b x c y hy⟩

end Steps

/-! ## 2. Both branches occur: confinement against fines in a world meeting every axiom -/

namespace Confinement

open Suffering

/-- Two individuals: the refuser `0` and the exposed person `1`, each with 10. Under confinement (`true`) the refuser
loses 3 in both states, of which `a` is suffering. Under fines only (`false`) the exposed person is infected in one of
the two states and suffers 4. Here `π H = 2 < L = 3 < H = 4`: the choosers split. -/
noncomputable abbrev spec (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3) : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = true ∧ x = 0 then 7 + a else 10
  suffering l s x := if l = true then (if x = 0 then a else 0) else if s = 0 ∧ x = 1 then 4 else 0
  animalChance := 1 / 2
  cap := 20
  goods_nonneg _ _ _ := by split_ifs <;> linarith
  suffering_nonneg _ _ _ := by split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]; linarith

variable (a : ℝ) (h0 : 0 ≤ a) (h3 : a ≤ 3)

/-- The society of `spec`, in which confinement takes the one liberty from everyone and fines leave it. -/
noncomputable abbrev soc : Contract (world (spec a h0 h3).kind) :=
  { contract (spec a h0 h3) with free := fun l _ _ => l = false }

/-- Its institutions; lifting the confinement gives the law of fines. -/
noncomputable def inst : Institutions (soc a h0 h3) where
  lift _ _ _ := false
  isLift := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  competent _ _ := True
  holder _ := .inl 0
  holder_actor _ := by simp [kindX]
  move l _ _ := l
  move_assigned _ t _ := t.elim
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner _ := .inl 0
  owner_member _ := trivial

/-- Both laws are justified: the utilitarian prefers fines, `min (·, 7)` confinement. -/
theorem both_justified (l : Bool) : (contract (spec a h0 h3)).Justified l := by
  refine justified_of_val (spec a h0 h3) l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨id, chooser_id, by norm_num [val, Fin.sum_univ_two]; linarith⟩
  · exact ⟨fun x => min x 7, chooser_min 7, by norm_num [val, Fin.sum_univ_two]⟩
  · exact absurd rfl h

/-- The laws left by the contract are exactly the two. -/
theorem justified_eq : {l | (soc a h0 h3).Justified l} = ({true, false} : Set Bool) := by
  ext l
  constructor
  · intro _
    cases l <;> simp
  · intro _
    exact both_justified a h0 h3 l

/-- Confinement fails the freedom step: the utilitarian would lift it. -/
theorem confinement_fails_weighing :
    ¬ WeighedFreedomStrict (soc a h0 h3) (inst a h0 h3).competent (inst a h0 h3).lift true := by
  refine weighing_fails (lF := false) (b := .inr 0) (x := ()) (by simp) rfl (Set.mem_univ _) ?_
  refine Eventually.of_forall fun T => ?_
  have h1 := value_eq (spec a h0 h3) T id true
  have h2 := value_eq (spec a h0 h3) T id false
  change (contract (spec a h0 h3)).value T id true ≤ (contract (spec a h0 h3)).value T id false
  rw [h1, h2]
  norm_num [val, Fin.sum_univ_two]
  linarith

/-- Fines curtail nothing and pass the freedom step. -/
theorem fines_pass_weighing :
    WeighedFreedomStrict (soc a h0 h3) (inst a h0 h3).competent (inst a h0 h3).lift false :=
  weighedFreedomStrict_of_free fun _ _ => rfl

/-- Where the refuser's suffering from confinement, `2a`, is below the other's from infection, 4, fines fail step 1. -/
theorem fines_fail (ha : a < 2) : ¬ ProtectsExAnte (contract (spec a h0 h3)) false := by
  refine not_protectsExAnte (spec a h0 h3) (l := false) (l' := true) (s := 0) (x := 1) ?_ ?_ ?_
  · norm_num
  · norm_num [Fin.sum_univ_two]
  · intro y
    fin_cases y <;> norm_num [Fin.sum_univ_two]; linarith

/-- Where it is not above the other's, confinement passes step 1. -/
theorem confinement_passes (ha : a ≤ 2) : ProtectsExAnte (contract (spec a h0 h3)) true := by
  intro s b l' _ hlt
  refine Or.inr (Or.inr ⟨.inr 1, ?_⟩)
  cases l'
  · rcases b with i | y
    · rw [expSuffering_inl]
      exact Finset.sum_nonneg fun s _ => mul_nonneg ((contract _).prob_pos s).le ((contract _).suffering_nonneg _ _ _)
    · rw [expSuffering_inr, expSuffering_inr]
      fin_cases y <;> norm_num [Fin.sum_univ_two]; linarith
  · exact absurd hlt (lt_irrefl _)

/-- Where the confinement causes the graver suffering, it fails step 1. -/
theorem confinement_fails (ha : 2 < a) : ¬ ProtectsExAnte (contract (spec a h0 h3)) true := by
  refine not_protectsExAnte (spec a h0 h3) (l := true) (l' := false) (s := 0) (x := 0) ?_ ?_ ?_
  · norm_num
    linarith
  · norm_num [Fin.sum_univ_two]
  · intro y
    fin_cases y <;> norm_num [Fin.sum_univ_two] <;> linarith

/-- **The split settled for confinement.** Where the infection would cause graver suffering than the confinement, the
cascade leaves confinement alone. -/
theorem cascade_confines (ha : a < 2) (t : ℝ) : (soc a h0 h3).Cascade (inst a h0 h3) t = {true} :=
  cascade_of_two_steps ((two_steps (justified_eq a h0 h3) _ _ (confinement_fails_weighing a h0 h3)
    (fines_pass_weighing a h0 h3)).1 ⟨confinement_passes a h0 h3 ha.le, fines_fail a h0 h3 ha⟩)

/-- **The split settled for fines.** Where the confinement would cause the graver suffering, the cascade leaves fines
alone. -/
theorem cascade_fines (ha : 2 < a) (t : ℝ) : (soc a h0 h3).Cascade (inst a h0 h3) t = {false} :=
  cascade_of_two_steps ((two_steps (justified_eq a h0 h3) _ _ (confinement_fails_weighing a h0 h3)
    (fines_pass_weighing a h0 h3)).2 fun h => confinement_fails a h0 h3 ha h.1)

end Confinement

/-! ## 3. A sure cost against a chance of harm -/

/-- A concave increasing valuation loses on a sure loss `L` at most the share `L / H` of what it loses on `H ≥ L`. -/
theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) {w L H : ℝ} (hL : 0 ≤ L) (hH : 0 < H) (hLH : L ≤ H) :
    φ w - φ (w - L) ≤ L / H * (φ w - φ (w - H)) := by
  have h := (confinement_iff (w := w) (H := H) (L := L) (div_nonneg hL hH.le) ((div_le_one hH).2 hLH)).2
    (by rw [div_mul_cancel₀ _ hH.ne']) φ hφ
  simp only [valFines, valConf] at h
  linarith

/-- **Several exposed beings.** The exposed `i` would be infected with chance `π i` and lose `H i`, each at least the
refuser's loss `L`. Every chooser weakly prefers confinement exactly when `L` is at most the sum of the expected
harms. -/
theorem confinement_many {ι : Type*} (s : Finset ι) {w L : ℝ} (π H : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i)
    (hL : 0 ≤ L) (hH : ∀ i ∈ s, L ≤ H i) (hpos : ∀ i ∈ s, 0 < H i) :
    (∀ φ : ℝ → ℝ, Chooser φ → φ w + ∑ i ∈ s, (π i * φ (w - H i) + (1 - π i) * φ w) ≤
      φ (w - L) + ∑ _i ∈ s, φ w) ↔ L ≤ ∑ i ∈ s, π i * H i := by
  have key : ∀ φ : ℝ → ℝ, (∑ _i ∈ s, φ w) - ∑ i ∈ s, (π i * φ (w - H i) + (1 - π i) * φ w) =
      ∑ i ∈ s, π i * (φ w - φ (w - H i)) := fun φ => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro h
    have h1 := h id chooser_id
    have h2 := key id
    simp only [id] at h1 h2
    have h3 : ∑ i ∈ s, π i * (w - (w - H i)) = ∑ i ∈ s, π i * H i := Finset.sum_congr rfl fun i _ => by ring
    linarith
  · intro h φ hφ
    have h2 := key φ
    suffices φ w - φ (w - L) ≤ ∑ i ∈ s, π i * (φ w - φ (w - H i)) by linarith
    rcases hL.eq_or_lt with rfl | hL'
    · rw [sub_zero, sub_self]
      exact Finset.sum_nonneg fun i hi => mul_nonneg (hπ i hi)
        (sub_nonneg.2 (hφ.1 (by linarith [hpos i hi])))
    · have hΔ : 0 ≤ φ w - φ (w - L) := sub_nonneg.2 (hφ.1 (by linarith))
      have h4 : ∀ i ∈ s, π i * H i / L * (φ w - φ (w - L)) ≤ π i * (φ w - φ (w - H i)) := fun i hi => by
        have hc := mul_le_mul_of_nonneg_left (chord (w := w) hφ hL (hpos i hi) (hH i hi))
          (div_nonneg (mul_nonneg (hπ i hi) (hpos i hi).le) hL)
        refine hc.trans (le_of_eq ?_)
        have := (hpos i hi).ne'
        field_simp
      have h5 := Finset.sum_le_sum h4
      rw [← Finset.sum_mul, ← Finset.sum_div] at h5
      have h6 : 1 ≤ (∑ i ∈ s, π i * H i) / L := (one_le_div hL').2 h
      nlinarith

/-- **The threshold of proof.** A precaution costs `c` for sure; without it a harm `H` follows with chance `q`, as the
evidence stands. Every chooser weakly prefers the precaution exactly when `q` reaches `c / H`: what must be shown is
that chance, not that the harm is more likely than not. -/
theorem threshold_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w c) ↔ c / H ≤ q := by
  rw [confinement_iff hq0 hq1, div_le_iff₀ hH]

/-- **No precaution without evidence.** Where nothing shows a chance of harm (`q = 0`), every chooser weakly prefers to
do without a costly precaution. -/
theorem bare_assertion {w H c : ℝ} (hc : 0 ≤ c) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    valConf φ w c ≤ valFines φ w 0 H :=
  (fines_iff le_rfl zero_le_one hc).2 (Or.inl rfl) φ hφ

/-- **"More likely than not" is the wrong test for a grave harm.** Where the harm is more than twice the cost, there is
a chance of harm below one half at which every chooser already weakly prefers the precaution, the utilitarian
strictly. -/
theorem half_too_strict {w H c : ℝ} (hc : 0 < c) (hH : 2 * c < H) :
    ∃ q, 0 < q ∧ q < 1 / 2 ∧ (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w c) ∧
      valFines id w q H < valConf id w c := by
  have hpos : 0 < H := by linarith
  have h1 : c / H < 1 / 2 := by rw [div_lt_iff₀ hpos]; linarith
  obtain ⟨q, hq, hq2⟩ := exists_between h1
  have h0 : 0 < c / H := div_pos hc hpos
  refine ⟨q, h0.trans hq, hq2, (threshold_iff (h0.trans hq).le (by linarith) hpos).2 hq.le, ?_⟩
  rw [div_lt_iff₀ hpos] at hq
  simp only [valFines, valConf, id]
  nlinarith

/-! ## 4. One clearing house or several -/

/-- **Spreading over several houses.** In each state `ω` the house `i` loses the share `X ω i` of what it clears; every
house is as likely as `j` to lose each share (dependence among them is unrestricted). A member's loss is `L` times the
share lost. Every chooser weakly prefers spreading the trades evenly over the houses to clearing all of them at `j`, if
spreading costs no netting. -/
theorem houses_prefer {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → ι → ℝ) (j : ι) (hsame : ∀ i, ∀ g : ℝ → ℝ, ∑ ω, p ω * g (X ω i) = ∑ ω, p ω * g (X ω j)) (w L : ℝ)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ ω, p ω * φ (w - L * X ω j) ≤ ∑ ω, p ω * φ (w - L * ((∑ i, X ω i) / Fintype.card ι)) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hJ : ∀ ω, ∑ i, (Fintype.card ι : ℝ)⁻¹ * φ (w - L * X ω i) ≤
      φ (w - L * ((∑ i, X ω i) / Fintype.card ι)) := fun ω => by
    have h := hφ.2.le_map_sum (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (p := fun i => w - L * X ω i) (fun _ _ => (inv_pos.2 hn).le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul] at h
    refine h.trans (le_of_eq (congrArg φ ?_))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  have h1 : ∑ ω, p ω * φ (w - L * X ω j) =
      ∑ ω, p ω * ∑ i, (Fintype.card ι : ℝ)⁻¹ * φ (w - L * X ω i) := by
    have : ∀ i, ∑ ω, p ω * φ (w - L * X ω i) = ∑ ω, p ω * φ (w - L * X ω j) :=
      fun i => hsame i fun y => φ (w - L * y)
    calc ∑ ω, p ω * φ (w - L * X ω j)
        = ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * ∑ ω, p ω * φ (w - L * X ω i) := by
          simp_rw [this]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
      _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hJ ω) (hp ω)

/-- **Two independent houses, strictly.** Each fails with chance `p` strictly between 0 and 1; the cautious chooser
`min (·, w − L/2)` strictly prefers two houses to one. -/
theorem two_houses_strict {p w L : ℝ} (h0 : 0 < p) (h1 : p < 1) (hL : 0 < L) :
    p * min (w - L) (w - L / 2) + (1 - p) * min w (w - L / 2) <
      p ^ 2 * min (w - L) (w - L / 2) + 2 * p * (1 - p) * min (w - L / 2) (w - L / 2) +
        (1 - p) ^ 2 * min w (w - L / 2) := by
  rw [min_eq_left (by linarith : w - L ≤ w - L / 2), min_eq_right (by linarith : w - L / 2 ≤ w), min_self]
  nlinarith [mul_pos (mul_pos h0 (sub_pos.2 h1)) hL]

/-- **Where splitting costs netting, the unanimity ends**: at equal expected losses `m` any cost `k > 0` of the split
makes the utilitarian strictly prefer the single house. -/
theorem netting_cost {w m k : ℝ} (hk : 0 < k) : id (w - m - k) < id (w - m) := by
  simp only [id]
  linarith

/-! ## 5. The cap on large exposures -/

/-- **The level of the cap.** A bank has capital `K`; `N` counterparties may fail together, each with the share `lam` of
the exposure lost. A cap at the share `ℓ` of capital keeps every such loss within the capital exactly when
`ℓ ≤ 1 / (N lam)`. -/
theorem cap_iff {N : ℕ} (hN : 0 < N) {K lam ℓ : ℝ} (hK : 0 < K) (hlam : 0 < lam) (hℓ : 0 ≤ ℓ) :
    (∀ E : Fin N → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ ℓ * K) → ∑ i, lam * E i ≤ K) ↔ ℓ ≤ 1 / (N * lam) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [le_div_iff₀ (mul_pos hN' hlam)]
  constructor
  · intro h
    have := h (fun _ => ℓ * K) (fun _ => mul_nonneg hℓ hK.le) fun _ => le_rfl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    by_contra hn
    push Not at hn
    nlinarith
  · intro h E _ hE
    calc ∑ i, lam * E i ≤ ∑ _i : Fin N, lam * (ℓ * K) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hE i) hlam.le
      _ = (ℓ * (N * lam)) * K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 1 * K := mul_le_mul_of_nonneg_right h hK.le
      _ = K := one_mul K

/-- A quarter of capital withstands exactly four joint failures with everything lost, and not five. -/
theorem quarter {K : ℝ} (hK : 0 < K) :
    (∀ E : Fin 4 → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ 1 / 4 * K) → ∑ i, 1 * E i ≤ K) ∧
      ¬ ∀ E : Fin 5 → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ 1 / 4 * K) → ∑ i, 1 * E i ≤ K := by
  rw [cap_iff (by norm_num) hK one_pos (by norm_num), cap_iff (by norm_num) hK one_pos (by norm_num)]
  norm_num

/-- **The loosest cap that contains the loss is every chooser's choice** among those that do: a tighter one costs at
least as much scale and spares no loss. -/
theorem loosest_cap {cost : ℝ → ℝ} (hcost : Antitone cost) {w ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (w - cost ℓ) ≤ φ (w - cost ℓ') :=
  hφ.1 (by linarith [hcost h])

/-! ## 6. A hearing on request -/

/-- **A hearing on request, at the cost of whoever asks.** To the party `i` an oral hearing is worth `h i` by its own
values and costs `k i`, the others' added costs included, which it pays. It asks where `h i > k i`. Every chooser weakly
prefers this law to one without hearings and to one that holds a hearing in every case. -/
theorem request_prefers {ι : Type*} (s : Finset ι) (a w h k : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {φ : ℝ → ℝ}
    (hφ : Chooser φ) :
    (∑ i ∈ s, a i * φ (w i) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0)) ∧
      ∑ i ∈ s, a i * φ (w i + (h i - k i)) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0) :=
  ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hφ.1 (by linarith [le_max_right (h i - k i) 0])) (ha i hi),
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hφ.1 (by linarith [le_max_left (h i - k i) 0])) (ha i hi)⟩

/-- ... strictly for the utilitarian where some party with positive weight values the hearing above its cost. -/
theorem request_strict {ι : Type*} (s : Finset ι) (a w h k : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {i : ι} (hi : i ∈ s)
    (hai : 0 < a i) (hh : k i < h i) :
    ∑ i ∈ s, a i * id (w i) < ∑ i ∈ s, a i * id (w i + max (h i - k i) 0) := by
  simp only [id]
  refine Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (by linarith [le_max_right (h j - k j) 0]) (ha j hj))
    ⟨i, hi, mul_lt_mul_of_pos_left ?_ hai⟩
  rw [max_eq_left (by linarith)]
  linarith

/-! ## 7. Standing before there is any welfare -/

/-- **A position whose welfare no law changes settles nothing.** Adding a position with weight `a` and the same welfare
`u` under both laws leaves every chooser's comparison as it was. -/
theorem standing_idle (V V' a u : ℝ) (φ : ℝ → ℝ) : V + a * φ u ≤ V' + a * φ u ↔ V ≤ V' :=
  add_le_add_iff_right _

/-! ## 8. A period set in ignorance -/

/-- What powers held for the period `D` are worth: the benefit `A` decays at the rate `K` (Const. Art. 102(2)); the best
period is `A / K`. -/
noncomputable def held (A K D : ℝ) : ℝ := A * D - K * D ^ 2 / 2

/-- **The default where the best period is not known.** All that is known is that the best period `A / K` is at least
`d`. Then `d` beats every shorter period whatever the truth, and every longer one loses to `d` for some truth
admitted. -/
theorem default_period (d : ℝ) :
    (∀ A K D, 0 < K → d ≤ A / K → D ≤ d → held A K D ≤ held A K d) ∧
      ∀ D, d < D → ∃ A K, 0 < K ∧ d ≤ A / K ∧ held A K D < held A K d := by
  constructor
  · intro A K D hK hA hD
    rw [le_div_iff₀ hK] at hA
    unfold held
    nlinarith [mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hA), mul_nonneg hK.le (sq_nonneg (d - D))]
  · intro D hD
    refine ⟨d, 1, one_pos, by simp, ?_⟩
    unfold held
    nlinarith [sq_pos_of_pos (sub_pos.2 hD)]

end ChoicesSettled
end Lex

