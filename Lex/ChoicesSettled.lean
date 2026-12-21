import Lex.Suffering
import Lex.VeilRanked
import Lex.GeneralTheorems
import Lex.General.Cascade

namespace Lex
namespace ChoicesSettled

open Contract Filter VeilRanked

section Steps

variable {W : World} {C : Contract W}

def ProtectsAnyone (C : Contract W) (l : C.Law) : Prop :=
  ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b →
    C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨ ∃ b', expSuffering C l b ≤ expSuffering C l' b'

abbrev ProtectsAffected (C : Contract W) (l : C.Law) : Prop :=
  ProtectsExAnte C l

theorem protectsAffected_iff {l : C.Law} : ProtectsAffected C l ↔ ProtectsExAnte C l :=
  Iff.rfl

theorem ProtectsAffected.exAnte {l : C.Law} (h : ProtectsAffected C l) : ProtectsExAnte C l :=
  h

theorem ProtectsAffected.anyone {l : C.Law} (h : ProtectsAffected C l) : ProtectsAnyone C l :=
  fun s b l' hl' hlt => (h s b l' hl' hlt).imp_right fun h => h.imp_right fun ⟨b', _, hb'⟩ => ⟨b', hb'⟩

theorem bystander_silences {l : C.Law} {z : W.Being}
    (h : ∀ l' ∈ C.feasible, ∀ b, expSuffering C l b ≤ expSuffering C l' z) : ProtectsAnyone C l :=
  fun _ b l' hl' _ => Or.inr (Or.inr ⟨z, h l' hl' b⟩)

theorem bystander_does_not_silence {l l' : C.Law} (hf : l' ∈ C.feasible) {s : C.State} {x : W.Being}
    (hs : C.suffering l' s x < C.suffering l s x) (hc : ¬ C.consents l s x)
    (hw : C.expWelfare l x < C.expWelfare l' x)
    (hall : ∀ y, expSuffering C l y < expSuffering C l' y → expSuffering C l' y < expSuffering C l x) :
    ¬ ProtectsExAnte C l := by
  intro h
  rcases h s x l' hf hs with h | h | ⟨y, h1, h2⟩
  · exact hc h
  · linarith
  · linarith [hall y h1]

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

theorem affected_passes {l l' : C.Law} (hf : ∀ k ∈ C.feasible, k = l ∨ k = l')
    (h : ∀ s x, C.suffering l' s x < C.suffering l s x →
      ∃ y, expSuffering C l y < expSuffering C l' y ∧ expSuffering C l x ≤ expSuffering C l' y) :
    ProtectsAffected C l := by
  intro s b k hk hlt
  rcases hf k hk with rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · exact Or.inr (Or.inr (h s b hlt))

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

alias cascade_of_two_steps := General.cascade_of_two_steps

theorem no_lift_of_incompatible {b c : W.Being} {x y : W.Liberty} (hinc : ∀ l, ¬ (C.free l b x ∧ C.free l c y))
    {l : C.Law} (hy : C.free l c y) (lift : C.Law → W.Being → W.Liberty → C.Law) : ¬ IsLift C lift :=
  fun h => hinc (lift l b x) ⟨h.frees l b x, h.keeps l b x c y hy⟩

end Steps

namespace Confinement

open Suffering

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

noncomputable abbrev soc : Contract (world (spec a h0 h3).kind) :=
  { contract (spec a h0 h3) with free := fun l c _ => l = false ∨ c ≠ .inr 0 }

noncomputable def inst : Institutions (soc a h0 h3) where
  lift _ _ _ := false
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    cases l
    · exact absurd (Or.inl rfl) hx
    · obtain rfl : b = .inr 0 := by by_contra h; exact hx (Or.inr h)
      exact ⟨Or.inl rfl, fun c y h => iff_of_true (Or.inl rfl) (Or.inr fun e => h ⟨e, Subsingleton.elim _ _⟩),
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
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

theorem both_justified (l : Bool) : (contract (spec a h0 h3)).Justified l := by
  refine justified_of_val (spec a h0 h3) l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨id, chooser_id, by norm_num [val, Fin.sum_univ_two]; linarith⟩
  · exact ⟨fun x => min x 7, chooser_min 7, by norm_num [val, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem justified_eq : {l | (soc a h0 h3).Justified l} = ({true, false} : Set Bool) :=
  General.Cascade.justified_eq_pair (fun k _ => General.Cascade.bool_cover true k) (both_justified a h0 h3 true)
    (both_justified a h0 h3 false)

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

theorem fines_pass_weighing :
    WeighedFreedomStrict (soc a h0 h3) (inst a h0 h3).competent (inst a h0 h3).lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem fines_fail (ha : a < 2) : ¬ ProtectsExAnte (contract (spec a h0 h3)) false := by
  refine not_protectsExAnte (spec a h0 h3) (l := false) (l' := true) (s := 0) (x := 1) ?_ ?_ ?_
  · norm_num
  · norm_num [Fin.sum_univ_two]
  · intro y
    fin_cases y <;> norm_num [Fin.sum_univ_two]; linarith

theorem confinement_passes (ha : a ≤ 2) : ProtectsExAnte (contract (spec a h0 h3)) true := by
  intro s b l' _ hlt
  cases l'
  · refine Or.inr (Or.inr ⟨.inr 1, ?_, ?_⟩)
    · rw [expSuffering_inr, expSuffering_inr]
      norm_num [Fin.sum_univ_two]
    rcases b with i | y
    · rw [expSuffering_inl]
      exact Finset.sum_nonneg fun s _ => mul_nonneg ((contract _).prob_pos s).le ((contract _).suffering_nonneg _ _ _)
    · rw [expSuffering_inr, expSuffering_inr]
      fin_cases y <;> norm_num [Fin.sum_univ_two]; linarith
  · exact absurd hlt (lt_irrefl _)

theorem confinement_fails (ha : 2 < a) : ¬ ProtectsExAnte (contract (spec a h0 h3)) true := by
  refine not_protectsExAnte (spec a h0 h3) (l := true) (l' := false) (s := 0) (x := 0) ?_ ?_ ?_
  · norm_num
    linarith
  · norm_num [Fin.sum_univ_two]
  · intro y
    fin_cases y <;> norm_num [Fin.sum_univ_two] <;> linarith

theorem sval_true (φ : ℝ → ℝ) : sval (spec a h0 h3) φ true = 2 * φ (-a) + 2 * φ 0 := by
  simp [sval, Fin.sum_univ_two] <;> ring

theorem sval_false (φ : ℝ → ℝ) : sval (spec a h0 h3) φ false = φ (-4) + 3 * φ 0 := by
  simp [sval, Fin.sum_univ_two] <;> ring

theorem confinement_vSuperior (ha : a < 2) : VSuperior (contract (spec a h0 h3)) true false := by
  refine vSuperior_of_sval (spec a h0 h3) (fun φ hφ => ?_) chooser_id ?_
  · rw [sval_true, sval_false]
    have h := two_point_mix hφ (x := 4) (y := a) (α := 1) (β := 2) (c := 0) h0 (by linarith) (by norm_num)
      (by norm_num) (by linarith)
    simp only [zero_sub, one_mul] at h
    linarith
  · rw [sval_true, sval_false]
    simp only [id]
    linarith

theorem confinement_passes_veiled (ha : a < 2) : VeiledProtects (contract (spec a h0 h3)) true :=
  General.Cascade.veiledProtects_of_vSuperior_pair (fun k _ => General.Cascade.bool_cover true k)
    (confinement_vSuperior a h0 h3 ha)

theorem fines_fail_veiled (ha : a < 2) : ¬ VeiledProtects (contract (spec a h0 h3)) false :=
  fun h => (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h true (Set.mem_univ _) (confinement_vSuperior a h0 h3 ha)

theorem fines_pass_veiled (ha : 2 < a) : VeiledProtects (contract (spec a h0 h3)) false := by
  refine Contract.veiledProtects_of_not fun l' _ hs => ?_
  cases l'
  · exact vSuperior_irrefl _ hs
  · refine not_vSuperior_of_sval (spec a h0 h3) chooser_id ?_ hs
    rw [sval_true, sval_false]
    simp only [id]
    linarith

theorem cascade_confines (ha : a < 2) (t : ℝ) : (soc a h0 h3).Cascade (inst a h0 h3) t = {true} :=
  cascade_of_two_steps ((two_steps (justified_eq a h0 h3) _ _ (confinement_fails_weighing a h0 h3)
    (fines_pass_weighing a h0 h3)).1 ⟨confinement_passes_veiled a h0 h3 ha, fines_fail_veiled a h0 h3 ha⟩)

theorem cascade_fines (ha : 2 < a) (t : ℝ) : (soc a h0 h3).Cascade (inst a h0 h3) t = {false} :=
  cascade_of_two_steps ((two_steps (justified_eq a h0 h3) _ _ (confinement_fails_weighing a h0 h3)
    (fines_pass_weighing a h0 h3)).2 fun h => h.2 (fines_pass_veiled a h0 h3 ha))

end Confinement

namespace Bystander

open Suffering

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 10
  suffering l _ x := if x = 0 then (if l = true then 2 else 0) else 5
  animalChance := 1 / 2
  cap := 20
  goods_nonneg _ _ _ := by norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by norm_num [Fin.sum_univ_two]

theorem bystander_example :
    ProtectsAnyone (contract spec) true ∧ ¬ ProtectsExAnte (contract spec) true := by
  refine ⟨bystander_silences (z := .inr 1) fun l' _ b => ?_, ?_⟩
  · cases b with
    | inl i => rw [expSuffering_inl, expSuffering_inr]; norm_num [Fin.sum_univ_two]
    | inr y => rw [expSuffering_inr, expSuffering_inr]; fin_cases y <;> cases l' <;> norm_num [Fin.sum_univ_two]
  · refine bystander_does_not_silence (l' := false) (Set.mem_univ _) (s := 0) (x := .inr 0) ?_ (fun h => h) ?_ ?_
    · show (spec.suffering false 0 0) < spec.suffering true 0 0
      norm_num
    · rw [expWelfare_inr, expWelfare_inr]
      norm_num [Fin.sum_univ_two]
    · intro y hy
      exfalso
      cases y with
      | inl i => rw [expSuffering_inl, expSuffering_inl] at hy; exact lt_irrefl _ hy
      | inr y =>
        rw [expSuffering_inr, expSuffering_inr] at hy
        fin_cases y <;> norm_num [Fin.sum_univ_two] at hy

noncomputable abbrev specNo : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if (l = true ∧ x = 1) ∨ (l = false ∧ x = 0) then 1 else 0
  suffering l s x := if (l = true ∧ s = x) ∨ (l = false ∧ s ≠ x) then 1 else 0
  animalChance := 1 / 2
  cap := 1
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

theorem specNo_exp (l : Bool) (y : Fin 2) : expSuffering (contract specNo) l (Sum.inr y) = 1 := by
  rw [expSuffering_inr]
  fin_cases y <;> cases l <;> norm_num [Fin.sum_univ_two]

theorem no_law_protects (l : Bool) :
    ProtectsAnyone (contract specNo) l ∧ ¬ ProtectsExAnte (contract specNo) l ∧ ¬ NoEvenSparing (contract specNo) := by
  have hall : ∀ (l l' : Bool) (y : Fin 2 ⊕ Fin 2),
      ¬ expSuffering (contract specNo) l y < expSuffering (contract specNo) l' y := by
    intro l l' y
    cases y with
    | inl i => rw [expSuffering_inl, expSuffering_inl]; exact lt_irrefl _
    | inr y => rw [specNo_exp, specNo_exp]; exact lt_irrefl _
  refine ⟨bystander_silences (z := .inr 0) fun l' _ b => ?_, ?_, fun h => ?_⟩
  · rw [specNo_exp]
    cases b with
    | inl i => rw [expSuffering_inl]; norm_num
    | inr y => rw [specNo_exp]
  · cases l
    · refine bystander_does_not_silence (l' := true) (Set.mem_univ _) (s := 0) (x := .inr 1) ?_ (fun h => h) ?_
        fun y hy => absurd hy (hall _ _ y)
      · show specNo.suffering true 0 1 < specNo.suffering false 0 1
        norm_num
      · rw [expWelfare_inr, expWelfare_inr]
        norm_num [Fin.sum_univ_two]
    · refine bystander_does_not_silence (l' := false) (Set.mem_univ _) (s := 0) (x := .inr 0) ?_ (fun h => h) ?_
        fun y hy => absurd hy (hall _ _ y)
      · show specNo.suffering false 0 0 < specNo.suffering true 0 0
        norm_num
      · rw [expWelfare_inr, expWelfare_inr]
        norm_num [Fin.sum_univ_two]
  · refine h true (Set.mem_univ _) false (Set.mem_univ _) 0 (.inr 0) ?_ (by rw [specNo_exp, specNo_exp])
    show specNo.suffering false 0 0 < specNo.suffering true 0 0
    norm_num

end Bystander

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) {w L H : ℝ} (hL : 0 ≤ L) (hH : 0 < H) (hLH : L ≤ H) :
    φ w - φ (w - L) ≤ L / H * (φ w - φ (w - H)) := by
  have := Chooser.drop_ratio hφ w hL hLH
  rw [div_mul_eq_mul_div, le_div_iff₀ hH]
  linarith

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

theorem threshold_iff {w q H c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hH : 0 < H) :
    (∀ φ : ℝ → ℝ, Chooser φ → valFines φ w q H ≤ valConf φ w c) ↔ c / H ≤ q := by
  rw [confinement_iff hq0 hq1, div_le_iff₀ hH]

theorem bare_assertion {w H c : ℝ} (hc : 0 ≤ c) (φ : ℝ → ℝ) (hφ : Chooser φ) :
    valConf φ w c ≤ valFines φ w 0 H :=
  (fines_iff le_rfl zero_le_one hc).2 (Or.inl rfl) φ hφ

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

theorem two_houses_strict {p w L : ℝ} (h0 : 0 < p) (h1 : p < 1) (hL : 0 < L) :
    p * min (w - L) (w - L / 2) + (1 - p) * min w (w - L / 2) <
      p ^ 2 * min (w - L) (w - L / 2) + 2 * p * (1 - p) * min (w - L / 2) (w - L / 2) +
        (1 - p) ^ 2 * min w (w - L / 2) := by
  rw [min_eq_left (by linarith : w - L ≤ w - L / 2), min_eq_right (by linarith : w - L / 2 ≤ w), min_self]
  nlinarith [mul_pos (mul_pos h0 (sub_pos.2 h1)) hL]

theorem netting_cost {w m k : ℝ} (hk : 0 < k) : id (w - m - k) < id (w - m) := by
  simp only [id]
  linarith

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

theorem quarter {K : ℝ} (hK : 0 < K) :
    (∀ E : Fin 4 → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ 1 / 4 * K) → ∑ i, 1 * E i ≤ K) ∧
      ¬ ∀ E : Fin 5 → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ 1 / 4 * K) → ∑ i, 1 * E i ≤ K := by
  rw [cap_iff (by norm_num) hK one_pos (by norm_num), cap_iff (by norm_num) hK one_pos (by norm_num)]
  norm_num

theorem loosest_cap {cost : ℝ → ℝ} (hcost : Antitone cost) {w ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ (w - cost ℓ) ≤ φ (w - cost ℓ') :=
  hφ.1 (by linarith [hcost h])

theorem request_prefers {ι : Type*} (s : Finset ι) (a w h k : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {φ : ℝ → ℝ}
    (hφ : Chooser φ) :
    (∑ i ∈ s, a i * φ (w i) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0)) ∧
      ∑ i ∈ s, a i * φ (w i + (h i - k i)) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0) :=
  ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hφ.1 (by linarith [le_max_right (h i - k i) 0])) (ha i hi),
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hφ.1 (by linarith [le_max_left (h i - k i) 0])) (ha i hi)⟩

theorem request_strict {ι : Type*} (s : Finset ι) (a w h k : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {i : ι} (hi : i ∈ s)
    (hai : 0 < a i) (hh : k i < h i) :
    ∑ i ∈ s, a i * id (w i) < ∑ i ∈ s, a i * id (w i + max (h i - k i) 0) := by
  simp only [id]
  refine Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (by linarith [le_max_right (h j - k j) 0]) (ha j hj))
    ⟨i, hi, mul_lt_mul_of_pos_left ?_ hai⟩
  rw [max_eq_left (by linarith)]
  linarith

theorem standing_idle (V V' a u : ℝ) (φ : ℝ → ℝ) : V + a * φ u ≤ V' + a * φ u ↔ V ≤ V' :=
  add_le_add_iff_right _

noncomputable def held (A K D : ℝ) : ℝ := A * D - K * D ^ 2 / 2

theorem default_period (d : ℝ) :
    (∀ A K D, 0 < K → d ≤ A / K → D ≤ d → held A K D ≤ held A K d) ∧
      ∀ D, d < D → ∃ A K, 0 < K ∧ d ≤ A / K ∧ held A K D < held A K d := by
  refine ⟨fun A K D hK hA hD => (General.default_level d).1 _ _ D (General.singlePeaked_quadratic hK) hA hD,
    fun D hD => ?_⟩
  refine ⟨d, 1, one_pos, by simp, ?_⟩
  unfold held
  nlinarith [sq_pos_of_pos (sub_pos.2 hD)]

end ChoicesSettled
end Lex
