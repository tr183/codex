import Lex.BareStepOneModels

open Filter

namespace Lex.BareStepOneMore

open Contract BareStepOne

section General

variable {W : World} {C : Contract W} {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

theorem alike_iff_old_bundle {g : C.Law → C.State → W.Being → ℝ} {θ : ℝ}
    (hg : ∀ s x, g a s x = g b s x ∨ (θ ≤ g a s x ∧ θ ≤ g b s x)) :
    Alike C a b ↔ ∃ d σ, Step1Goods.Deprivation C g d σ θ ∧ ∀ s x, d a s x = d b s x :=
  ⟨fun h => ⟨C.suffering, fun _ => 0, ⟨fun _ _ _ => (add_zero _).symm, antitone_const, fun _ _ => rfl⟩, h⟩,
    fun ⟨_, _, hD, hd⟩ => alike_of_line hD hd hg⟩

theorem spares_iff_old_bundle {g : C.Law → C.State → W.Being → ℝ} {θ : ℝ}
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x) :
    Spares C a b ↔ ∃ d σ, Step1Goods.Deprivation C g d σ θ ∧ (∀ s x, d a s x ≤ d b s x) ∧
      ∃ s x, d a s x < d b s x ∧ σ (g a s x) ≤ σ (g b s x) :=
  ⟨fun h => ⟨C.suffering, fun _ => 0, ⟨fun _ _ _ => (add_zero _).symm, antitone_const, fun _ _ => rfl⟩, h.1,
      let ⟨s, x, h⟩ := h.2; ⟨s, x, h, le_rfl⟩⟩,
    fun ⟨_, _, hD, hd, hs⟩ => ⟨MenuModels.harm_le hD hd hsafe, MenuModels.harm_lt hD hs⟩⟩

theorem goods_lottery {g : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ : ℝ} (hσ : Antitone σ)
    (h0 : ∀ x, θ ≤ x → σ x = 0) (ha : ∀ s x, C.suffering a s x = σ (g a s x))
    (hb : ∀ s x, C.suffering b s x = σ (g b s x))
    (hF : ∀ᶠ T in atTop, ∀ c < θ, OrdinalSuffering.cdf (OrdinalSuffering.pos C T) (OrdinalSuffering.wt C)
        (OrdinalSuffering.atPos (g a)) c ≤
      OrdinalSuffering.cdf (OrdinalSuffering.pos C T) (OrdinalSuffering.wt C) (OrdinalSuffering.atPos (g b)) c)
    {x y : ℝ} (hxy : x < y) (hs : σ y < σ x)
    (hgap : ∀ᶠ T in atTop, ∀ z, x ≤ z → z < y →
      OrdinalSuffering.cdf (OrdinalSuffering.pos C T) (OrdinalSuffering.wt C) (OrdinalSuffering.atPos (g a)) z <
        OrdinalSuffering.cdf (OrdinalSuffering.pos C T) (OrdinalSuffering.wt C) (OrdinalSuffering.atPos (g b)) z) :
    SuperiorP C (negS C a) (negS C b) :=
  OrdinalSuffering.superiorP_of_goods_cdf (d := fun l s x => C.suffering l s x - σ (g l s x))
    ⟨fun _ _ _ => (sub_add_cancel _ _).symm, hσ, h0⟩ (fun s x => sub_eq_zero.2 (ha s x))
    (fun s x => sub_eq_zero.2 (hb s x)) hF hxy hs hgap

theorem lowest_no_lower {g : C.Law → C.State → W.Being → ℝ} {θ : ℝ}
    (ha : ∀ s x, C.welfare a s x = g a s x - C.suffering a s x)
    (hb : ∀ s x, C.welfare b s x = g b s x - C.suffering b s x)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x)
    (hsafe : ∀ s x, g a s x < g b s x → θ ≤ g a s x ∧ C.suffering a s x = 0)
    (hbelow : ∃ s x, g b s x < θ) (t : ℝ) : Floor C t b → Floor C t a := by
  intro hf s x
  obtain ⟨s0, x0, h0⟩ := hbelow
  have h1 := hf s0 x0
  rw [hb] at h1
  have h2 := C.suffering_nonneg b s0 x0
  rw [ha]
  rcases lt_or_ge (g a s x) (g b s x) with h | h
  · obtain ⟨h3, h4⟩ := hsafe s x h
    linarith
  · have h5 := hf s x
    rw [hb] at h5
    linarith [hle s x]

theorem one_curtailment {p : W.Being} {x : W.Liberty} (hl : ExactLift C a p x b) (hfb : ∀ c y, C.free b c y)
    {c : W.Being} {y : W.Liberty} (h : ¬ C.free a c y) : c = p ∧ y = x := by
  by_contra hn; exact h ((hl.free_else c y hn).1 (hfb c y))

theorem passes_same_welfare
    (hsame : ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, ExactLift C a p x l → C.welfare l = C.welfare b)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, compt s p → C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in atTop, C.value T id b < C.value T id a) : FreedomTest C compt a :=
  passes fun p x hx l hl he => by
    have e := hsame p x hx l hl he
    refine ⟨fun s hs => by rw [e]; exact hh p x hx s hs, hu.mono fun T hT => ?_⟩
    rw [PairModels.value_eq_valueP, e]; exact hT

theorem one_lift_decides_iff {p : W.Being} {x : W.Liberty} {r : C.Law} (hx : ¬ C.free a p x)
    (hcur : ∀ c y, ¬ C.free a c y → c = p ∧ y = x) (hr : r ∈ C.feasible) (hl : ExactLift C a p x r) :
    let P := fun l => ∀ᶠ T in atTop, valueP C T id (judged C compt a l p) < C.value T id a
    ((FreedomTest C compt a ↔ P r) ↔ (¬ P r ∨ ∀ l ∈ C.feasible, ExactLift C a p x l → P l)) := by
  intro P
  have hF : FreedomTest C compt a ↔ ∀ l ∈ C.feasible, ExactLift C a p x l → P l := by
    refine ⟨fun h l hlf he => h p x hx l hlf he, fun h c y hc l hlf he => ?_⟩
    obtain ⟨rfl, rfl⟩ := hcur c y hc
    exact h l hlf he
  rw [hF]
  constructor
  · intro h
    by_cases hP : P r
    · exact Or.inr (h.2 hP)
    · exact Or.inl hP
  · rintro (h | h)
    · exact iff_of_false (fun h' => h (h' r hr hl)) h
    · exact iff_of_true h (h r hr hl)

theorem curb_passes_many (hF : FreedomTest C compt a) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hx : ¬ PrefersP C (C.welfare b) (C.welfare a) ∨ ∀ᶠ T in atTop, C.value T id b < C.value T id a)
    (hS : SuperiorP C (negS C a) (negS C b)) :
    ((Floor C t a ∨ ¬ Floor C t b) → OrderOfDecision C id {a, b} compt t = {a}) ∧
      (Floor C t b → ¬ Floor C t a → OrderOfDecision C id {a, b} compt t = {a, b}) :=
  (CrossingLottery.curb_freedom_passes hF hfb hR).1 hS (hx.elim id PairModels.not_excused_of_util)

theorem curb_alone_every_floor_iff (hs : Spares C a b) (hF : FreedomTest C compt a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hx : ¬ PrefersP C (C.welfare b) (C.welfare a)) :
    (∀ t, OrderOfDecision C id {a, b} compt t = {a}) ↔
      ∀ s x, ∀ k, C.welfare a s x < k → ∃ s' x', C.welfare b s' x' < k := by
  rw [← floors_iff]
  refine forall_congr' fun t => ?_
  obtain ⟨h1, h2⟩ := (curb_spares (compt := compt) (t := t) hs hfb hR (Or.inl hx)).2 (Or.inl hF)
  constructor
  · intro h hb
    by_contra ha
    have hm : b ∈ OrderOfDecision C id {a, b} compt t := by rw [h2 hb ha]; exact Or.inr rfl
    rw [h, Set.mem_singleton_iff] at hm
    rw [hm] at hb; exact ha hb
  · intro h
    by_cases hb : Floor C t b
    · exact h1 (Or.inl (h hb))
    · exact h1 (Or.inr hb)

theorem freer_alone_every_floor_iff (hs : Spares C b a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hx : ¬ PrefersP C (C.welfare a) (C.welfare b)) :
    (∀ t, OrderOfDecision C id {a, b} compt t = {b}) ↔
      ∀ s x, ∀ k, C.welfare b s x < k → ∃ s' x', C.welfare a s' x' < k := by
  rw [← plain_spares_every_floor_iff (compt := compt) hs hfb hR.symm hx]
  simp only [Set.pair_comm]

section Several

open GroupLift

variable {lF : C.Law} {ι : Type*} {I : Finset ι} {p : ι → W.Being} {x : ι → W.Liberty} {L : ι → C.Law}
  {K : ι → Set W.Being}

theorem separate_iff_best (hs : Separate C I a lF L K) (hI : I.Nonempty) (hx : ∀ i ∈ I, ¬ C.free a (p i) (x i))
    (hl : ∀ i ∈ I, ExactLift C a (p i) (x i) (L i)) (hf : ∀ i ∈ I, L i ∈ C.feasible) {δ : ℕ → ℝ}
    (hδ : ∀ i ∈ I, ∀ᶠ T in atTop, change C T a (L i) = δ T)
    (hone : ∀ c y, ¬ C.free a c y → ∀ l ∈ C.feasible, ExactLift C a c y l →
      (∀ s, compt s c → C.welfare a s c ≤ C.welfare l s c) ∧ ∀ᶠ T in atTop, change C T a l ≤ δ T) :
    FreedomTest C compt a ↔ ∀ᶠ T in atTop, C.value T id lF < C.value T id a := by
  have hsum : ∀ᶠ T in atTop, change C T a lF = I.card * δ T := by
    filter_upwards [(Filter.eventually_all_finset I).2 hδ] with T hT
    rw [← separate_sum hs T, Finset.sum_congr rfl hT, Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < I.card := Nat.cast_pos.2 hI.card_pos
  rw [freedomTest_iff_of_holder_gains fun c y hc l hlf he => (hone c y hc l hlf he).1]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hI
    filter_upwards [h _ _ (hx i hi) _ (hf i hi) (hl i hi), hδ i hi, hsum] with T h1 h2 h3
    have hd : δ T < 0 := by rw [← h2]; unfold change; linarith
    have := mul_neg_of_pos_of_neg hc hd
    rw [← h3] at this; unfold change at this; linarith
  · intro h c y hcy l hlf he
    filter_upwards [h, (hone c y hcy l hlf he).2, hsum] with T h1 h2 h3
    have hd : (I.card : ℝ) * δ T < 0 := by rw [← h3]; unfold change; linarith
    have : δ T < 0 := by
      by_contra hn
      exact absurd hd (not_lt.2 (mul_nonneg hc.le (not_lt.1 hn)))
    unfold change at h2; linarith

end Several

open StruckLift

variable (C) in

def FreedomAt (compt : C.State → W.Being → Prop) (e : W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ p x, ¬ C.free l p x → (∃ l' ∈ C.feasible, SameEffect C (e p x) l') →
    ∀ᶠ T in atTop, valueP C T id (judged C compt l (e p x) p) < C.value T id l

variable {e : W.Being → W.Liberty → C.Law}

theorem at_iff_one {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hcur : ∀ c y, ¬ C.free a c y → c = p ∧ y = x)
    (hb : b ∈ C.feasible) (hs : SameEffect C (e p x) b) :
    FreedomAt C compt e a ↔ ∀ᶠ T in atTop, valueP C T id (judged C compt a b p) < C.value T id a := by
  rw [← judged_congr C (compt := compt) (l := a) (b := p) hs.welfare_eq]
  refine ⟨fun h => h p x hx ⟨b, hb, hs⟩, fun h c y hy _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := hcur c y hy; exact h

theorem at_passes (h : ∀ p x, ¬ C.free a p x → (∃ l' ∈ C.feasible, SameEffect C (e p x) l') →
      (∀ s, compt s p → C.welfare a s p ≤ C.welfare (e p x) s p) ∧
        ∀ᶠ T in atTop, C.value T id (e p x) < C.value T id a) : FreedomAt C compt e a := fun p x hx hf => by
  rw [GroupLift.judged_eq (h p x hx hf).1]; exact (h p x hx hf).2

theorem at_of_S (he : ∀ p x, ¬ C.free a p x → ExactLift C a p x (e p x)) (h : FreedomTestS C compt a) :
    FreedomAt C compt e a := fun p x hx hf => freedomTestS_iff_struck.1 h p x hx _ (he p x hx) hf

theorem S_iff_at_of_same (he : ∀ p x, ¬ C.free a p x → ExactLift C a p x (e p x))
    (hsame : ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, LiftS C a p x l →
      C.welfare l = C.welfare (e p x) ∧ ∃ l' ∈ C.feasible, SameEffect C (e p x) l') :
    FreedomTestS C compt a ↔ FreedomAt C compt e a :=
  ⟨at_of_S he, fun h p x hx l hl hL => by
    obtain ⟨h1, h2⟩ := hsame p x hx l hl hL
    rw [judged_congr C (compt := compt) (l := a) (b := p) h1]; exact h p x hx h2⟩

theorem at_kept (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b) (hF : FreedomAt C compt e a) :
    let K := MinCascade.undom [SufferingTest C id {a, b}, FreedomAt C compt e, RightsTest C, Floor C t] {a, b}
    (Alike C a b → ((Floor C t a ↔ Floor C t b) → K = {a, b}) ∧
        (Floor C t a → ¬ Floor C t b → K = {a}) ∧ (Floor C t b → ¬ Floor C t a → K = {b})) ∧
      (Spares C a b → ¬ PrefersP C (C.welfare b) (C.welfare a) →
        ((Floor C t a ∨ ¬ Floor C t b) → K = {a}) ∧ (Floor C t b → ¬ Floor C t a → K = {a, b})) := by
  have fb : FreedomAt C compt e b := fun p x hx => absurd (hfb p x) hx
  refine ⟨fun hs => ?_, fun hs hx => ?_⟩
  · exact last_decides (iff_of_true (hs.pass (A := id)).1 (hs.pass (A := id)).2) (iff_of_true hF fb) hR
  · exact first_ahead (fun _ => OrdinalSuffering.suff_pass_pref hs.superior.1) (fun _ => hF) hR.2
      (Or.inl ⟨OrdinalSuffering.suff_pass_pref hs.superior.1, OrdinalSuffering.suff_fail_sup hs.superior hx⟩)

end General

open Finset
open Lex.Checks.TwoOffices (world kindT)
open GroupLift.Example (badE)

noncomputable abbrev gs {Law : Type} (g u : Law → Fin 3 → Fin 5 → ℝ) (hg : ∀ l s b, 0 ≤ g l s b)
    (hu : ∀ l s b, 0 ≤ u l s b) (free : Law → Fin 5 → Prop) : Contract world :=
  Assemble.assemble Law Set.univ
    { State := Fin 3, states := Finset.univ, bad := badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => g l s b - u l s b
      suffering := u
      share := g
      good := fun _ x _ => x
      env := fun l s _ _ => ∑ c : Fin 5, g l s c
      use := fun l s _ _ => ∑ c : Fin 5, g l s c
      regen := fun _ x => 2 * x
      suffering_nonneg := hu
      suffering_sentient := fun _ _ _ h => absurd trivial h
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      use_nonneg := fun l s _ _ => Finset.sum_nonneg fun c _ => hg l s c
      env_nonneg := fun l s _ _ => Finset.sum_nonneg fun c _ => hg l s c
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ x y h => mul_le_mul_of_nonneg_left h (by norm_num)
      share_nonneg := hg
      budget := fun l s _ _ G _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) fun c _ _ => hg l s c }
    (N := { free := fun l b _ => free l b })

section Gs

variable {Law : Type} {g u : Law → Fin 3 → Fin 5 → ℝ} {hg : ∀ l s b, 0 ≤ g l s b} {hu : ∀ l s b, 0 ≤ u l s b}
  {free : Law → Fin 5 → Prop}

theorem gs_value (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 → Fin 5 → ℝ) :
    valueP (gs g u hg hu free) T φ v = ∑ s : Fin 3, ∑ b : Fin 5, φ (v s b) := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem gs_rights (l : Law) : RightsTest (gs g u hg hu free) l := rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl

theorem gs_not_prefers {l l' : Law} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∑ s : Fin 3, ∑ b : Fin 5, φ (g l s b - u l s b) < ∑ s : Fin 3, ∑ b : Fin 5, φ (g l' s b - u l' s b)) :
    ¬ PrefersP (gs g u hg hu free) ((gs g u hg hu free).welfare l) ((gs g u hg hu free).welfare l') := by
  intro hp
  obtain ⟨T, hT⟩ := (hp.apply φ hφ).exists
  rw [gs_value, gs_value] at hT
  exact absurd hT (not_le.2 h)

end Gs

def row (p q r : ℝ) : Fin 3 → Fin 5 → ℝ := fun _ b => if b = 0 then p else if b = 1 then q else r

theorem row_nonneg {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (s : Fin 3) (b : Fin 5) : 0 ≤ row p q r s b := by
  unfold row; split_ifs <;> assumption

def g1 (l : Bool) : Fin 3 → Fin 5 → ℝ := if l then row 8 8 8 else row 10 7 8

def u1 (l : Bool) : Fin 3 → Fin 5 → ℝ := if l then row 0 0 0 else row 1 0 0

theorem g1_nonneg (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ g1 l s b := by
  cases l <;> exact row_nonneg (by norm_num) (by norm_num) (by norm_num) s b

theorem u1_nonneg (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ u1 l s b := by
  cases l <;> exact row_nonneg (by norm_num) (by norm_num) (by norm_num) s b

noncomputable abbrev c1 : Contract world := gs g1 u1 g1_nonneg u1_nonneg fun _ _ => True

theorem line_is_not_enough (compt : Fin 3 → Fin 5 → Prop) :
    (∀ l s b, 5 ≤ g1 l s b) ∧ (∃ d σ, Step1Goods.Deprivation c1 g1 d σ 5) ∧ (∀ l c y, c1.free l c y) ∧
      Floor c1 0 true ∧ Floor c1 0 false ∧ OrderOfDecision c1 id {true, false} compt 0 = {true} := by
  have hs : Spares c1 true false := by
    refine ⟨fun s x => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩
    · show u1 true s x ≤ u1 false s x
      fin_cases x <;> norm_num [u1, row]
    · show u1 true _ _ < u1 false _ _
      norm_num [u1, row]
  have h1 : Floor c1 0 true := fun s x => by
    show (0 : ℝ) ≤ g1 true s x - u1 true s x
    fin_cases x <;> norm_num [g1, u1, row]
  have h2 : Floor c1 0 false := fun s x => by
    show (0 : ℝ) ≤ g1 false s x - u1 false s x
    fin_cases x <;> norm_num [g1, u1, row]
  refine ⟨fun l s b => ?_, deprivation_always c1 g1 5, fun _ _ _ => trivial, h1, h2, ?_⟩
  · cases l <;> fin_cases b <;> norm_num [g1, row]
  · refine (plain_spares hs (fun _ _ => trivial) (iff_of_true (gs_rights _) (gs_rights _))
      (gs_not_prefers (chooser_min 8) ?_)).1 (Or.inl h1)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [g1, u1, row, Fin.ext_iff, min_def]

def g2 (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if l = true ∧ b = 2 then 6 else 5

def u2 (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if l = true ∧ b = 2 then 1 else 0

theorem g2_nonneg (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ g2 l s b := by unfold g2; split_ifs <;> norm_num

theorem u2_nonneg (l : Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ u2 l s b := by unfold u2; split_ifs <;> norm_num

def fr2 (l : Bool) (b : Fin 5) : Prop := b = 0 ∨ b = 1 → l = true

noncomputable abbrev c2 : Contract world := gs g2 u2 g2_nonneg u2_nonneg fr2

theorem split_needed (t : ℝ) (compt : Fin 3 → Fin 5 → Prop) :
    FreedomTest c2 compt false ∧ Spares c2 false true ∧ (∀ c y, c2.free true c y) ∧
      OrderOfDecision c2 id {false, true} compt t = {false, true} := by
  have hw : c2.welfare true = c2.welfare false := by
    funext s b
    show g2 true s b - u2 true s b = g2 false s b - u2 false s b
    unfold g2 u2; split_ifs <;> simp_all <;> norm_num
  have hF : FreedomTest c2 compt false := by
    intro c y hc l _ he
    exfalso
    have hl : l = true := by
      cases l
      · exact absurd he.frees hc
      · rfl
    subst hl
    have h0 : ¬ c2.free false (0 : Fin 5) () := fun h => absurd (h (Or.inl rfl)) (by decide)
    have h1 : ¬ c2.free false (1 : Fin 5) () := fun h => absurd (h (Or.inr rfl)) (by decide)
    by_cases e : (0 : Fin 5) = c
    · subst e
      exact h1 ((he.free_else (1 : Fin 5) () fun h => absurd h.1 (by decide)).1 fun _ => rfl)
    · exact h0 ((he.free_else (0 : Fin 5) () fun h => e h.1).1 fun _ => rfl)
  have hs : Spares c2 false true := by
    refine ⟨fun s x => ?_, (0 : Fin 3), (2 : Fin 5), ?_⟩
    · show u2 false s x ≤ u2 true s x
      fin_cases x <;> norm_num [u2, Fin.ext_iff]
    · show u2 false (0 : Fin 3) (2 : Fin 5) < u2 true (0 : Fin 3) (2 : Fin 5)
      norm_num [u2]
  have hfb : ∀ c y, c2.free true c y := fun _ _ _ => rfl
  refine ⟨hF, hs, hfb, ?_⟩
  have sa : SufferingTest c2 id {false, true} false := OrdinalSuffering.suff_pass_pref hs.superior.1
  have sb : SufferingTest c2 id {false, true} true := by
    intro l' _ _
    show PrefersP c2 (c2.welfare true) (c2.welfare l')
    have e : c2.welfare l' = c2.welfare true := by
      cases l'
      · exact hw.symm
      · rfl
    rw [e]; exact Eventually.of_forall fun T φ _ => le_rfl
  have hfl : Floor c2 t false ↔ Floor c2 t true := by unfold Floor; rw [hw]
  exact (last_decides (iff_of_true sa sb) (iff_of_true hF (freedomTest_of_free _ hfb))
    (iff_of_true (gs_rights _) (gs_rights _))).1 hfl

def g3 (l : Bool) : Fin 3 → Fin 5 → ℝ := if l then row 3 9 9 else row 10 9 9

theorem floor_not_from_spares :
    ∃ C : Contract world, ∃ a b : C.Law, Spares C a b ∧ Floor C 5 b ∧ ¬ Floor C 5 a := by
  refine ⟨gs g3 u1 (fun l s b => ?_) u1_nonneg fun _ _ => True, true, false, ⟨fun s x => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩,
    fun s x => ?_, fun h => ?_⟩
  · cases l <;> exact row_nonneg (by norm_num) (by norm_num) (by norm_num) s b
  · show u1 true s x ≤ u1 false s x
    fin_cases x <;> norm_num [u1, row]
  · show u1 true _ _ < u1 false _ _
    norm_num [u1, row]
  · show (5 : ℝ) ≤ g3 false s x - u1 false s x
    fin_cases x <;> norm_num [g3, u1, row]
  · have : (5 : ℝ) ≤ g3 true (0 : Fin 3) (0 : Fin 5) - u1 true (0 : Fin 3) (0 : Fin 5) := h (0 : Fin 3) (0 : Fin 5)
    norm_num [g3, u1, row] at this

open SmallTable BareStepOneModels

theorem only_is_stronger : ProvisionsComplete (mk (three 1) fr3) ∧
    ¬ ∀ p x, ¬ (mk (three 1) fr3).free 0 p x → ∀ l ∈ (mk (three 1) fr3).feasible, ExactLift (mk (three 1) fr3) 0 p x l → l = 1 := by
  constructor
  · intro l₁ _ l₂ _ h
    have h0 := h.free_eq (0 : Fin 5) ()
    have h0' : (l₁ ≠ 0) ↔ (l₂ ≠ 0) := by
      constructor
      · exact fun h1 => h0.1 (fun _ => h1) rfl
      · exact fun h1 => h0.2 (fun _ => h1) rfl
    have key : ∀ l : Fin 3, l ≠ 0 → three 1 l = lev 1 0 := fun l hl => by
      unfold three; rw [ite_eq_right hl]; split_ifs <;> rfl
    show three 1 l₁ = three 1 l₂
    by_cases e : l₁ = 0
    · have e2 : l₂ = 0 := by by_contra hn; exact h0'.2 hn e
      rw [e, e2]
    · rw [key l₁ e, key l₂ (h0'.1 e)]
  · intro h
    exact absurd (h (0 : Fin 5) () bound3 2 (Set.mem_univ _) (lift3 (by decide))) (by decide)

noncomputable def ml (k : ℝ) : Option ℝ → Fin 3 → Fin 5 → ℝ
  | none => lev 0 2
  | some v => lev (max 0 (min v k)) 0

def frm (l : Option ℝ) (b : Fin 5) : Prop := b = 0 → l ≠ none

theorem many_lifts {k : ℝ} (hk : 0 ≤ k) (compt : Fin 3 → Fin 5 → Prop) :
    (FreedomTest (mk (ml k) frm) compt none ↔ k < 2) ∧ (k < 2 → FreeingLowers (mk (ml k) frm) compt none) ∧
      (0 < k → ¬ ProvisionsComplete (mk (ml k) frm)) := by
  have hlift : ∀ v : ℝ, ExactLift (mk (ml k) frm) none (0 : Fin 5) () (some v) := fun v =>
    ⟨fun _ => by simp, fun _ _ hn => iff_of_true (fun h => absurd ⟨h, rfl⟩ hn) fun h => absurd ⟨h, rfl⟩ hn, fun _ _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hb : ¬ (mk (ml k) frm).free none (0 : Fin 5) () := fun h => h rfl rfl
  have low : k < 2 → FreeingLowers (mk (ml k) frm) compt none := by
    intro h2 c y hc l _ he
    have hc0 : c = (0 : Fin 5) := by
      by_contra hn; exact hc fun e => absurd e hn
    subst hc0
    cases l with
    | none => exact absurd he.frees hb
    | some v =>
      refine ⟨fun s _ => ?_, value_lt ?_⟩
      · show lev 0 2 s 0 ≤ lev (max 0 (min v k)) 0 s 0
        simp [lev]
      · show ∑ s : Fin 3, ∑ b : Fin 5, id (lev (max 0 (min v k)) 0 s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b)
        rw [lev_sum, lev_sum]; simp only [id]
        have : max 0 (min v k) < 2 := max_lt (by norm_num) ((min_le_right _ _).trans_lt h2)
        linarith
  refine ⟨⟨fun h => ?_, fun h => passes (low h)⟩, low, fun h0 hP => ?_⟩
  · by_contra h2
    refine fails ⟨(0 : Fin 5), (), hb, some k, Set.mem_univ _, hlift k, Eventually.of_forall fun T => ?_⟩ h
    rw [SmallTable.value_eq, SmallTable.value_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, id (lev 0 2 s b) ≤ ∑ s : Fin 3, ∑ b : Fin 5, id (lev (max 0 (min k k)) 0 s b)
    rw [lev_sum, lev_sum, min_self, max_eq_right hk]; simp only [id]; linarith [not_lt.1 h2]
  · have := ExactLift.welfare_eq _ hP (Set.mem_univ _) (Set.mem_univ _) (hlift k) (hlift 0)
    have e0 : lev (max 0 (min k k)) 0 (0 : Fin 3) 0 = lev (max 0 (min 0 k)) 0 (0 : Fin 3) 0 :=
      congrFun (congrFun this (0 : Fin 3)) (0 : Fin 5)
    simp [lev, hk] at e0
    exact absurd e0 h0.ne'

def ur (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l.1 then 1 else 0) else if b = 1 then (if l.1 then 0 else 2) else if b = 2 then (if l.2 then 1 else 0) else 0

def fru (l : Bool × Bool) (b : Fin 5) : Prop := b = 0 → l.1 = true

theorem ur_sum (l : Bool × Bool) : ∑ s : Fin 3, ∑ b : Fin 5, ur l s b =
    3 * ((if l.1 then 1 else 2) + if l.2 then 1 else 0) := by
  obtain ⟨x, y⟩ := l
  cases x <;> cases y <;> simp only [Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num [ur]

theorem unrecorded (compt : Fin 3 → Fin 5 → Prop) :
    ¬ FreedomTest (mk ur fru) compt (false, false) ∧ ¬ StruckLift.FreedomTestS (mk ur fru) compt (false, false) ∧
      FreedomAt (mk ur fru) compt (fun _ _ => (true, false)) (false, false) := by
  have hb : ¬ (mk ur fru).free (false, false) (0 : Fin 5) () := fun h => absurd (h rfl) (by decide)
  have hF : ¬ FreedomTest (mk ur fru) compt (false, false) := by
    refine fails ⟨(0 : Fin 5), (), hb, (true, true), Set.mem_univ _,
      ⟨fun _ => rfl, fun _ _ hn => iff_of_true (fun h => absurd ⟨h, rfl⟩ hn) fun h => absurd ⟨h, rfl⟩ hn, fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩, Eventually.of_forall fun T => ?_⟩
    rw [SmallTable.value_eq, SmallTable.value_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, ur (false, false) s b ≤ ∑ s : Fin 3, ∑ b : Fin 5, ur (true, true) s b
    rw [ur_sum, ur_sum]; norm_num
  refine ⟨hF, fun h => hF (StruckLift.freedomTest_of_S h), at_passes fun p x hx _ => ⟨fun s _ => ?_, value_lt ?_⟩⟩
  · have hp : p = (0 : Fin 5) := by
      by_contra hn; exact hx fun e => absurd e hn
    subst hp
    show ur (false, false) s 0 ≤ ur (true, false) s 0
    norm_num [ur]
  · show ∑ s : Fin 3, ∑ b : Fin 5, ur (true, false) s b < ∑ s : Fin 3, ∑ b : Fin 5, ur (false, false) s b
    rw [ur_sum, ur_sum]; norm_num

end Lex.BareStepOneMore
