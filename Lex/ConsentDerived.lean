import Lex.PaternalismInfo
import Lex.Animals

namespace Lex
namespace ConsentDerived

open Contract Filter Finset

variable {W : World} {C : Contract W}

def noConsent (C : Contract W) : Contract W :=
  { C with consents := fun _ _ _ => False, consents_party := fun _ _ _ h => h.elim }

theorem superior_noConsent (l l' : C.Law) : (noConsent C).Superior l l' ↔ C.Superior l l' := Iff.rfl

theorem justified_noConsent (l : C.Law) : (noConsent C).Justified l ↔ C.Justified l := Iff.rfl

def SelfRegarding (C : Contract W) (b : W.Being) (l l' : C.Law) : Prop :=
  ∀ s c, c ≠ b → C.welfare l s c = C.welfare l' s c

theorem SelfRegarding.symm {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') : SelfRegarding C b l' l :=
  fun s c hc => (h s c hc).symm

def OwnDominates (C : Contract W) (b : W.Being) (l l' : C.Law) : Prop :=
  ∀ φ, Chooser φ → expect C φ l' b ≤ expect C φ l b

theorem expect_eq_of_ne {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') {c : W.Being} (hc : c ≠ b)
    (φ : ℝ → ℝ) : expect C φ l c = expect C φ l' c := by
  unfold Contract.expect
  exact Finset.sum_congr rfl fun s _ => by rw [h s c hc]

theorem value_sub {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') (φ : ℝ → ℝ) {T : ℕ}
    (hT : W.gen b ≤ T) :
    C.value T φ l - C.value T φ l' = C.chance b * (expect C φ l b - expect C φ l' b) := by
  rw [Contract.value_eq (C := C), Contract.value_eq (C := C), ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem b (W.mem_upto.2 hT)]
  · ring
  · intro c _ hc
    rw [expect_eq_of_ne h hc]
    exact sub_self _

theorem prefers_iff_own {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') :
    C.Prefers l l' ↔ OwnDominates C b l l' := by
  constructor
  · intro hp φ hφ
    obtain ⟨T, hT, hge⟩ := ((hp.apply φ hφ).and (eventually_ge_atTop (W.gen b))).exists
    have e := value_sub h φ hge
    have hc := C.chance_pos b
    by_contra hn
    push Not at hn
    have : C.chance b * (expect C φ l b - expect C φ l' b) < 0 :=
      mul_neg_of_pos_of_neg hc (by linarith)
    linarith
  · intro hd
    refine Contract.prefers_of_expect (C := C) fun φ hφ c => ?_
    by_cases hc : c = b
    · rw [hc]; exact hd φ hφ
    · exact (expect_eq_of_ne h hc φ).ge

theorem superior_iff_own {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') :
    C.Superior l l' ↔ OwnDominates C b l l' ∧ ∃ φ, Chooser φ ∧ expect C φ l' b < expect C φ l b := by
  constructor
  · rintro ⟨hp, φ, hφ, hs⟩
    refine ⟨(prefers_iff_own h).1 hp, φ, hφ, ?_⟩
    obtain ⟨T, hT, hge⟩ := (hs.and (eventually_ge_atTop (W.gen b))).exists
    have e := value_sub h φ hge
    have hc := C.chance_pos b
    by_contra hn
    push Not at hn
    have : C.chance b * (expect C φ l b - expect C φ l' b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
    linarith
  · rintro ⟨hd, φ, hφ, hs⟩
    refine ⟨(prefers_iff_own h).2 hd, φ, hφ, (eventually_ge_atTop (W.gen b)).mono fun T hT => ?_⟩
    have e := value_sub h φ hT
    have : 0 < C.chance b * (expect C φ l b - expect C φ l' b) :=
      mul_pos (C.chance_pos b) (by linarith)
    linarith

theorem not_superior_of_util {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l')
    (hu : expect C id l' b < expect C id l b) : ¬ C.Superior l' l := fun hs =>
  absurd ((superior_iff_own h.symm).1 hs).1 fun hd => absurd (hd id chooser_id) (not_le.2 hu)

def Excused (C : Contract W) (l l' : C.Law) : Prop := C.Prefers l l'

def CoherentProtects (C : Contract W) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, VSuperior C l' l → Excused C l l'

theorem excused_never_of_equal_goods {l l' : C.Law} (g : ℝ)
    (hg : ∀ k ∈ ({l, l'} : Set C.Law), ∀ s b, C.welfare k s b = g - C.suffering k s b)
    (hs : VSuperior C l' l) : ¬ Excused C l l' := by
  obtain ⟨-, φ, hφ, hlt⟩ := hs
  intro hp
  have hφ' : Chooser fun z => φ (-g + z) := by
    refine ⟨fun x y hxy => hφ.1 (by linarith), ?_⟩
    have := hφ.2.comp_affineMap (AffineMap.const ℝ ℝ (-g) +ᵥ AffineMap.id ℝ ℝ)
    simpa [Function.comp_def, add_comm] using this
  have key : ∀ k ∈ ({l, l'} : Set C.Law), ∀ T,
      C.value T (fun z => φ (-g + z)) k = valueP C T φ (negS C k) := by
    intro k hk T
    unfold Contract.value valueP negS
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hg k hk s b]
    show _ * φ (-g + (g - C.suffering k s b)) = _ * φ (-C.suffering k s b)
    rw [show -g + (g - C.suffering k s b) = -C.suffering k s b by ring]
  obtain ⟨T, h1, h2⟩ := ((hp.apply _ hφ').and hlt).exists
  rw [key l (by simp) T, key l' (by simp) T] at h1
  linarith

theorem coherentProtects_of_veiled_noConsent {l : C.Law} (h : ∀ l' ∈ C.feasible, ¬ VSuperior C l' l) :
    CoherentProtects C l :=
  fun l' hl' hs => (h l' hl' hs).elim

theorem coherentProtects_of_superior {l : C.Law}
    (h : ∀ l' ∈ C.feasible, VSuperior C l' l → C.Superior l l') : CoherentProtects C l :=
  fun l' hl' hs => (h l' hl' hs).1

section Valid

open PaternalismInfo

variable {lC lL : C.Law} {b : W.Being}

theorem _root_.Lex.PaternalismInfo.Delegation.selfRegarding (D : Delegation C lC lL b) : SelfRegarding C b lL lC :=
  fun s c hc => (D.others s c hc).symm

theorem consent_excused (D : Delegation C lC lL b) (hg : D.Garbled) (hall : ∀ φ, Chooser φ → D.OwnOptimal φ) :
    Excused C lL lC :=
  D.prefers_of_delegation hg hall

theorem consent_not_rejected (D : Delegation C lC lL b) (hg : D.Garbled) (ho : D.OwnOptimal id)
    (hs : expect C id lC b < expect C id lL b) : ¬ C.Superior lC lL :=
  D.curtailment_not_superior hg ho hs

end Valid

theorem risk_not_unanimous {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') {w₀ : ℝ}
    (hsure : ∀ s, C.welfare l' s b = w₀) {s₀ : C.State} (hdown : C.welfare l s₀ b < w₀) : ¬ Excused C l l' := by
  intro hp
  have hd := (prefers_iff_own h).1 hp _ (chooser_min w₀)
  have h1 : expect C (fun x => min x w₀) l' b = ∑ s ∈ C.states, C.prob s * w₀ := by
    unfold Contract.expect
    exact Finset.sum_congr rfl fun s _ => by simp only [hsure s, min_self]
  have h2 : expect C (fun x => min x w₀) l b < ∑ s ∈ C.states, C.prob s * w₀ := by
    unfold Contract.expect
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    show min _ w₀ < w₀
    rw [min_eq_left hdown.le]
    exact hdown
  linarith

theorem risky_consent_split {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') {w₀ : ℝ}
    (hsure : ∀ s, C.welfare l' s b = w₀) {s₀ : C.State} (hdown : C.welfare l s₀ b < w₀)
    (hu : expect C id l' b < expect C id l b) :
    ¬ C.Superior l l' ∧ ¬ C.Superior l' l ∧ ¬ Excused C l l' :=
  ⟨fun hs => risk_not_unanimous h hsure hdown hs.1, not_superior_of_util h hu, risk_not_unanimous h hsure hdown⟩

theorem risk_model_split (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lC lL : C.Law), C.Justified lC ∧ C.Justified lL ∧
      ¬ Excused C lL lC ∧ ¬ Excused C lC lL := by
  obtain ⟨C, lC, lL, -, -, hU, hM, hJC, hJL⟩ := RankedRules.Models.risk_boundary (kd := kd) (hna := hna)
  refine ⟨C, lC, lL, hJC, hJL, fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨T, hT⟩ := (hp.apply _ (chooser_min 0)).exists
    exact absurd hT (not_le.2 (hM T))
  · obtain ⟨T, hT⟩ := (hp.apply _ chooser_id).exists
    exact absurd hT (not_le.2 (hU T))

theorem not_excused_of_own_lt {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l')
    (hlt : expect C id l b < expect C id l' b) : ¬ Excused C l l' := fun hp =>
  absurd ((prefers_iff_own h).1 hp id chooser_id) (not_le.2 hlt)

theorem coerced_not_justified {b : W.Being} {l l' : C.Law} (h : SelfRegarding C b l l') (hl' : l' ∈ C.feasible)
    (hd : OwnDominates C b l' l) (hlt : expect C id l b < expect C id l' b) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' ((superior_iff_own h.symm).2 ⟨hd, id, chooser_id, hlt⟩)

theorem stepSuffering_justified {l : C.Law} (h : l ∈ stepSuffering C {k | C.Justified k}) : C.Justified l :=
  filterOr_subset _ _ h

noncomputable def valueEA (C : Contract W) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ c ∈ W.upto T, C.chance c * φ (C.expWelfare l c)

theorem exante_prefers {lC lL : C.Law} {b : W.Being} (D : PaternalismInfo.Delegation C lC lL b)
    (hg : D.Garbled) (ho : D.OwnOptimal id) {φ : ℝ → ℝ} (hφ : Monotone φ) (T : ℕ) :
    valueEA C T φ lC ≤ valueEA C T φ lL := by
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos c).le
  by_cases hc : c = b
  · rw [hc]; exact hφ (D.expWelfare_le hg ho)
  · have e : C.expWelfare lC c = C.expWelfare lL c := by
      unfold Contract.expWelfare
      exact Finset.sum_congr rfl fun s _ => by rw [D.others s c hc]
    rw [e]

section Proxy

open PaternalismInfo

variable {lC lL : C.Law} {b : W.Being}

theorem proxy_excused (D : Delegation C lC lL b) (hg : D.Garbled) (hall : ∀ φ, Chooser φ → D.OwnOptimal φ) :
    Excused C lL lC :=
  consent_excused D hg hall

theorem proxy_conflict_not_excused (D : Delegation C lC lL b)
    (hlt : expect C id lL b < expect C id lC b) : ¬ Excused C lL lC :=
  not_excused_of_own_lt D.selfRegarding hlt

theorem vet_excused (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Excused (Animals.M.m5 α hα0 hα1) false true :=
  (Animals.M.vet_model_veiled α hα0 hα1).2.2.1

theorem vet_coherent (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    CoherentProtects (Animals.M.m5 α hα0 hα1) false ∧ ¬ Contract.VeiledProtects (Animals.M.m5 α hα0 hα1) false := by
  refine ⟨fun l' _ hs => ?_, (Animals.M.vet_model_veiled α hα0 hα1).1⟩
  cases l'
  · exact (vSuperior_irrefl _ hs).elim
  · exact vet_excused α hα0 hα1

end Proxy

end ConsentDerived
end Lex
