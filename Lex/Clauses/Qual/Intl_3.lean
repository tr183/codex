import Lex.International
import Lex.Freedom
import Lex.IntlGaps
import Lex.Immigration
import Lex.HumanRights
import Lex.CriminalProcedure
import Lex.Step1DefaultsB
import Lex.Polities
import Lex.Lineages
import Lex.Bottlenecks
import Lex.Cyberspace

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Intl

open Classical

section I4

variable {W : World}

def I4_2 (C : Contract W) : Prop :=
  (∀ (L : Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
      (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c) →
      (∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
      (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬ C.ExAnteFreedom L.competent L.lift l) ∧
    ∀ (l l' : C.Law) (b : W.Being), C.Justified l → l' ∈ C.feasible → (∀ s, C.welfare l s b ≤ C.welfare l' s b) →
      (∃ s, C.welfare l s b < C.welfare l' s b) → ∃ s c, c ≠ b ∧ C.welfare l' s c < C.welfare l s c

theorem I4_2_iff (C : Contract W) : I4_2 C ↔ True :=
  iff_true_intro ⟨fun L _ _ _ hx hf ho hs hg => International.restriction_rejected L hx hf ho hs hg,
    fun _ _ _ hl hf hs hg => International.Justified.restriction_protects hl hf hs hg⟩

def I4_3 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ), (∃ l' ∈ Contract.cascadeSuffering C, Contract.WeighedFreedomStrict C I.competent I.lift l') →
    ∀ (l : C.Law), l ∈ Contract.Cascade C I t → ∀ (b : W.Being) (x : W.Liberty), ¬ C.free l b x →
      I.lift l b x ∈ C.feasible → (∀ s, C.welfare l s b ≤ C.welfare (I.lift l b x) s b) →
      ∀ᶠ T in Filter.atTop, C.chance b * (C.expWelfare (I.lift l b x) b - C.expWelfare l b) <
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare (I.lift l b x) c)

theorem I4_3_iff (C : Contract W) : I4_3 C ↔ True :=
  iff_true_intro fun I _ hex _ hl _ _ hx hf hsov => International.cascade_movement_strict I hex hl hx hf hsov

def I4_4 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (T : ℕ) (gain : ℝ) (loss : W.Being → ℝ), (∀ c ∈ (W.upto T).erase b, C.chance c = C.chance b) →
    (C.chance b * gain ≤ ∑ c ∈ (W.upto T).erase b, C.chance c * loss c ↔
      gain ≤ ∑ c ∈ (W.upto T).erase b, loss c)

theorem I4_4_iff (C : Contract W) : I4_4 C ↔ True :=
  iff_true_intro fun _ _ gain loss hc => International.migration_persons gain loss hc

def I4_5 (C : Contract W) : Prop :=
  ∀ (m r : W.Being), W.actor m → W.actor r → ∀ A B : ℝ,
    ∑ s ∈ C.states, C.prob s * (if C.bad s m then A else B) = ∑ s ∈ C.states, C.prob s * (if C.bad s r then A else B)

theorem I4_5_iff (C : Contract W) (hE : C.EqualBadChance) : I4_5 C ↔ True :=
  iff_true_intro fun _ _ hm hr A B => International.mover_risk_same hE hm hr A B

def I4_6 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty), (∀ s, compt s b) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) →
    (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬ C.ExAnteFreedom compt lift l

theorem I4_6_iff (C : Contract W) : I4_6 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hb hx hf ho hg => Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf ho hg

def I4_7 (C : Contract W) : Prop :=
  ∀ (V : IntlGaps.TaskVariants C), IntlGaps.Covers V → ∀ (Lv : Levels C) (l : C.Law),
    C.SubsidiaryCapable Lv.move Lv.can l → ∀ (t : C.Task) (M : Set W.Being),
    (∀ m ∈ M, ∃ lR ∈ C.feasible, ∃ lF ∈ C.feasible, V.differ t lR lF ∧ ∃ s, C.welfare lR s m < C.welfare lF s m) →
    M ⊆ C.scope (C.assigned l t)

theorem I4_7_iff (C : Contract W) : I4_7 C ↔ True :=
  iff_true_intro fun V hV Lv _ hP4 _ _ hM => IntlGaps.movers_in_scope V hV Lv hP4 hM

end I4

section I84

def I84_3s (θ t : ℝ) : Prop := ∀ π : ℝ, t < π → θ < π

theorem I84_3s_iff (θ t : ℝ) : I84_3s θ t ↔ θ ≤ t := Immigration.screen_safe_iff

variable {W : World}

def I84_3o (C : Contract W) : Prop :=
  ∀ (lF lK : C.Law) (b : W.Being), PersonalRights.ConductSuffices C lF lK b → lK ∈ C.feasible → ¬ C.Justified lF

theorem I84_3o_iff (C : Contract W) : I84_3o C ↔ True :=
  iff_true_intro fun _ _ _ h hK => HumanRights.exclusion_by_status_rejected h hK

def I84_4 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Reform C l l'), R.Progressive → ∀ (case : W.Being → ℝ),
    (∀ b ∈ R.parties, 0 ≤ case b) → ∀ (e₀ e₁ : ℝ),
    (∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b) →
    e₁ ≤ e₀ → R.burden < (e₀ - e₁) * R.stake case → C.Superior l' l

theorem I84_4_iff (C : Contract W) : I84_4 C ↔ True :=
  iff_true_intro fun _ _ R hp _ hc _ _ h he hlt => Immigration.removal_hearing_superior R hp hc h he hlt

def I84_5 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (s : C.State) (b : W.Being), l' ∈ C.feasible → C.suffering l' s b < C.suffering l s b →
    ¬ C.consents l s b → C.expWelfare l b < C.expWelfare l' b →
    (∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) → ¬ Contract.ProtectsExAnte C l

theorem I84_5_iff (C : Contract W) : I84_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ hl' hless hnc hexp hno => HumanRights.return_fails_step0 hl' hless hnc hexp hno

end I84

section I85

variable {W : World}

def I85_1 (C : Contract W) : Prop :=
  ∀ (L : Contract.Ledger C) (lBail lDet : C.Law), lBail ∈ C.feasible → C.act lBail = C.act lDet →
    (∀ s b, L.burden lBail s b ≤ L.burden lDet s b) → (∀ s b, L.receipt lDet s b ≤ L.receipt lBail s b) →
    (∃ s b, L.burden lBail s b < L.burden lDet s b) → ¬ C.Justified lDet

theorem I85_1_iff (C : Contract W) : I85_1 C ↔ True :=
  iff_true_intro fun L _ _ hl hact hb hr hlt => CriminalProcedure.detention_not_justified L hl hact hb hr hlt

def I85_1d (C : Contract W) : Prop :=
  ∀ (m r : W.Being), W.actor m → W.actor r → ∀ A B : ℝ,
    ∑ s ∈ C.states, C.prob s * (if C.bad s m then A else B) = ∑ s ∈ C.states, C.prob s * (if C.bad s r then A else B)

theorem I85_1d_iff (C : Contract W) (hE : C.EqualBadChance) : I85_1d C ↔ True :=
  iff_true_intro fun _ _ hm hr A B => International.mover_risk_same hE hm hr A B

def I85_3c (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (R : Courts.Transfer C l l'), R.Progressive → R.levy ≤ R.relief → 0 < R.relief → C.Superior l' l

theorem I85_3c_iff (C : Contract W) : I85_3c C ↔ True :=
  iff_true_intro fun _ _ R hp h hr => CriminalProcedure.compensation_superior R hp h hr

end I85

section I85b

open Suffering in

def I85_3k : Prop :=
  ∀ (M : Step1DefaultsB.SMData) (I : Institutions (contract M.spec)) (t : ℝ),
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true})

theorem I85_3k_iff : I85_3k ↔ True :=
  iff_true_intro fun M I t => Step1DefaultsB.I85_3_child M I t

end I85b

section I86

variable {W : World}

def I86_1 (C : Contract W) : Prop :=
  ∀ (L : Contract.Ledger C) (lS lR : C.Law), lS ∈ C.feasible → C.act lS = C.act lR →
    (∀ s b, L.burden lS s b ≤ L.burden lR s b) → (∀ s b, L.receipt lR s b ≤ L.receipt lS s b) →
    (∃ s b, L.burden lS s b < L.burden lR s b) → ¬ C.Justified lR

theorem I86_1_iff (C : Contract W) : I86_1 C ↔ True :=
  iff_true_intro fun L _ _ hl hact hb hr hlt => Immigration.crimmigration_not_justified L hl hact hb hr hlt

end I86

section I87

variable {W : World}

def I87_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lF lC : C.Law) (N : Finset ι) (v e : ι → ℝ),
    Contract.SharesGain C G lF lC → Contract.Surplus C G k0 lF (Immigration.admitSurplus N v e) →
    Contract.Surplus C G k0 lC (Immigration.chargeSurplus N v e) →
    (∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) → ∀ i ∈ N, v i < e i → ¬ C.Justified lF

theorem I87_1_iff (C : Contract W) [Nonempty C.State] : I87_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hS hF hC hout _ hi hv =>
    Immigration.free_entry_not_justified_of_sharesGain hS hF hC hout hi hv

def I87_2 (C : Contract W) [Nonempty C.State] : Prop :=
  (∀ (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lQ lC : C.Law) (N S : Finset ι) (v e : ι → ℝ),
      Contract.SharesGain C G lQ lC → Contract.Surplus C G k0 lQ (Immigration.admitSurplus S v e) →
      Contract.Surplus C G k0 lC (Immigration.chargeSurplus N v e) →
      (∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) → S ⊆ N → ∀ i ∈ N, i ∉ S → e i < v i →
      ¬ C.Justified lQ) ∧
    ∀ (G : Finset W.Being) (lq : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being)
      (t : C.State → ℝ) (e : C.State → W.Being → ℝ), Space.Race C G lq base V c win t e →
      ∀ la : C.Law, la ∈ C.feasible → (∀ s b, b ∈ G → base b < C.welfare la s b) →
      (∀ s b, b ∉ G → C.welfare lq s b ≤ C.welfare la s b) → ¬ C.Justified lq

theorem I87_2_iff (C : Contract W) [Nonempty C.State] : I87_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ _ _ _ _ hSG hQ hC hout hS _ hi hiS hv =>
      Immigration.quota_not_justified_of_sharesGain hSG hQ hC hout hS hi hiS hv,
    fun _ _ _ _ _ _ _ _ hR _ hla hgain hout => Immigration.queue_not_justified hR hla hgain hout⟩

def I87_2u (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lE lU : C.Law), Contract.stepChecks C I {l | C.Justified l} = {lE, lU} →
    Contract.EqualRightsAmong C (Contract.Alike C lE) lE → ¬ Contract.EqualRightsAmong C (Contract.Alike C lU) lU →
    C.Cascade I t = {lE}

theorem I87_2u_iff (C : Contract W) : I87_2u C ↔ True :=
  iff_true_intro fun _ _ _ _ h3 hE hU => SettledFamilies.rights_settles h3 hE hU

def I87_3 : Prop :=
  (∀ A v c : ℝ, A < c → c < v → ¬ Immigration.EntersUpfront A v c ∧ Immigration.EntersDeferred v c) ∧
    ∀ A v c : ℝ, Immigration.EntersUpfront A v c → Immigration.EntersDeferred v c

theorem I87_3_iff : I87_3 ↔ True :=
  iff_true_intro ⟨fun _ _ _ hA hv => Immigration.upfront_excludes_poor hA hv,
    fun _ _ _ h => Immigration.deferred_of_upfront h⟩

def I87_4 (C : Contract W) : Prop :=
  ∀ (lB lK : C.Law) (b : W.Being), lK ∈ C.feasible → Contract.Unharmed C lB lK b →
    (∀ s, C.welfare lB s b ≤ C.welfare lK s b) → (∃ s, C.welfare lB s b < C.welfare lK s b) → ¬ C.Justified lB

theorem I87_4_iff (C : Contract W) : I87_4 C ↔ True :=
  iff_true_intro fun _ _ _ hK hu hself hgain => Polities.charge_beats_ban hK hu hself hgain

end I87

section I88

variable {W : World}

def I88_1 (C : Contract W) : Prop :=
  ∀ (o a : W.Being) (lT lP : C.Law), o ≠ a → C.chance o = C.chance a → lP ∈ C.feasible →
    (∀ s, C.welfare lT s a ≤ C.welfare lP s o ∧ C.welfare lT s a ≤ C.welfare lP s a) →
    (∀ s, C.welfare lT s o + C.welfare lT s a ≤ C.welfare lP s o + C.welfare lP s a) →
    (∀ s b, b ≠ o → b ≠ a → C.welfare lT s b ≤ C.welfare lP s b) →
    (∃ s, C.welfare lT s o + C.welfare lT s a < C.welfare lP s o + C.welfare lP s a) → ¬ C.Justified lT

theorem I88_1_iff (C : Contract W) : I88_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ hne hch hlP hlow htot hrest hlt =>
    Immigration.tied_not_justified hne hch hlP hlow htot hrest hlt

def I88_2 : Prop := ∀ (g : ℕ → ℝ), Tendsto g atTop atTop → ∀ P : ℝ, ∀ᶠ t in atTop, P < g t

theorem I88_2_iff : I88_2 ↔ True :=
  iff_true_intro fun _ hg P => Immigration.settle_eventually hg P

end I88

section I7

variable {W : World}

def I7_2 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (P : Finset Place), (∀ c, W.lineage c = W.lineage b → W.place c ∈ P) →
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b)

theorem I7_2_iff (C : Contract W) : I7_2 C ↔ True :=
  iff_true_intro fun b P hP => Lineages.distributed_copies (C := C) b P hP

def I7_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being), W.actor x → W.actor y → ∀ (lx ly : C.Law) (g H : ℝ),
    (∀ s b, C.welfare lx s b = if C.bad s x then g - H else g) →
    (∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) → ∀ (T : ℕ) (φ : ℝ → ℝ),
    C.value T φ lx = C.value T φ ly

theorem I7_3_iff (C : Contract W) (hE : C.EqualBadChance) : I7_3 C ↔ True :=
  iff_true_intro fun _ _ hx hy _ _ _ _ hlx hly T φ => Bottlenecks.kind_rules_alike hE hx hy hlx hly T φ

def I7_4 (C : Contract W) : Prop :=
  (∀ (n : ℕ), 2 ≤ n → ∀ κ : ℝ, 0 < κ → (∑ _j : Fin n, κ) = n * κ ∧ κ < n * κ) ∧
    ∀ (K : Type) [DecidableEq K] (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law)
      (s : C.State) (κ : ℝ), (∀ c, Contract.ctrlPower C ctrl H l s .computational c ≤ κ) →
      ∀ h ∈ H, C.power l s .computational h ≤ κ

theorem I7_4_iff (C : Contract W) : I7_4 C ↔ True :=
  iff_true_intro ⟨fun _ hn _ hκ => Cyberspace.spread_escapes hn hκ,
    fun _ _ _ _ _ _ _ hcap => Cyberspace.compute_cap_binds hcap⟩

end I7

end Intl
end Qual
end Clauses
end Lex
