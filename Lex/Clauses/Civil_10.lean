import Lex.Corporations
import Lex.CorporationsII
import Lex.CorporationsIII
import Lex.Securities
import Lex.StandardsBurdens
import Lex.BurdensFunds
import Lex.SettledFamilies
import Lex.ChoicesSettled
import Lex.DerivedCivilII
import Lex.Contracts
import Lex.Lineages
import Lex.Speech
import Lex.VeilAnimals
import Lex.RankedRules
import Lex.Simplicity

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section PartV

variable {W : World}

def V82_2 (C : Contract W) : Prop :=
  (∀ P c q : ℝ, 0 ≤ c → 0 ≤ q → P - c * q ≤ P - c * 0) ∧
    ∀ (l : C.Law) (s : C.State) (b : W.Being) (a a' : C.Action) (p c q : ℝ),
      Contract.Choice C l s b a a' p (c * q) → W.actor b → C.selfish s b → 0 < c * q → C.act l s b ≠ a'

theorem V82_2_iff (C : Contract W) : V82_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ hc hq => CorporationsII.fp_shirks hc hq,
    fun _ _ _ _ _ _ _ _ h hb hs hcq => CorporationsII.selfish_shirks h hb hs hcq⟩

def V87_2 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ), 0 ≤ h →
    Corporations.cappedCost c q h 0 = c ∧
      ∀ x : X, Minimizes (fun y => c y + q y * h) x ↔ Corporations.EfficientCare c q h x

theorem V87_2_iff : V87_2 ↔ True :=
  iff_true_intro fun _ _ _ _ h0 => ⟨Corporations.assetless_subsidiary h0, fun _ => Corporations.mandatoryInsurance_iff⟩

def V88_5 (C : Contract W) : Prop :=
  ∀ B : StandardsBurdens.BurdenK C, B.kD ≤ B.kC →
    (C.Prefers B.onDefendant B.onClaimant ↔ B.kD * B.PN ≤ B.kC * B.PV)

theorem V88_5_iff (C : Contract W) : V88_5 C ↔ True :=
  iff_true_intro fun B hk => BurdensFunds.BK.prefers_onDefendant_iff_of_le B hk

def V89_2 (g μ q f : ℝ) : Prop := g + μ ≤ q * (1 + f)

theorem V89_2_iff {g μ q f D : ℝ} (hD : 0 < D) :
    V89_2 g μ q f ↔
      ∀ d, 0 ≤ d → d ≤ D → Corporations.divert (g + μ) q f d ≤ Corporations.divert (g + μ) q f 0 :=
  (Corporations.divert_deterred_iff hD).symm

def V90_3 : Prop := ∀ v c D : ℝ, Contracts.joint v c D - (v - c) = if c ≤ D then 0 else c - v

theorem V90_3_iff : V90_3 ↔ True := iff_true_intro DerivedCivil.share_minus_veto

def V93_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lM lX : C.Law) (ι : Type) (I : Finset ι) base (deal : C.State → ι → Securities.Deal),
    (∀ s, ∀ i ∈ I, (deal s i).Proper) →
    Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      (fun s i => Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) →
    (∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b) → Contract.SharesGain C G lM lX →
    Contract.Alloc C G lM I base (fun s i => (deal s i).gain)
        (fun s i => Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) →
    (∃ s, ∃ i ∈ I, Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
        ¬ Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
        0 < (deal s i).gain) → ¬ C.Justified lM

theorem V93_2_iff (C : Contract W) : V93_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hp hX hout hS hM hblock =>
    Securities.eor_not_justified_of_sharesGain hp hM hX hout hblock hS

def V94_3 : Prop := ∀ q L₁ L₂ : ℝ, 0 < L₁ + L₂ → ((1 - q) * L₂ ≤ q * L₁ ↔ L₂ / (L₁ + L₂) ≤ q)

theorem V94_3_iff : V94_3 ↔ True := iff_true_intro fun _ _ _ hL => SettledFamilies.burden_on_less_likely hL

def V96_1e (C : Contract W) : Prop :=
  (∀ lA lB lM : C.Law, CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) →
    lM ∈ C.feasible → ¬ C.Justified lA) ∧
  ∀ (G : Finset W.Being) (lA lB : C.Law) (m : ℝ), CorporationsIII.Tunneling C G lA lB m → lB ∈ C.feasible →
    ¬ C.Justified lA

theorem V96_1e_iff (C : Contract W) : V96_1e C ↔ True :=
  iff_true_intro ⟨fun _ _ _ h hlt hf => h.not_justified_left hlt hf,
    fun _ _ _ _ h hB => CorporationsIII.unfairFreezeout_not_justified h hB⟩

def V98_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (ok go : C.State → ι → Prop), Contract.Sorting v ok → Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v ok → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    Contract.SharesGain C G lX lE → (∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) → ¬ C.Justified lX

theorem V98_2_iff (C : Contract W) : V98_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hSo hX hE hout hS herr =>
    CorporationsIII.anyHolder_not_justified_of_sharesGain hSo hX hE hout herr hS

def V98_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (ok go : C.State → ι → Prop), Contract.Sorting v ok → Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v ok → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    Contract.SharesGain C G lX lE → (∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) → ¬ C.Justified lX

theorem V98_3_iff (C : Contract W) : V98_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hSo hX hE hout hS herr =>
    CorporationsIII.boardAlways_not_justified_of_sharesGain hSo hX hE hout herr hS

def V102_2 (C : Contract W) : Prop :=
  ∀ (K : Control C) (e b : W.Being), W.lineage e = W.lineage b → K.owner (.inl e) ≠ K.owner (.inl b) →
    K.Same e b ∧ ¬ K.SameOwner e b

theorem V102_2_iff (C : Contract W) : V102_2 C ↔ True :=
  iff_true_intro fun _ _ _ hL hown => Lineages.emancipated_same_not_owner hL hown

def V103_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X) (lL lM : C.Law),
    Corporations.EfficientCare c q h xs → ¬ Corporations.EfficientCare c q h xA →
    Corporations.Reciprocal C G lL base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lM base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lM s b = C.welfare lL s b) → ∀ b0 ∈ G, C.states.Nonempty → lM ∈ C.feasible →
    C.Superior lM lL ∧ ¬ C.Justified lL

theorem V103_3_iff (C : Contract W) : V103_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hs hne hR hI hout _ hb0 hst hf =>
    Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end PartV

section PartVI

variable {W : World}

def V107_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (k t : W.Being), l' ∈ C.feasible → Speech.InterestedCensor C l l' k t →
    Speech.DirectHarmOnly C l l' t ∅ → ¬ C.Justified l

theorem V107_2_iff (C : Contract W) : V107_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ hf hc hD hj => by
    obtain ⟨c, hc', -⟩ := Speech.speech_boundary hj hf hc hD
    exact absurd hc' (Set.notMem_empty c)

def V108_4 (C : Contract W) : Prop :=
  (∀ l l' : C.Law, (l ∈ C.feasible ↔ l' ∈ C.feasible) → (∀ s b, C.welfare l s b = C.welfare l' s b) →
    (C.Justified l ↔ C.Justified l')) ∧
  ∀ (K : Simplicity.Complexity C) (l l' : C.Law), Simplicity.SimplerSame K l' l → l' ∈ C.feasible → ¬ C.Justified l

theorem V108_4_iff (C : Contract W) : V108_4 C ↔ True :=
  iff_true_intro ⟨fun _ _ hl h => SettledFamilies.justified_iff_of_welfare_eq hl h,
    fun _ _ _ h hf => SettledFamilies.simpler_not_justified h hf⟩

end PartVI

section PartVII

variable {W : World}

def V110_2u (C : Contract W) : Prop :=
  ∀ (lBan lPerm : C.Law) (cost concern : C.State → W.Being → ℝ), VeilAnimals.AWL C lBan lPerm cost concern →
    RankedRules.Verdict C lPerm lBan

theorem V110_2u_iff (C : Contract W) : V110_2u C ↔ True :=
  iff_true_intro fun _ _ _ _ h => VeilAnimals.total_ban_rejected h

def V111_3m (C : Contract W) : Prop :=
  (∀ (lOpt lNone : C.Law) (h k : W.Being → ℝ),
    (∀ s b, C.welfare lOpt s b = C.welfare lNone s b + max (h b - k b) 0) →
      C.Prefers lOpt lNone ∧
        ∀ i, k i < h i → ∀ _s : C.State, lOpt ∈ C.feasible → C.Superior lOpt lNone ∧ ¬ C.Justified lNone) ∧
  ∀ (ι : Type) (s : Finset ι) (a w h k : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) → ∀ φ : ℝ → ℝ, Chooser φ →
    (∑ i ∈ s, a i * φ (w i) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0)) ∧
      ∑ i ∈ s, a i * φ (w i + (h i - k i)) ≤ ∑ i ∈ s, a i * φ (w i + max (h i - k i) 0)

theorem V111_3m_iff (C : Contract W) : V111_3m C ↔ True :=
  iff_true_intro ⟨fun _ _ h k hw => ⟨SettledFamilies.option_prefers h k hw,
      fun _ hi s hf => SettledFamilies.option_superior h k hw hi s hf⟩,
    fun _ s a w h k ha _ hφ => ChoicesSettled.request_prefers s a w h k ha hφ⟩

def V112_3f (C : Contract W) : Prop :=
  ∀ (W' : World) (C' : Contract W') (_ : LifeEvent C C') (b : W.Being) (b' : W'.Being), W.kind b ≠ .animal →
    W'.kind b' ≠ .animal →
    (copies b' : ℝ) * C'.chance b' = (copies b : ℝ) * C.chance b ∧ (copies b < copies b' → C'.chance b' < C.chance b)

theorem V112_3f_iff (C : Contract W) : V112_3f C ↔ True :=
  iff_true_intro fun _ _ E _ _ hb hb' =>
    ⟨Lineages.fork_keeps_standing_of_event E hb hb', fun hk => Lineages.fork_dilutes_of_event E hb hb' hk⟩

def V113_5 (C : Contract W) : Prop :=
  ∀ (b c : W.Being), b ≠ c → C.chance b = C.chance c → ∀ (lF lT : C.Law) (x : ℝ), 0 ≤ x → ∀ R : C.State → Prop,
    (∀ s, R s → C.welfare lT s b = C.welfare lF s b + x ∧ C.welfare lF s c = C.welfare lT s c + x) →
    (∀ s, R s → C.welfare lF s b ≤ C.welfare lT s c) →
    (∀ s, ¬ R s → C.welfare lT s b = C.welfare lF s b ∧ C.welfare lT s c = C.welfare lF s c) →
    (∀ s d, d ≠ b → d ≠ c → C.welfare lF s d ≤ C.welfare lT s d) → C.Prefers lT lF

theorem V113_5_iff (C : Contract W) : V113_5 C ↔ True :=
  iff_true_intro fun _ _ hbc hch _ _ _ hx R hret hpoor hnot hrest =>
    Lineages.trust_prefers hbc hch hx R hret hpoor hnot hrest

def V114_2 (C : Contract W) : Prop :=
  (∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
      lD ∈ C.feasible → ¬ C.Justified lS) ∧
  ∀ (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (lD : C.Law),
    (∀ b w, bySurrender lD b w → ¬ irreversible lD b w) → C.Justified lD →
      C.JustifiedWithin {l | Contract.NoSurrenderEnforced C bySurrender irreversible l} lD

theorem V114_2_iff (C : Contract W) : V114_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ _ _ _ h hxy hx hab hf => Contracts.Surrender.not_justified h hxy hx hab hf,
    fun _ _ _ hrev hj => Contracts.Surrender.exit_justifiedWithin hrev hj⟩

def V116_1 : Prop :=
  ∀ v p c D μ : ℝ, c + μ < D → p < v → ∀ t q : Bool, Contracts.SPE v p c D μ t q ↔ t = true ∧ q = true

theorem V116_1_iff : V116_1 ↔ True := iff_true_intro fun _ _ _ _ _ hD hv t q => Contracts.spe_enforced hD hv t q

end PartVII

end Civil
end Clauses
end Lex
