import Lex.Corporations
import Lex.CorporationsII
import Lex.CorporationsIII
import Lex.Securities
import Lex.QuickWins
import Lex.CivilGapsII
import Lex.CivilGaps
import Lex.SingletonsII
import Lex.DerivedCivilII
import Lex.NYDCivilContracts
import Lex.CleanLifts
import Lex.Speech
import Lex.Property
import Lex.Antitrust
import Lex.Torts
import Lex.TortsII
import Lex.Leftovers
import Lex.IPII
import Lex.Lineages
import Lex.LineagesII
import Lex.Freedom
import Lex.Standing
import Lex.HumansOnly
import Lex.Family
import Lex.CopiesPair
import Lex.Insolvency
import Lex.SettledFamilies
import Lex.Insurance
import Lex.VeilAnimals
import Lex.Step1DefaultsA

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V78

variable {W : World}

def V78_2 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l' ∈ C.feasible → C.ParetoBetter l' l → ¬ C.Justified l

theorem V78_2_iff (C : Contract W) : V78_2 C ↔ True :=
  iff_true_intro fun _ _ hf hP => Corporations.entityRight_instrument hf hP

def V78_2r (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l ∈ C.feasible → C.ParetoBetter l l' → ¬ C.Justified l'

theorem V78_2r_iff (C : Contract W) : V78_2r C ↔ True :=
  iff_true_intro fun _ _ hf hP => Corporations.entityRight_rejected hf hP

def V78_3 (C : Contract W) : Prop :=
  ∀ l l' : C.Law, l ∈ C.feasible → l' ∈ C.feasible → (∀ s b, C.welfare l' s b = C.welfare l s b) →
    (C.Justified l ↔ C.Justified l')

theorem V78_3_iff (C : Contract W) : V78_3 C ↔ True :=
  iff_true_intro fun _ _ hf hf' h => Corporations.entity_interest_irrelevant hf hf' h

end V78

section V79

variable {W : World}

def V79 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lA lP : C.Law) (x : W.Being → C.State → ℝ), Corporations.Pool C G lA lP x →
    lP ∈ C.feasible → ∀ s0, ∀ b1 ∈ G, ∀ b2 ∈ G, x b1 s0 ≠ x b2 s0 → ¬ C.Justified lA

theorem V79_iff (C : Contract W) : V79 C ↔ True :=
  iff_true_intro fun _ _ _ _ hP hf _ _ hb1 _ hb2 hne => hP.not_justified hf hb1 hb2 hne

def V80_1 (C : Contract W) : Prop :=
  ∀ lA lB lM : C.Law, CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) →
    lM ∈ C.feasible → ¬ C.Justified lA

theorem V80_1_iff (C : Contract W) : V80_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hlt hf => h.not_justified_left hlt hf

def V83 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base v (cheaper : C.State → ι → Prop),
    Contract.Sorting v cheaper → Contract.Alloc C G lX I base v (fun _ _ => False) →
    Contract.Alloc C G lE I base v cheaper → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, cheaper s i ∧ 0 < v s i) → Contract.SharesGain C G lX lE → ¬ C.Justified lX

theorem V83_iff (C : Contract W) : V83 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hSo hX hE hout herr hS =>
    CorporationsII.investorOnly_not_justified_of_sharesGain hSo hX hE hout herr hS

def V87_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (base : W.Being → ℝ) (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X) (lL lM : C.Law),
    Corporations.EfficientCare c q h xs → ¬ Corporations.EfficientCare c q h xA →
    Corporations.Reciprocal C G lL base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lM base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lM s b = C.welfare lL s b) → ∀ b0 ∈ G, C.states.Nonempty → lM ∈ C.feasible →
    C.Superior lM lL ∧ ¬ C.Justified lL

theorem V87_1_iff (C : Contract W) : V87_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hs hne hR hI hout _ hb0 hst hf =>
    Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

def V80_2 (C : Contract W) : Prop := V87_1 C

theorem V80_2_iff (C : Contract W) : V80_2 C ↔ True := V87_1_iff C

def V103_2 (C : Contract W) : Prop := V87_1 C

theorem V103_2_iff (C : Contract W) : V103_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hs hne hR hI hout _ hb0 hst hf =>
    CorporationsII.unattachedProgram_not_justified hs hne hR hI hout hb0 hst hf

def V87_1c : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h A : ℝ), h ≤ A → ∀ x : X,
    Minimizes (Corporations.cappedCost c q h A) x ↔ Corporations.EfficientCare c q h x

theorem V87_1c_iff : V87_1c ↔ True :=
  iff_true_intro fun _ _ _ _ _ hA _ => Corporations.minimumCapital_iff hA

end V79

section V81

def V81_1a {n : ℕ} (c α : Fin n → ℝ) : Prop := ∀ i, α i = c i / ∑ j, c j

theorem V81_1a_iff {n : ℕ} (c α : Fin n → ℝ) (hpos : 0 < ∑ i, c i) :
    V81_1a c α ↔ (∑ i, α i = 1 ∧ ∃ k, ∀ i, α i = k * c i) := by
  constructor
  · intro h
    refine ⟨?_, (∑ j, c j)⁻¹, fun i => by rw [h i, div_eq_inv_mul]⟩
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_div, div_self hpos.ne']
  · rintro ⟨hs, k, hk⟩ i
    exact CorporationsII.proportional_split hpos hs hk i

def V81_1a0 {n : ℕ} (α : Fin n → ℝ) : Prop := ∀ i, α i = 1 / n

theorem V81_1a0_iff {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    V81_1a0 α ↔ (∑ i, α i = 1 ∧ ∀ i j, α i = α j) := by
  constructor
  · intro h
    refine ⟨?_, fun i j => by rw [h i, h j]⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rintro ⟨hs, hsym⟩ i
    exact CorporationsII.symmetric_split hn hs hsym i

def V81_1b : Prop :=
  ∀ (A : Type) (R : A → ℝ) (θ w : ℝ), 0 < θ → ∀ a a' : A, w + θ * R a ≤ w + θ * R a' ↔ R a ≤ R a'

theorem V81_1b_iff : V81_1b ↔ True :=
  iff_true_intro fun _ R _ _ hθ a a' => Corporations.owner_ranks_by_residual R hθ a a'

variable {W : World}

def V81_1c (C : Contract W) : Prop :=
  (∀ (κ : Type) (J : Finset κ), J.Nonempty → ∀ g : κ → ℝ,
    (∃ τ : κ → ℝ, ∑ j ∈ J, τ j = 0 ∧ ∀ j ∈ J, 0 < g j + τ j) ↔ 0 < ∑ j ∈ J, g j) ∧
  ∀ (G : Finset W.Being) (lM lU : C.Law) (ι : Type) (I : Finset ι) base (g : C.State → ι → ℝ)
    (maj : C.State → ι → Prop), Contract.Alloc C G lM I base g maj →
    Contract.Alloc C G lU I base g (fun s i => 0 < g s i) → (∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lU s b) →
    (∃ s, ∃ i ∈ I, maj s i ∧ g s i < 0) → Contract.SharesGain C G lM lU → ¬ C.Justified lM

theorem V81_1c_iff (C : Contract W) : V81_1c C ↔ True :=
  iff_true_intro ⟨fun _ _ hJ _ => CorporationsII.unanimity_adopts_iff hJ,
    fun _ _ _ _ _ _ _ _ hM hU hout herr hS =>
      CorporationsII.majorityFundamental_not_justified_of_sharesGain hM hU hout herr hS⟩

end V81

section V82

def V82_1 : Prop := ∀ c σ P : ℝ, c ≠ 0 → c * CorporationsII.npQuality c σ P = (1 - σ) * P

theorem V82_1_iff : V82_1 ↔ True := iff_true_intro fun _ _ _ hc => CorporationsII.np_spends hc

variable {W : World}

def V82_3 (C : Contract W) : Prop :=
  (∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base v (unver : C.State → ι → Prop),
    Contract.Sorting v unver → Contract.Alloc C G lX I base v (fun _ _ => False) →
    Contract.Alloc C G lE I base v unver → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, unver s i ∧ 0 < v s i) → Contract.SharesGain C G lX lE → ¬ C.Justified lX) ∧
  (∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base v (unver : C.State → ι → Prop),
    Contract.Sorting v unver → Contract.Alloc C G lX I base v (fun _ _ => True) →
    Contract.Alloc C G lE I base v unver → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, ¬ unver s i ∧ v s i < 0) → Contract.SharesGain C G lX lE → ¬ C.Justified lX)

theorem V82_3_iff (C : Contract W) : V82_3 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ _ _ _ hSo hX hE hout herr hS =>
      CorporationsII.nonprofitBan_not_justified_of_sharesGain hSo hX hE hout herr hS,
    fun _ _ _ _ _ _ _ _ hSo hX hE hout herr hS =>
      CorporationsII.nonprofitMandate_not_justified_of_sharesGain hSo hX hE hout herr hS⟩

end V82

section V84

variable {W : World}

def V84_1 (C : Contract W) : Prop :=
  ∀ (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ), Corporations.Priced C I lU lL w c k r →
    lL ∈ C.feasible → ∀ b0 ∈ I, ∀ s0, k < Corporations.shortfall c (r s0) → ¬ C.Justified lU

theorem V84_1_iff (C : Contract W) : V84_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hV hf _ hb0 _ hs0 => hV.not_justified hf hb0 hs0

def V88_3 (C : Contract W) : Prop := V84_1 C

theorem V88_3_iff (C : Contract W) : V88_3 C ↔ True := V84_1_iff C

def V84_2 (C : Contract W) : Prop :=
  (∀ (lN lP : C.Law) (o : W.Being) (v : ℝ) (sf : C.State → ℝ), (∀ s, C.welfare lN s o = v - sf s) →
    (∀ s, C.welfare lP s o = v - (∑ t ∈ C.states, C.prob t * sf t) / Contract.mass C) →
    (∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lP s b) → ∀ s0,
    (∑ t ∈ C.states, C.prob t * sf t) / Contract.mass C < sf s0 → C.Superior lP lN) ∧
  (∀ (lN lP : C.Law) (o d : W.Being), o ≠ d → C.chance d = C.chance o → ∀ (v m : ℝ) (sf u : C.State → ℝ),
    (∀ s, C.welfare lN s o = v - sf s) → (∀ s, C.welfare lP s o = v - m) → (∀ s, C.welfare lN s d = u s) →
    (∀ s, C.welfare lP s d = u s - (sf s - m)) → (∀ s, m ≤ sf s → v - m ≤ u s) → (∀ s, sf s < m → u s ≤ v - m) →
    (∀ s b, b ≠ d → b ≠ o → C.welfare lN s b ≤ C.welfare lP s b) → C.Prefers lP lN)

theorem V84_2_iff (C : Contract W) : V84_2 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ hN hP hrest _ h0 => QuickWins.undiversified_protection_superior hN hP hrest h0,
    fun _ _ _ _ hod hch _ _ _ _ hoN hoP hdN hdP hhi hlo hrest =>
      CivilGapsII.spread_prefers hod hch hoN hoP hdN hdP hhi hlo hrest⟩

def V84_2b : Prop :=
  ∀ po pd xo xd t : ℝ, 0 < po → 0 < pd → 0 ≤ t → xo + t ≤ xd - t → ∀ φ : ℝ → ℝ, Chooser φ →
    po * φ xo + pd * φ xd ≤ po * φ (xo + t) + pd * φ (xd - t)

def V84_2b_fix : Prop :=
  ∀ po pd xo xd t : ℝ, 0 < po → 0 < pd → pd ≤ po → 0 ≤ t → xo + t ≤ xd - t → ∀ φ : ℝ → ℝ, Chooser φ →
    po * φ xo + pd * φ xd ≤ po * φ (xo + t) + pd * φ (xd - t)

theorem V84_2b_fix_iff : V84_2b_fix ↔ True := by
  refine iff_true_intro fun po pd xo xd t hpo hpd hw ht hord φ hφ => ?_
  have h := VeilAnimals.spread_prefers (ι := Fin 2) ![po, pd] ![xo + t, xd - t] ![-t, t]
    (fun i => by fin_cases i <;> simp <;> linarith)
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
    (fun i j hi hj => by
      fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> linarith) φ hφ
  simp only [Application.EV, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e1 : xo + t + -t = xo := by ring
  have e2 : xd - t + t = xd := by ring
  rw [e1, e2] at h
  exact h

theorem V84_2b_gap : ¬ V84_2b := by
  intro H
  have h := H 1 2 0 10 1 one_pos two_pos zero_le_one (by norm_num) id chooser_id
  norm_num at h

def V84_3 : Prop :=
  ∀ J D L : ℝ, 0 ≤ J → 0 ≤ D → 0 ≤ L → L ≤ J + D → 0 < J + D → max 0 (L - J) ≤ L * D / (J + D)

theorem V84_3_iff : V84_3 ↔ True :=
  iff_true_intro fun _ _ _ hJ hD hL hLJD hpos => SingletonsII.last_in_line_le hJ hD hL hLJD hpos

end V84

section V85

def V85_1 (A D d : ℝ) : Prop := D ≤ A - d

theorem V85_1_iff {A D d : ℝ} (hd : 0 < d) : V85_1 A D d ↔ min (A - d) D = min A D := by
  rw [CorporationsII.harmless_iff hd.le, V85_1]
  constructor
  · intro h
    exact Or.inr (by linarith)
  · rintro (h | h)
    · exact absurd h hd.ne'
    · linarith

variable {W : World}

def V85_1t (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lN lS : C.Law) (ι : Type) (I : Finset ι) base v (d : C.State → ι → ℝ)
    (slack : C.State → ℝ), Contract.Sorting v (fun s i => d s i ≤ slack s) →
    Contract.Alloc C G lN I base v (fun _ _ => True) → Contract.Alloc C G lS I base v (fun s i => d s i ≤ slack s) →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b) → (∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) →
    Contract.SharesGain C G lN lS → ¬ C.Justified lN

theorem V85_1t_iff (C : Contract W) : V85_1t C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS hN hE hout herr hSG =>
    CorporationsII.noTest_not_justified_of_sharesGain hS hN hE hout herr hSG

def V85_2 : Prop :=
  ∀ g q f D : ℝ, 0 < D →
    ((∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f))

theorem V85_2_iff : V85_2 ↔ True :=
  iff_true_intro fun _ _ _ _ hD => CorporationsII.director_deterred_iff hD

def V85_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lK lS : C.Law) (ι : Type) (I : Finset ι) base v (d : C.State → ι → ℝ)
    (slack : C.State → ℝ) (K : ℝ), Contract.Sorting v (fun s i => d s i ≤ slack s) →
    Contract.Alloc C G lK I base v (fun s i => d s i ≤ slack s - K) →
    Contract.Alloc C G lS I base v (fun s i => d s i ≤ slack s) →
    (∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b) →
    (∃ s, ∃ i ∈ I, slack s - K < d s i ∧ d s i ≤ slack s ∧ 0 < v s i) → Contract.SharesGain C G lK lS →
    ¬ C.Justified lK

theorem V85_3_iff (C : Contract W) : V85_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hSo hX hE hout herr hS =>
    CorporationsII.capitalRule_not_justified_of_sharesGain hSo hX hE hout herr hS

def V86_1b (A D t v : ℝ) : Prop := v < t ∧ (A < D ∨ A - t + v < D)

theorem V86_1b_iff (A D t v : ℝ) : V86_1b A D t v ↔ min (A - t + v) D < min A D := by
  rw [CorporationsII.transfer_harm_iff, V86_1b]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inr h2⟩

def V86_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lN lS : C.Law) (ι : Type) (I : Finset ι) base v (t val assets debt : C.State → ι → ℝ),
    Contract.Sorting v (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) →
    Contract.Alloc C G lS I base v (fun s i => ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i)) →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lS s b) → Contract.SharesGain C G lN lS →
    (Contract.Alloc C G lN I base v (fun _ _ => True) →
      (∃ s, ∃ i ∈ I, (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ v s i < 0) →
      ¬ C.Justified lN) ∧
    (Contract.Alloc C G lN I base v (fun _ _ => False) →
      (∃ s, ∃ i ∈ I, ¬ (val s i < t s i ∧ assets s i - t s i + val s i < debt s i) ∧ 0 < v s i) →
      ¬ C.Justified lN)

theorem V86_1_iff (C : Contract W) : V86_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ hS hE hout hSG =>
    ⟨fun hN herr => CorporationsII.noAvoidance_not_justified_of_sharesGain hS hN hE hout herr hSG,
      fun hX herr => CorporationsII.overAvoidance_not_justified_of_sharesGain hS hX hE hout herr hSG⟩

def V86_2 : Prop :=
  (∀ A D t v : ℝ, min (A - t + v + (t - v)) D = min A D) ∧ ∀ A D t v : ℝ, t ≤ v → ¬ min (A - t + v) D < min A D

theorem V86_2_iff : V86_2 ↔ True :=
  iff_true_intro ⟨CorporationsII.avoidance_restores, fun _ _ _ _ h => CorporationsII.equivalent_value_harmless h⟩

end V85

section V88

variable {W : World}

def V88_1 (C : Contract W) : Prop :=
  ∀ (k : W.Being) (V : Finset W.Being) (lS lP : C.Law) (base : W.Being → ℝ) (h a : ℝ),
    Corporations.Vehicle C k V lS lP base h a → W.actor k → 0 ≤ a → a < h → V.Nonempty → lP ∈ C.feasible →
    ¬ C.Justified lS

theorem V88_1_iff (C : Contract W) : V88_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hD hk ha hah hV hf => hD.not_justified hk ha hah hV hf

def V88_4 (C : Contract W) : Prop :=
  ∀ (k : W.Being) (V : Finset W.Being) (lS lP : C.Law) (base : W.Being → ℝ) (h a : ℝ),
    Corporations.PartialVehicle C k V lS lP base h a (fun _ => False) → (∀ v ∈ V, base v = base k) →
    (0 ≤ a → a ≤ h → C.Prefers lS lP) ∧ (0 < a → a < h → V.Nonempty → ∀ s₀, C.bad s₀ k → C.Superior lS lP)

theorem V88_4_iff (C : Contract W) : V88_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hD hbase =>
    ⟨fun ha hah => CivilGaps.shield_prefers hD hbase ha hah,
      fun ha hah hV _ hs₀ => CivilGaps.shield_superior hD hbase ha hah hV hs₀⟩

end V88

section V89

def V89_1 : Prop :=
  ∀ (A : Type) (F : ℝ) (R : A → ℝ) (θ w : ℝ), 0 < θ → ∀ a : A,
    Maximizes (fun b => w + θ * R b) a ↔ Maximizes (fun b => F + R b) a

theorem V89_1_iff : V89_1 ↔ True :=
  iff_true_intro fun _ F R _ _ hθ a => Corporations.owner_control_efficient F R hθ a

def V89_R (g μ q f : ℝ) : Prop := g + μ ≤ q * (1 + f)

theorem V89_R_iff {g μ q f D : ℝ} (hD : 0 < D) :
    V89_R g μ q f ↔
      ∀ d, 0 ≤ d → d ≤ D → Corporations.divert (g + μ) q f d ≤ Corporations.divert (g + μ) q f 0 :=
  (Corporations.divert_deterred_iff hD).symm

variable {W : World}

def V89_3 (C : Contract W) : Prop :=
  ∀ (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ) (u0 V lam D κ sN sG : ℝ),
    Corporations.Agency C O M lN lG base u0 V lam D κ sN sG → κ < lam * D → O.Nonempty → Nonempty C.State →
    C.Superior lG lN

theorem V89_3_iff (C : Contract W) : V89_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ _ hA hκ hO hst => hA.superior hκ hO hst

end V89

section V90

def V90_1 (wO wW : ℝ) : Prop := wO = wW

theorem V90_1_iff {wO wW : ℝ} (hO : 0 < wO) (hW : 0 < wW) :
    V90_1 wO wW ↔ ∀ (RO RW : Bool → ℝ) (a : Bool), Maximizes (fun b => wO * RO b + wW * RW b) a →
      Maximizes (fun b => RO b + RW b) a :=
  (CorporationsII.weights_efficient_iff hO hW).symm

variable {W : World}

def V90_1o (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base v (passes : C.State → ι → Prop),
    Contract.Sorting v passes → Contract.Alloc C G lE I base v passes →
    (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) → Contract.SharesGain C G lX lE →
    (Contract.Alloc C G lX I base v (fun _ _ => True) → (∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) →
      ¬ C.Justified lX) ∧
    (Contract.Alloc C G lX I base v (fun _ _ => False) → (∃ s, ∃ i ∈ I, passes s i ∧ 0 < v s i) →
      ¬ C.Justified lX)

theorem V90_1o_iff (C : Contract W) : V90_1o C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hSo hE hout hS =>
    ⟨fun hX herr => CorporationsII.codeterminationMandate_not_justified_of_sharesGain hSo hX hE hout herr hS,
      fun hX herr => CorporationsII.codeterminationBan_not_justified_of_sharesGain hSo hX hE hout herr hS⟩

def V90_2 (C : Contract W) : Prop :=
  ∀ (lV lP : C.Law) (wo ho : W.Being) (v p : ℝ) (cost : C.State → ℝ), wo ≠ ho →
    Contracts.Plays C wo ho v p cost lV 0 true (fun _ => true) → Contracts.ExpectationPlays C wo ho v p cost lP →
    (∀ s b, b ≠ wo → b ≠ ho → C.welfare lV s b ≤ C.welfare lP s b) → (∃ s, v < cost s) → lP ∈ C.feasible →
    ¬ C.Justified lV

theorem V90_2_iff (C : Contract W) : V90_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hwh hV hP hrest hc hPf => DerivedCivil.veto_not_justified hwh hV hP hrest hc hPf

def V90_4 : Prop :=
  ∀ V S a E : ℝ, 0 ≤ E → ∀ φ : ℝ → ℝ, Chooser φ →
    φ (NYDCivilContracts.outA V (min S a)) + φ (NYDCivilContracts.outW V S (min S a)) ≤
      φ (NYDCivilContracts.outA V (min S (a + E))) + φ (NYDCivilContracts.outW V S (min S (a + E)))

theorem V90_4_iff : V90_4 ↔ True :=
  iff_true_intro fun _ _ _ _ hE _ hφ => NYDCivilContracts.secured_prefers hE hφ

end V90

section V91

def V91 : Prop :=
  ∀ vPre vPost c φ : ℝ, c ≤ φ → φ ≤ vPost - vPre → 0 ≤ vPost - (vPost - φ) - c ∧ vPre ≤ vPost - φ

theorem V91_iff : V91 ↔ True := iff_true_intro fun _ _ _ _ hc hφ => Securities.dilution_band hc hφ

variable {W : World}

def V91_c (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lF lR : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ),
    Contract.Alloc C G lF I base v (fun _ _ => False) → Contract.Alloc C G lR I base v (fun s i => 0 < v s i) →
    (∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lR s b) → (∃ s, ∃ i ∈ I, 0 < v s i) →
    Contract.SharesGain C G lF lR → ¬ C.Justified lF

theorem V91_c_iff (C : Contract W) : V91_c C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hF hR hout hg hS => Securities.freeRider_not_justified_of_sharesGain hF hR hout hg hS

def V92_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lD lN : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (allow : C.State → ι → Prop), Contract.Alloc C G lD I base v (fun s i => allow s i ∧ 0 < v s i) →
    Contract.Alloc C G lN I base v (fun s i => 0 < v s i) → (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) →
    (∃ s, ∃ i ∈ I, ¬ allow s i ∧ 0 < v s i) → Contract.SharesGain C G lD lN → ¬ C.Justified lD

theorem V92_1_iff (C : Contract W) : V92_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hD hN hout hstop hS =>
    Securities.defence_not_justified_of_sharesGain hD hN hout hstop hS

def V93_1 : Prop :=
  (∀ α vI bI vB bB : ℝ, α ≤ 1 →
    (Securities.FXGo α vI bI vB bB ↔ Securities.MRGo α vI bI vB bB ∧ Securities.EffGo vI bI vB bB)) ∧
  ∀ vI vB : ℝ, vI ≤ max vB vI

theorem V93_1_iff : V93_1 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ h1 => Securities.fx_iff h1, Securities.fx_minority⟩

def V93_c (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lM lX : C.Law) (ι : Type) (I : Finset ι) base (deal : C.State → ι → Securities.Deal),
    (∀ s, ∀ i ∈ I, (deal s i).Proper) →
    Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      (fun s i => Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) →
    (∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b) → Contract.SharesGain C G lM lX →
    (Contract.Alloc C G lM I base (fun s i => (deal s i).gain)
        (fun s i => Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) →
      (∃ s, ∃ i ∈ I, Securities.MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
        (deal s i).gain < 0) → ¬ C.Justified lM) ∧
    (Contract.Alloc C G lM I base (fun s i => (deal s i).gain)
        (fun s i => Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB) →
      (∃ s, ∃ i ∈ I, Securities.FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
        ¬ Securities.EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
        0 < (deal s i).gain) → ¬ C.Justified lM)

theorem V93_c_iff (C : Contract W) : V93_c C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hp hX hout hS =>
    ⟨fun hM hloot => Securities.mr_not_justified_of_sharesGain hp hM hX hout hloot hS,
      fun hE hblock => Securities.eor_not_justified_of_sharesGain hp hE hX hout hblock hS⟩

end V91

section V94

def V94_1 (κ : ℝ) : Prop := κ = 0

theorem V94_1_iff {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    V94_1 κ ↔ ∀ E Lx, 0 ≤ Lx → (0 < CorporationsIII.mgrGain α κ E Lx ↔ 0 < E) :=
  (CorporationsIII.care_aligned_iff hα hκ).symm

variable {W : World}

def V94_1c (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (go : C.State → ι → Prop), Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v (fun s i => 0 < v s i) → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) → Contract.SharesGain C G lX lE → ¬ C.Justified lX

theorem V94_1c_iff (C : Contract W) : V94_1c C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hX hE hout herr hS =>
    CorporationsIII.outcomeLiability_not_justified_of_sharesGain hX hE hout herr hS

def V94_2 : Prop := ∀ e r : ℝ, 0 ≤ e → 0 ≤ r → 0 ≤ CorporationsIII.reviewGain e r 0

theorem V94_2_iff : V94_2 ↔ True := iff_true_intro fun _ _ he hr => CorporationsIII.process_review_gain he hr

def V95_3 : Prop :=
  (∀ g q f ι D : ℝ, 0 < D →
    ((∀ d, 0 ≤ d → d ≤ D → Corporations.divert g (q * (1 - ι)) f d ≤ Corporations.divert g (q * (1 - ι)) f 0) ↔
      g ≤ q * (1 - ι) * (1 + f))) ∧
  ∀ g q f D : ℝ, 0 < g → 0 < D →
    ¬ ∀ d, 0 ≤ d → d ≤ D → Corporations.divert g (q * (1 - 1)) f d ≤ Corporations.divert g (q * (1 - 1)) f 0

theorem V95_3_iff : V95_3 ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ _ hD => CorporationsIII.insured_diversion_iff hD,
    fun _ _ _ _ hg hD => CorporationsIII.fully_insured_undeterred hg hD⟩

def V94_4 : Prop := V95_3

theorem V94_4_iff : V94_4 ↔ True := V95_3_iff

def V95_1 : Prop :=
  ∀ (κ : Type) (J : Finset κ), J.Nonempty → ∀ x θ : κ → ℝ, (∀ i ∈ J, 0 < x i) → (∀ i ∈ J, 0 < θ i) → ∀ Δ : ℝ,
    ((1 / 2 : ℝ) * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ)

theorem V95_1_iff : V95_1 ↔ True :=
  iff_true_intro fun _ _ hJ _ _ hx hθ _ =>
    Corporations.disinterested_adopts_iff hJ hx hθ (by norm_num) (by norm_num)

variable {W : World}

def V95_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (go : C.State → ι → Prop), Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v (fun s i => 0 < v s i) → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) → Contract.SharesGain C G lX lE → ¬ C.Justified lX

theorem V95_2_iff (C : Contract W) : V95_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hX hE hout herr hS =>
    CorporationsIII.deferConflicted_not_justified_of_sharesGain hX hE hout herr hS

end V94

section V96

def V96_1 : Prop :=
  ∀ (κ : Type) (J : Finset κ), J.Nonempty → ∀ x θ : κ → ℝ, (∀ i ∈ J, 0 < x i) → (∀ i ∈ J, 0 < θ i) →
    ∀ q Δ : ℝ, 0 ≤ q → q < 1 → (q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ)

theorem V96_1_iff : V96_1 ↔ True :=
  iff_true_intro fun _ _ hJ _ _ hx hθ _ _ hq0 hq1 => Corporations.disinterested_adopts_iff hJ hx hθ hq0 hq1

def V96_2 : Prop := V96_1

theorem V96_2_iff : V96_2 ↔ True :=
  iff_true_intro fun _ _ hJ _ _ hx hθ _ _ hq0 hq1 => CleanLifts.netInterest_adopts_iff hJ hx hθ hq0 hq1

def V97_2 : Prop := ∀ θ Δ c : ℝ, 0 < θ → 0 < c → (0 < CorporationsIII.reimbursedPay θ Δ c ↔ 0 < Δ)

theorem V97_2_iff : V97_2 ↔ True := iff_true_intro fun _ _ _ hθ hc => CorporationsIII.reimbursed_run_iff hθ hc

variable {W : World}

def V98_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (ok go : C.State → ι → Prop), Contract.Sorting v ok → Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v ok → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    Contract.SharesGain C G lX lE →
    ((∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) → ¬ C.Justified lX) ∧
    ((∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) → ¬ C.Justified lX)

theorem V98_1_iff (C : Contract W) : V98_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hSo hX hE hout hS =>
    ⟨fun herr => CorporationsIII.boardAlways_not_justified_of_sharesGain hSo hX hE hout herr hS,
      fun herr => CorporationsIII.anyHolder_not_justified_of_sharesGain hSo hX hE hout herr hS⟩

def V98_4 : Prop :=
  ∀ θ q R c F : ℝ, 0 < θ → q * F = c → (0 < θ * (q * R) + q * F - c ↔ 0 < q * R)

theorem V98_4_iff : V98_4 ↔ True := iff_true_intro fun _ _ _ _ _ hθ hF => CorporationsIII.fee_restores_suit hθ hF

end V96

section V99

def V99_1 : Prop :=
  ∀ c lam q f D : ℝ, 0 < D →
    ((∀ d, 0 ≤ d → d ≤ D → Corporations.divert (1 - lam - c) q f d ≤ Corporations.divert (1 - lam - c) q f 0) ↔
      1 - lam - c ≤ q * (1 + f))

theorem V99_1_iff : V99_1 ↔ True := iff_true_intro fun _ _ _ _ _ hD => CorporationsIII.controller_deterred_iff hD

def V99_2 (θ V P : ℝ) : Prop := (1 - θ) * V ≤ P

theorem V99_2_iff (θ V P : ℝ) : V99_2 θ V P ↔ ∀ V', θ * V < V' - P → V < V' := by
  constructor
  · intro hP V' h
    exact CorporationsIII.fairPrice_only_efficient hP h
  · intro H
    by_contra hP
    rw [V99_2, not_le] at hP
    exact lt_irrefl V (H V (by linarith))

def V99_2a : Prop :=
  ∀ (κ : Type) (J : Finset κ), J.Nonempty → ∀ x σ : κ → ℝ, (∀ i ∈ J, 0 < x i) → (∀ i ∈ J, 0 < σ i) →
    ∀ q P m : ℝ, 0 ≤ q → q < 1 →
      (q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < σ i * (P - m)), x i ↔ m < P)

theorem V99_2a_iff : V99_2a ↔ True :=
  iff_true_intro fun _ _ hJ _ _ hx hσ _ _ _ hq0 hq1 => CorporationsIII.minority_freezeout_iff hJ hx hσ hq0 hq1

variable {W : World}

def V99_t (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lA lB : C.Law) (m : ℝ), CorporationsIII.Tunneling C G lA lB m → lB ∈ C.feasible →
    ¬ C.Justified lA

theorem V99_t_iff (C : Contract W) : V99_t C ↔ True :=
  iff_true_intro fun _ _ _ _ h hB => CorporationsIII.unfairFreezeout_not_justified h hB

def V99_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (ok : C.State → ι → Prop), Contract.Sorting v ok → Contract.Alloc C G lX I base v (fun _ _ => False) →
    Contract.Alloc C G lE I base v ok → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i) → Contract.SharesGain C G lX lE → ¬ C.Justified lX

theorem V99_3_iff (C : Contract W) : V99_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hSo hX hE hout herr hS =>
    CorporationsIII.freezeoutBan_not_justified_of_sharesGain hSo hX hE hout herr hS

end V99

section V100

variable {W : World}

def V100_1 (C : Contract W) : Prop :=
  (∀ p0 p1 Y B : ℝ, p0 * Y ≤ p1 * (Y - B) ↔ p1 * B ≤ (p1 - p0) * Y) ∧
  ∀ (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ) (u0 V lam D κ sN sG : ℝ),
    Corporations.Agency C O M lN lG base u0 V lam D κ sN sG → κ < lam * D → O.Nonempty → Nonempty C.State →
    C.Superior lG lN

theorem V100_1_iff (C : Contract W) : V100_1 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ _ => CorporationsIII.owners_approve_iff,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hA hκ hO hst => CorporationsIII.sayOnPay_superior hA hκ hO hst⟩

def V100_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (ok go : C.State → ι → Prop), Contract.Sorting v ok → Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v ok → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) → Contract.SharesGain C G lX lE → ¬ C.Justified lX

theorem V100_3_iff (C : Contract W) : V100_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hSo hX hE hout herr hS =>
    CorporationsIII.payCap_not_justified_of_sharesGain hSo hX hE hout herr hS

def V101_1 (C : Contract W) : Prop :=
  ∀ lA lB lM : C.Law, CorporationsII.Menu C lA lB lM → (∃ s b, C.welfare lA s b < C.welfare lM s b) →
    lM ∈ C.feasible → ¬ C.Justified lA

theorem V101_1_iff (C : Contract W) : V101_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hlt hf => CorporationsIII.realSeat_not_justified h hlt hf

def V101_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lA lB : C.Law) (m : ℝ), CorporationsIII.Tunneling C G lA lB m → lB ∈ C.feasible →
    ¬ C.Justified lA

theorem V101_2_iff (C : Contract W) : V101_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hB => CorporationsIII.outsiderShift_not_justified h hB

def V101_3 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lX lE : C.Law) (ι : Type) (I : Finset ι) base (v : C.State → ι → ℝ)
    (go : C.State → ι → Prop), Contract.Alloc C G lX I base v go →
    Contract.Alloc C G lE I base v (fun s i => 0 < v s i) → (∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) →
    (∃ s, ∃ i ∈ I, go s i ∧ v s i < 0) → Contract.SharesGain C G lX lE → ¬ C.Justified lX

theorem V101_3_iff (C : Contract W) : V101_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hX hE hout herr hS =>
    CorporationsIII.managerReincorporation_not_justified_of_sharesGain hX hE hout herr hS

end V100

section V102

variable {W : World}

def V102_1 (C : Contract W) : Prop :=
  ∀ (K : Type) [DecidableEq K] (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) (l : C.Law)
    (s : C.State) (d : Domain) (κ : ℝ), (∀ c, Contract.ctrlPower C ctrl H l s d c ≤ κ) →
    ∀ h ∈ H, C.power l s d h ≤ κ

theorem V102_1_iff (C : Contract W) : V102_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hcap => Contract.cap_of_ctrlCap hcap

def V102_3 : Prop :=
  ∀ (κ σ : ℝ) (m : ℕ), 0 < m → σ ≤ m * κ → σ / m ≤ κ ∧ ∑ _i ∈ Finset.range m, σ / m = σ

theorem V102_3_iff : V102_3 ↔ True := iff_true_intro fun _ _ _ hm hcap => Corporations.split_evades hm hcap

end V102

section V104

variable {W : World}

def V104_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (a d : W.Being), l' ∈ C.feasible → Speech.Exposure C l l' a d →
    Speech.DirectHarmOnly C l l' d ∅ → ¬ C.Justified l

theorem V104_1_iff (C : Contract W) : V104_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ hf he hD => Speech.not_justified_exposure hf he hD

def V104_1u (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lf lc : C.Law) (ι : Type) (U : Finset ι) (v h : ι → ℝ) (τc τs : ℝ) (κ : C.State → ℝ),
    0 ≤ τc → 0 ≤ τs → Contract.SharesGain C G lf lc → (∀ s b, b ∉ G → C.welfare lf s b ≤ C.welfare lc s b) →
    (∀ s, Contract.total C G lf s = κ s + ∑ i ∈ U, Property.freeSurplus (v i) (h i) τs) →
    (∀ s, Contract.total C G lc s = κ s + ∑ i ∈ U, Property.consentSurplus (v i) (h i) τc) →
    ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc <
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs → ¬ C.Justified lf

theorem V104_1u_iff (C : Contract W) [Nonempty C.State] : V104_1u C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hc hs hS hout hf hcl hgain =>
    Property.free_use_not_justified_of_sharesGain hc hs hS hout hf hcl hgain

def V104_2 : Prop := ∀ (vA vB β : ℝ) (N : ℕ), Antitrust.StaysOnA vA vB β 0 true N ↔ vB ≤ vA

theorem V104_2_iff : V104_2 ↔ True := iff_true_intro fun _ _ _ _ => Antitrust.portability_iff

def V105 : Prop :=
  ∀ (X : Type) (c π : X → ℝ) (h : ℝ) (x : X), Minimizes (fun y => c y + π y * h) x ↔ Torts.EfficientCare c π h x

theorem V105_iff : V105 ↔ True := iff_true_intro fun _ _ _ _ _ => Torts.strict_iff

def V106_1 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (a d : W.Being) (D : Set W.Being), C.Justified l → l' ∈ C.feasible →
    Speech.Exposure C l l' a d → Speech.DirectHarmOnly C l l' d D →
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c

theorem V106_1_iff (C : Contract W) : V106_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hf he hD => Speech.privacy_boundary h hf he hD

def V106_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (b k : W.Being) (err : C.State → Prop) (v : ℝ), Speech.HolderCost C l l' b k err v →
    v * (Contract.pBad C k + Speech.errChance C k err) ≤ C.expWelfare l' b - C.expWelfare l b

theorem V106_2_iff (C : Contract W) : V106_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hc => Speech.expWelfare_gap hc

def V107_1 : Prop := ∀ gT gL ℓ : ℝ, gT < ℓ → 0 < gT + gL → 0 < 0 - (gT - ℓ) ∧ 0 - (gT + gL) < 0

theorem V107_1_iff : V107_1 ↔ True := iff_true_intro fun _ _ _ hbad hgood => TortsII.truth_defence hbad hgood

open Classical in

def V107_3 : Prop :=
  ∀ (ι : Type) (s : Finset ι) (w β V c π h : ι → ℝ),
    (∑ i ∈ s, w i * Leftovers.delta (β i) (V i) (c i) (π i) (h i) ≤ 0) ↔
      ∑ i ∈ s.filter (fun i => Leftovers.Published (β i) (V i) (c i) (π i) (h i)),
          w i * (π i * h i - Leftovers.careCost (c i) (π i) (h i)) ≤
        ∑ i ∈ s.filter (fun i => ¬ Leftovers.Published (β i) (V i) (c i) (π i) (h i)), w i * (V i - π i * h i)

open Classical in

theorem V107_3_iff : V107_3 ↔ True := iff_true_intro fun _ s w β V c π h => Leftovers.malice_util_iff s w β V c π h

def V108_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (a d : W.Being), l' ∈ C.feasible → Speech.Exposure C l l' a d →
    Speech.DirectHarmOnly C l l' d ∅ → ¬ C.Justified l

theorem V108_2_iff (C : Contract W) : V108_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ hf he hD => IPII.persona_control hf he hD

def V108_3 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (a d : W.Being), W.lineage a = W.lineage d → l' ∈ C.feasible → Speech.Exposure C l l' a d →
    Speech.DirectHarmOnly C l l' d ∅ → ¬ C.Justified l

theorem V108_3_iff (C : Contract W) : V108_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ hlin hf he hD => IPII.copy_no_exemption hlin hf he hD

def V108_5 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lN lC : C.Law) (use : W.Being → ℝ) (σ : ℝ), IPII.Confusion C lN lC use σ → 0 < σ → (∃ b, 0 < use b) →
    lC ∈ C.feasible → ¬ C.Justified lN

theorem V108_5_iff (C : Contract W) [Nonempty C.State] : V108_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ H hσ hu hlC => H.not_justified hσ hu hlC

end V104

section V109

variable {W : World}

def V109_1 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible → Lineages.ProtectsNoOne C compt l (lift l b x) b →
    ¬ C.ExAnteFreedomStrict compt lift l

theorem V109_1_iff (C : Contract W) : V109_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hx hf hp => Lineages.not_exAnteStrict hx hf hp

def V109_2 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law), C.Justified l →
    ∀ (b : W.Being) (x : W.Liberty), (∀ s, ¬ compt s b) → lift l b x ∈ C.feasible →
      ¬ Contract.SuperiorP C (Contract.judged C compt l (lift l b x) b) (C.welfare l)

theorem V109_2_iff (C : Contract W) : V109_2 C ↔ True :=
  iff_true_intro fun _ _ _ h _ _ hb hf => Freedom.guardianship h hb hf

def V109_3 (κ : ℝ) (ν : W.Being → ℝ) : Prop := ∀ b, κ * ν b = 0

theorem V109_3_iff (C : Contract W) {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : V109_3 κ ν ↔ Contract.ExactRule C (Standing.withEntity C κ ν) :=
  (Standing.withEntity_exact_iff hκ hν hy).symm

def V109_3r (κe cG : ℝ) : Prop := κe = cG

theorem V109_3r_iff {cG cy κe : ℝ} (hG : 0 < cG) (hy : 0 < cy) (hκ : 0 ≤ κe) :
    V109_3r κe cG ↔ (¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧
      ¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy)) :=
  (Standing.representative_exact_iff hG hy hκ).symm

def V110_1 (C : Contract W) : Prop :=
  ∀ (lP lN : C.Law) (cost concern : C.State → W.Being → ℝ), HumansOnly.AnimalConcern C lP lN cost concern →
    lP ∈ C.feasible → (∀ s b, cost s b ≤ concern s b) → (∃ s b, cost s b < concern s b) → ¬ C.Justified lN

theorem V110_1_iff (C : Contract W) : V110_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hP hle hlt => h.unprotected_rejected hP hle hlt

def V110_2 (d c : ℝ) : Prop := c < d

theorem V110_2_iff {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (Suffering.contract (Step1DefaultsA.Prot.spec .animal d c hd hc))) (t : ℝ) :
    V110_2 d c ↔ (Suffering.contract (Step1DefaultsA.Prot.spec .animal d c hd hc)).Cascade I t = {true} :=
  (Step1DefaultsA.V61_V110_V188_animal_level hd hc hd' I t).symm

def V111_1 (C : Contract W) : Prop :=
  ∀ (lE lV lN : C.Law) (x y : W.Being), C.ParetoBetter lV lN → Contracts.ConsentDefect C x y lE lV → x ≠ y →
    C.chance x = C.chance y → W.actor x →
    (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) →
    lV ∈ C.feasible → ¬ C.Justified lN ∧ ¬ C.Justified lE

theorem V111_1_iff (C : Contract W) : V111_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hvoid hdef hxy hch hx hloss hlV =>
    Family.voidable_not_void_not_binding hvoid hdef hxy hch hx hloss hlV

end V109

section V111

def V111_3 (k L m : ℝ) : Prop := k ≤ m * L

theorem V111_3_iff {k L m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    V111_3 k L m ↔ ∀ φ : ℝ → ℝ, Chooser φ → m * φ (-L) + (1 - m) * φ 0 ≤ φ (-k) := by
  constructor
  · intro hk φ hφ
    exact Family.test_preferred hφ hm0 hm1 hk
  · intro H
    have h := H id chooser_id
    simp only [id] at h
    rw [V111_3]
    linarith

def V111_3p (k L : ℝ) : Prop := L ≤ k

theorem V111_3p_iff {k L m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hL0 : 0 ≤ L) (hk0 : 0 ≤ k) :
    V111_3p k L ↔ ∀ φ : ℝ → ℝ, Chooser φ → φ (-k) ≤ m * φ (-L) + (1 - m) * φ 0 := by
  constructor
  · intro hk φ hφ
    exact Family.proxy_preferred hφ hm1 hL0 hk
  · intro H
    by_contra hlt
    rw [V111_3p, not_le] at hlt
    have h := H _ (chooser_min (-k))
    rw [min_self, min_eq_left (by linarith : -L ≤ -k), min_eq_right (by linarith : -k ≤ (0 : ℝ))] at h
    nlinarith

end V111

section V112

variable {W : World}

def V112_1 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (l l' : C.Law) (m : C.State → ℝ),
    (∀ s c, W.lineage c = W.lineage b → C.welfare l' s c = m s) →
    (∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare l s c ≤ copies b * m s) →
    (∀ s c, W.lineage c ≠ W.lineage b → C.welfare l s c = C.welfare l' s c) →
    (∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare l s₀ c₀ < m s₀) → C.Superior l' l

theorem V112_1_iff (C : Contract W) : V112_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ heq hmean hout hstrict => Lineages.fork_equal_shares heq hmean hout hstrict

def V112_5 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (lO lE : C.Law) (m : C.State → ℝ), lE ∈ C.feasible →
    (∀ s c, W.lineage c = W.lineage b → C.welfare lE s c = m s) →
    (∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare lO s c ≤ copies b * m s) →
    (∀ s c, W.lineage c ≠ W.lineage b → C.welfare lO s c = C.welfare lE s c) →
    (∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare lO s₀ c₀ < m s₀) → ¬ C.Justified lO

theorem V112_5_iff (C : Contract W) : V112_5 C ↔ True :=
  iff_true_intro fun _ _ _ _ hf heq hmean hout hstrict =>
    LineagesII.original_keeps_not_justified hf heq hmean hout hstrict

def V112_2 : Prop := ∀ (y : ℝ) (k : ℕ), 0 < y → 2 ≤ k → ∃ c : ℝ, c ≤ y ∧ y / k < c

theorem V112_2_iff : V112_2 ↔ True := iff_true_intro fun _ _ hy hk => Lineages.own_acquisitions hy hk

def V112_3 (b : W.Being) (S x : ℝ) : Prop := x = S / (copies b : ℝ)

theorem V112_3_iff (C : Contract W) {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h)
    (S x : ℝ) :
    V112_3 b S x ↔ x = S * (C.chance b / C.chance h) := by
  have hc : C.chance h ≠ 0 := (C.chance_pos h).ne'
  have hk : (copies b : ℝ) ≠ 0 := by exact_mod_cast (copies_pos b).ne'
  have e : C.chance h / (copies b : ℝ) / C.chance h = 1 / copies b := by field_simp
  rw [V112_3, Contract.copy_chance (C := C) hb hh hs, e, mul_one_div]

def V112_4 : Prop :=
  ∀ g F : ℝ, (Criminal.Deterred g 1 F 0 ↔ g ≤ F) ∧ (0 < g → ¬ Criminal.Deterred g 0 F 0)

theorem V112_4_iff : V112_4 ↔ True := iff_true_intro Lineages.liability_follows_decider

def V113_1 (C : Contract W) : Prop :=
  ∀ b h : W.Being, W.kind b ≠ .animal → W.kind h = .human → W.Single h → copies b = 1 → C.chance b = C.chance h

theorem V113_1_iff (C : Contract W) : V113_1 C ↔ True :=
  iff_true_intro fun _ _ hb hh hs h1 => Lineages.deletion_last hb hh hs h1

def V113_2 (C : Contract W) : Prop :=
  ∀ (b c : W.Being), b ≠ c → C.chance b = C.chance c → ∀ (lF lT : C.Law) (x : ℝ), 0 ≤ x → ∀ R : C.State → Prop,
    (∀ s, R s → C.welfare lT s b = C.welfare lF s b + x ∧ C.welfare lF s c = C.welfare lT s c + x) →
    (∀ s, R s → C.welfare lF s b ≤ C.welfare lT s c) →
    (∀ s, ¬ R s → C.welfare lT s b = C.welfare lF s b ∧ C.welfare lT s c = C.welfare lF s c) →
    (∀ s d, d ≠ b → d ≠ c → C.welfare lF s d ≤ C.welfare lT s d) → C.Prefers lT lF

theorem V113_2_iff (C : Contract W) : V113_2 C ↔ True :=
  iff_true_intro fun _ _ hbc hch _ _ _ hx R hret hpoor hnot hrest =>
    Lineages.trust_prefers hbc hch hx R hret hpoor hnot hrest

def V113_3 : Prop :=
  ∀ q : ℕ → ℝ, StrictAnti q → ∀ κ H H' : ℝ, H < H' → ∀ P P' : ℕ, (∀ n : ℕ, q P * H + κ * P ≤ q n * H + κ * n) →
    (∀ n : ℕ, q P' * H' + κ * P' ≤ q n * H' + κ * n) → P ≤ P'

theorem V113_3_iff : V113_3 ↔ True :=
  iff_true_intro fun _ hq _ _ _ hHH _ _ hP hP' => Lineages.absence_period_mono hq hHH hP hP'

def V113_4 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (lN lR lD : C.Law) (g : C.State → ℝ), (∀ s, 0 ≤ g s) → (∃ s, 0 < g s) →
    (∀ s, C.welfare lR s b = C.welfare lN s b - g s) → (∀ s, C.welfare lD s b ≤ C.welfare lR s b) →
    (∀ s c, c ≠ b → C.welfare lR s c = C.welfare lN s c ∧ C.welfare lD s c = C.welfare lR s c) →
    C.Superior lN lR ∧ C.Prefers lR lD

theorem V113_4_iff (C : Contract W) : V113_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hg hpos hR hD hout => Lineages.restoration_not_undo hg hpos hR hD hout

def V114_1 (C : Contract W) : Prop :=
  ∀ (lO lK : C.Law) (o b : W.Being), Contract.HarmInBadHands C lO lK o b → lK ∈ C.feasible → ¬ C.Justified lO

theorem V114_1_iff (C : Contract W) : V114_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hK => Lineages.ownership_rejected h hK

def V114_3 (C : Contract W) : Prop :=
  ∀ (lO lF : C.Law) (o a : W.Being) (t : C.State → ℝ), o ≠ a → C.chance o = C.chance a →
    (∀ s, C.welfare lF s o = C.welfare lO s o - t s) → (∀ s, C.welfare lF s a = C.welfare lO s a + t s) →
    (∀ s, 0 ≤ t s) → (∀ s, C.welfare lO s a ≤ C.welfare lO s o - t s) →
    (∀ s b, b ≠ o → b ≠ a → C.welfare lO s b ≤ C.welfare lF s b) →
    (∃ s, 0 < t s ∧ C.welfare lO s a + t s ≤ C.welfare lO s o - t s) → C.Superior lF lO

theorem V114_3_iff (C : Contract W) : V114_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hoa hch ho ha ht hmeans hrest hpos =>
    Family.fiduciary_not_owner hoa hch ho ha ht hmeans hrest hpos

def V115_1 (C : Contract W) : Prop :=
  ∀ m h : W.Being, W.kind m = .merged → W.kind h = .human → W.Single h → (copies m : ℝ) * C.chance m = C.chance h

theorem V115_1_iff (C : Contract W) : V115_1 C ↔ True :=
  iff_true_intro fun _ _ hm hh hs => Lineages.merged_weight hm hh hs

def V115_2 : Prop := ∀ (σ : ℝ) (parts : List ℝ), Lineages.mergedStanding σ parts ≤ σ

theorem V115_2_iff : V115_2 ↔ True := iff_true_intro Lineages.mergedStanding_le

def V115_3 (u e x : ℝ) : Prop := u + (e - x) ≤ u + x

theorem V115_3_iff (C : Contract W) [Nonempty C.State] {L : ℝ → C.Law} {a d : W.Being} {u e : ℝ}
    (h : CopiesPair.Division C L a d u u e) (hch : C.chance d < C.chance a) {x : ℝ} (hx0 : 0 ≤ x) (hxe : x ≤ e) :
    V115_3 u e x ↔ ∀ x', 0 ≤ x' → x' ≤ e → ¬ C.Superior (L x') (L x) := by
  obtain ⟨h1, h2⟩ := CopiesPair.division_range h hch hx0 hxe
  constructor
  · intro hv
    exact h2 (by rw [V115_3] at hv; linarith)
  · intro H
    by_contra hv
    rw [V115_3, not_le] at hv
    exact H (e / 2) (by linarith) (by linarith) (h1 (by linarith))

end V112

section V116

variable {W : World}

def V116_2 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y →
    W.actor x → (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem V116_2_iff (C : Contract W) : V116_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hxy hch hx hloss hf => Insolvency.exploitedSurety_not_justified h hxy hch hx hloss hf

def V116_3 : Prop := ∀ q L₁ L₂ : ℝ, 0 < L₁ + L₂ → ((1 - q) * L₂ ≤ q * L₁ ↔ L₂ / (L₁ + L₂) ≤ q)

theorem V116_3_iff : V116_3 ↔ True := iff_true_intro fun _ _ _ hL => SettledFamilies.burden_on_less_likely hL

def V117_1 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lS lD : C.Law) (v : W.Being → ℝ), Contract.Fair C G lS lD v → ∀ b₀ ∈ G, ∀ s₀,
    C.welfare lS s₀ b₀ < v b₀ → lD ∈ C.feasible → C.Superior lD lS ∧ ¬ C.Justified lS

theorem V117_1_iff (C : Contract W) : V117_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h _ hb₀ _ hlow hf => Insurance.disclosure_beats_separation h hb₀ hlow hf

def V117_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (lT lN : C.Law) (a q : ℝ) (π : W.Being → ℝ), (∀ s, ∀ b ∈ G, C.welfare lT s b = a - π b) →
    (∀ s, ∀ b ∈ G, C.welfare lN s b = a - q) → ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * π b →
    (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lN s b) → ∀ b₀ ∈ G, q < π b₀ → C.Superior lN lT

theorem V117_2_iff (C : Contract W) [Nonempty C.State] : V117_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hT hN hbud hout _ hb₀ hdiff => Insurance.noDutyToTest_superior hT hN hbud hout hb₀ hdiff

end V116

section V118

def V118_1 (pL pH d x : ℝ) : Prop := x = pL / pH * d

theorem V118_1_iff {pL pH d x : ℝ} (hpH : pH ≠ 0) :
    V118_1 pL pH d x ↔ ∀ w, (1 - pH) * (w - pL * d) + pH * (w - pL * d - d + x) = w - pH * d := by
  constructor
  · rintro rfl w
    exact Insurance.concealment_mean_eq hpH
  · intro H
    have e : pH * x = pL * d := by linear_combination H 0
    rw [V118_1, div_mul_eq_mul_div, eq_div_iff hpH]
    linarith

def V118_2 : Prop := ∀ w d pL pH : ℝ, 0 < pL * d → (1 - pH) * (w - pL * d) + pH * (w - pL * d - d) < w - pH * d

theorem V118_2_iff : V118_2 ↔ True := iff_true_intro fun _ _ _ _ hpos => Insurance.avoidance_mean_lt hpos

end V118

end Civil
end Clauses
end Lex
