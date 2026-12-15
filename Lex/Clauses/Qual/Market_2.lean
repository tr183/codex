import Lex.Clauses.Qual.FeaturesMarket
import Lex.MarketFailures
import Lex.Antitrust
import Lex.Criminal
import Lex.DueProcess
import Lex.SettledFamilies
import Lex.NydMxiMarkets

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M71

def M71_2 (g α A s : ℝ) : Prop := g - α * A ≤ s

theorem M71_2_iff (g α A s : ℝ) : M71_2 g α A s ↔ Criminal.Deterred g α A s := by
  unfold M71_2 Criminal.Deterred
  constructor <;> intro h <;> linarith

theorem M71_2_needed {g α A : ℝ} (hα : 0 ≤ α) (h : α * A < g) :
    0 < g - α * A ∧ ∀ F, F ≤ A → ∀ s, Criminal.Deterred g α F s → M71_2 g α A s :=
  ⟨(Criminal.individual_needed hα h).2.1, fun F hF s hs => (Criminal.individual_needed hα h).1 F hF s hs⟩

def M71_2u (α G g₀ : ℝ) : Prop := ∀ F, F ≤ G → ¬ Criminal.Deterred (α * G + g₀) α F 0

theorem M71_2u_iff {α G g₀ : ℝ} (hα : 0 < α) (hg₀ : 0 < g₀) : M71_2u α G g₀ ↔ True :=
  iff_true_intro fun _ hF hd => absurd (Criminal.unaligned_fine_exceeds_gain hα hg₀ hd) (not_lt.2 hF)

end M71

section M72

variable {W : World} {C : Contract W}

def M72_1 (C : Contract W) : Prop :=
  ∀ (P : W.Being → Prop) (b : W.Being), W.actor b → ∃ s, (P b ∧ ¬ C.bad s b) ∨ (¬ P b ∧ C.bad s b)

theorem M72_1_iff : M72_1 C ↔ True :=
  iff_true_intro fun P _ hb => DueProcess.provision_misjudges P hb

def M72_3 (δ π : ℝ) (n m : ℕ) : Prop :=
  Antitrust.Sustains δ (π / n) π 1 → Antitrust.Sustains δ (π / ((n - m : ℕ) : ℝ)) π 1

theorem M72_3_iff {δ π : ℝ} {n m : ℕ} (hmn : m < n) (hπ : 0 < π) (h1 : δ < 1) : M72_3 δ π n m ↔ True :=
  iff_true_intro (Antitrust.shared_pricer hmn hπ h1)

def M72_3c (g s : ℝ) : Prop := g ≤ s

theorem M72_3c_iff (g F s : ℝ) : M72_3c g s ↔ Criminal.Deterred g 0 F s :=
  (Criminal.deterred_ai_alone_iff g F s).symm

end M72

section M74

variable {W : World} {C : Contract W}

def M74_1 (m : ℕ) : Prop := 2 ≤ m

theorem M74_1_iff {uM uE : ℝ} {N m : ℕ} (hN : 1 ≤ N) (hu : uM < uE) :
    M74_1 m ↔ ∀ x : ℝ, 0 ≤ x → Antitrust.freePay uM uE N (N - 1) m ≤ uM + x := by
  unfold M74_1
  constructor
  · intro hm x hx; exact (Antitrust.rrw hm hN hx).2
  · intro h
    by_contra hm
    have h0 := h 0 le_rfl
    unfold Antitrust.freePay at h0
    split_ifs at h0 with he
    · linarith
    · exact he (by unfold Antitrust.Entry; omega)

def M74_1v (lFree : C.Law) : Prop := Void lFree

theorem M74_1v_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law} {x D e : ℝ}
    (hS : SharesGain C G lFree lRule) (hF : Surplus C G k0 lFree (x - D)) (hRu : Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : M74_1v lFree ↔ True :=
  iff_true_intro (MarketFailures.rule_required_of_sharesGain hS hF hRu hout he)

def M74_2 (N m : ℕ) : Prop := ¬ Antitrust.Entry N (N - m + 1) m

theorem M74_2_iff {N m : ℕ} (hm : m ≤ N) : M74_2 N m ↔ True :=
  iff_true_intro (Antitrust.segal_whinston hm)

theorem M74_2_cheap {N m : ℕ} {d : ℝ} (hm2 : 2 ≤ m) (hm : m ≤ N) (hd : 0 < d) :
    ((N - m + 1 : ℕ) : ℝ) * d < N * d := by
  have : (N - m + 1 : ℕ) < N := by omega
  exact mul_lt_mul_of_pos_right (by exact_mod_cast this) hd

def M74_3 (uM uE πM πE : ℝ) (N : ℕ) : Prop :=
  πM + N * uM < πE + N * uE → ∀ x, Antitrust.freePay uM uE N (N - 1) 1 ≤ uM + x → πM - N * x < πE

theorem M74_3_iff {uM uE πM πE : ℝ} {N : ℕ} (hN : 1 ≤ N) : M74_3 uM uE πM πE N ↔ True :=
  iff_true_intro fun heff _ heq => Antitrust.chicago hN heq heff

def M74_3v (lBan : C.Law) : Prop := Void lBan

theorem M74_3v_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lScoped : C.Law} {x e : ℝ}
    (hS : SharesGain C G lBan lScoped) (hB : Surplus C G k0 lBan (x - e)) (hSc : Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : M74_3v lBan ↔ True :=
  iff_true_intro (MarketFailures.ban_not_justified_of_harmless_of_sharesGain hS hB hSc hout he)

end M74

section M75

variable {W : World} {C : Contract W}

def M75_1_alone (n2 cM cR K : ℝ) : Prop := ∀ pR, pR ≤ cM → (pR - cR) * n2 - K < 0

theorem M75_1_fore {n2 cM cR K : ℝ} (h2 : 0 ≤ n2) : M75_1_alone n2 cM cR K ↔ (cM - cR) * n2 < K := by
  unfold M75_1_alone
  constructor
  · intro h; have := h cM le_rfl; linarith
  · intro h pR hp
    have : (pR - cR) * n2 ≤ (cM - cR) * n2 := mul_le_mul_of_nonneg_right (by linarith) h2
    linarith

def M75_1 (n1 n2 cM cR K : ℝ) : Prop := M75_1_alone n2 cM cR K ∧ K < (n1 + n2) * (cM - cR)

theorem M75_1_iff {n1 n2 cM cR K : ℝ} (h2 : 0 ≤ n2) :
    M75_1 n1 n2 cM cR K ↔ (cM - cR) * n2 < K ∧ 0 < (n1 + n2) * (cM - cR) - K := by
  unfold M75_1
  rw [M75_1_fore h2]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩

def M75_2 (lBan : C.Law) : Prop := Void lBan

theorem M75_2_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lBan lScoped : C.Law} {x e : ℝ}
    (hS : SharesGain C G lBan lScoped) (hB : Surplus C G k0 lBan (x - e)) (hSc : Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : M75_2 lBan ↔ True :=
  iff_true_intro (MarketFailures.ban_not_justified_of_harmless_of_sharesGain hS hB hSc hout he)

end M75

section M76

variable {W : World} {C : Contract W}

def M76_1 (SM SC r : ℝ) : Prop := r < SC - SM

theorem M76_1_iff (SM SC K r : ℝ) : M76_1 SM SC r ↔ SM < SC - r :=
  ((Antitrust.access_least_cost (K := K)).1).symm

def M76_1v (lRefuse : C.Law) : Prop := Void lRefuse

theorem M76_1v_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law} {x D e : ℝ}
    (hS : SharesGain C G lFree lRule) (hF : Surplus C G k0 lFree (x - D)) (hRu : Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : M76_1v lFree ↔ True :=
  iff_true_intro (MarketFailures.rule_required_of_sharesGain hS hF hRu hout he)

def M76_4 (lr : C.Law) (m Sstar : ℝ) : Prop := Sstar ≤ m → Void lr

theorem M76_4_iff {Gr : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
    (hR : Regulation C Gr lf lr base m y) (hlf : lf ∈ C.feasible) (hG : Gr.Nonempty) {r : W.Being}
    (hr : W.actor r) {Sstar : ℝ} (hle : ∀ s, y s ≤ Sstar) (hcap : ∀ s, C.bad s r → y s < Sstar) :
    M76_4 lr m Sstar ↔ True :=
  iff_true_intro fun hS hJ => absurd (hR.needs_failure hJ hlf hG hr hle hcap) (not_lt.2 hS)

end M76

section M77

variable {W : World} {C : Contract W}

def M77_1 {ι : Type*} (I : Finset ι) (u : ι → ℝ → ℝ) (c : ℝ) (q0 q : ι → ℝ) : Prop :=
  Antitrust.tsurplus I u c q0 ≤ Antitrust.tsurplus I u c q

theorem M77_1_iff {ι : Type*} {I : Finset ι} {u : ι → ℝ → ℝ} {c : ℝ} {q q0 p : ι → ℝ}
    (hsup : ∀ i ∈ I, ∀ y, u i y ≤ u i (q i) + p i * (y - q i)) (hp : ∀ i ∈ I, c ≤ p i)
    (hq : ∀ i ∈ I, q0 i ≤ q i) : M77_1 I u c q0 q ↔ True :=
  iff_true_intro (Antitrust.opening_markets hsup hp hq)

def M77_1f (I : Institutions C) (t : ℝ) (lF : C.Law) : Prop := KeptAlone I t lF

theorem M77_1f_iff {I : Institutions C} {t : ℝ} {lK lF : C.Law} {b : W.Being} {x : W.Liberty}
    (hJ : {l | C.Justified l} = {lK, lF}) (hx : ¬ C.free lK b x) (hlift : I.lift lK b x = lF)
    (hfeas : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF)
    (hF : WeighedFreedomStrict C I.competent I.lift lF)
    (h1 : ¬ (VeiledProtects C lK ∧ ¬ VeiledProtects C lF)) : M77_1f I t lF ↔ True :=
  iff_true_intro ((SettledFamilies.freedom_settles hJ hx hlift hfeas hu hF).2 h1)

end M77

section M78

variable {W : World} {C : Contract W}

def M78_1 (lSep : C.Law) : Prop := Void lSep

theorem M78_1_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lSep lInt : C.Law} {πS πI : ℝ}
    (hSG : SharesGain C G lSep lInt) (hS : Surplus C G k0 lSep πS) (hIs : Surplus C G k0 lInt πI)
    (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b) (hlt : πS < πI) : M78_1 lSep ↔ True :=
  iff_true_intro (Antitrust.separation_not_justified_of_sharesGain hSG hS hIs hout hlt)

def M78_1m (a c w : ℝ) : Prop :=
  ∀ p, p ≤ (a + c) / 2 → (p - w) * (a - p) ≤ ((a + c) / 2 - w) * (a - (a + c) / 2)

theorem M78_1m_iff {a c w : ℝ} (hcw : c ≤ w) : M78_1m a c w ↔ True :=
  iff_true_intro fun _ hp => Antitrust.max_rpm hcw hp

def M78_2 (δ π : ℝ) (n : ℕ) : Prop := Antitrust.Sustains δ (π / n) π 1

theorem M78_2_iff {δ π : ℝ} {n : ℕ} (hn : 0 < n) (hπ : 0 < π) (h1 : δ < 1) :
    M78_2 δ π n ↔ 1 - 1 / (n : ℝ) ≤ δ :=
  Antitrust.bertrand_iff hn hπ h1

def M78_2l {ι : Type*} (B : Finset ι) (v : ι → ℝ) (k : ℝ) : Prop := ∀ i ∈ B, k ≤ v i

theorem M78_2l_iff {ι : Type*} (B : Finset ι) (v : ι → ℝ) (k : ℝ) :
    M78_2l B v k ↔ ∀ i ∈ B, 0 ≤ v i - k :=
  (NydMxiMarkets.rpm_harmless_iff B v k).symm

end M78

end Market
end Qual
end Clauses
end Lex
