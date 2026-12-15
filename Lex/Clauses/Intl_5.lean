import Lex.International
import Lex.IntlGaps
import Lex.Immigration
import Lex.BenchmarkGapsII
import Lex.Courts
import Lex.Lineages
import Lex.Cyberspace
import Lex.Bottlenecks

open Finset Filter

namespace Lex
namespace Clauses
namespace Intl

open Contract

section I4

variable {W : World}

def I4_2 (C : Contract W) : Prop :=
  ∀ (L : Liberties C) (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c) →
    (∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
    (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) → ¬ C.ExAnteFreedom L.competent L.lift l

theorem I4_2_iff (C : Contract W) : I4_2 C ↔ True :=
  iff_true_intro fun L _ _ _ hx hf hoth hself hgain =>
    International.restriction_rejected L hx hf hoth hself hgain

def I4_2v (C : Contract W) : Prop :=
  ∀ (l l' : C.Law), C.Justified l → l' ∈ C.feasible → ∀ b : W.Being,
    (∀ s, C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) →
    ∃ s c, c ≠ b ∧ C.welfare l' s c < C.welfare l s c

theorem I4_2v_iff (C : Contract W) : I4_2v C ↔ True :=
  iff_true_intro fun _ _ hl hf _ hself hgain => International.Justified.restriction_protects hl hf hself hgain

open Classical in

def I4_3 (C : Contract W) (l l' : C.Law) (b : W.Being) (T : ℕ) : Prop :=
  C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
    ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c)

theorem I4_3_iff (C : Contract W) (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    I4_3 C l l' b T ↔ valueP C T id (judged C compt l l' b) < C.value T id l :=
  (International.migration_passes_strict_iff compt hsov hT).symm

open Classical in

def I4_4 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (T : ℕ) (gain : ℝ) (loss : W.Being → ℝ), (∀ c ∈ (W.upto T).erase b, C.chance c = C.chance b) →
    (C.chance b * gain ≤ ∑ c ∈ (W.upto T).erase b, C.chance c * loss c ↔ gain ≤ ∑ c ∈ (W.upto T).erase b, loss c)

theorem I4_4_iff (C : Contract W) : I4_4 C ↔ True :=
  iff_true_intro fun _ _ gain loss hc => International.migration_persons gain loss hc

open Classical in

def I4_5 (C : Contract W) : Prop :=
  ∀ (m r : W.Being), W.actor m → W.actor r → ∀ A B : ℝ,
    ∑ s ∈ C.states, C.prob s * (if C.bad s m then A else B) = ∑ s ∈ C.states, C.prob s * (if C.bad s r then A else B)

theorem I4_5_iff (C : Contract W) (hE : C.EqualBadChance) : I4_5 C ↔ True :=
  iff_true_intro fun _ _ hm hr A B => International.mover_risk_same hE hm hr A B

def I4_7 (C : Contract W) : Prop :=
  ∀ (V : IntlGaps.TaskVariants C), IntlGaps.Covers V → ∀ (Lv : Levels C) (l : C.Law),
    C.SubsidiaryCapable Lv.move Lv.can l → ∀ (t : C.Task) (M : Set W.Being),
    (∀ m ∈ M, ∃ lR ∈ C.feasible, ∃ lF ∈ C.feasible, V.differ t lR lF ∧ ∃ s, C.welfare lR s m < C.welfare lF s m) →
    M ⊆ C.scope (C.assigned l t)

theorem I4_7_iff (C : Contract W) : I4_7 C ↔ True :=
  iff_true_intro fun V hV Lv _ hP4 _ _ hM => IntlGaps.movers_in_scope V hV Lv hP4 hM

end I4

section I84

variable {W : World}

def I84_1 (H k εR εN qR qN : ℝ) : Prop :=
  k * (1 + εN) / ((H - k) * (1 + εR) + k * (1 + εN)) < qR / (qR + qN)

theorem I84_1_iff {H k εR εN qR qN : ℝ} (hq : 0 < qR + qN) (hD : 0 < (H - k) * (1 + εR) + k * (1 + εN)) :
    I84_1 H k εR εN qR qN ↔ 0 < BenchmarkGapsII.margE H k εR εN qR qN :=
  (BenchmarkGapsII.marg_pos_iff hq hD).symm

def I84_1e (H k ε : ℝ) : Prop := k * (1 + ε) / ((H - k) * (1 + ε) + k * (1 + ε)) = k / H

theorem I84_1e_iff {H k ε : ℝ} (h1 : 1 + ε ≠ 0) : I84_1e H k ε ↔ True :=
  iff_true_intro (BenchmarkGapsII.thr_fixed h1)

def I84_1h (H k εR εN : ℝ) : Prop :=
  0 ≤ k → 2 * k < H → 0 < 1 + εR → 0 ≤ 1 + εN → εN ≤ εR →
    k * (1 + εN) / ((H - k) * (1 + εR) + k * (1 + εN)) < 1 / 2

theorem I84_1h_iff (H k εR εN : ℝ) : I84_1h H k εR εN ↔ True :=
  iff_true_intro fun hk hH hR hN hEP => BenchmarkGapsII.thr_lt_half hk hH hR hN hEP

def I84_3 (θ t : ℝ) : Prop := θ ≤ t

theorem I84_3_iff (θ t : ℝ) : I84_3 θ t ↔ ∀ π : ℝ, t < π → θ < π :=
  Immigration.screen_safe_iff.symm

def I84_4 (fall stake cost : ℝ) : Prop := ¬ fall * stake < cost

theorem I84_4_iff {C : Contract W} {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    I84_4 (e₀ - e₁) (R.stake case) R.burden ↔ C.Superior l' l := by
  constructor
  · intro hle; exact R.superior_rates_le hp h he hc (le_of_not_gt hle) hpos
  · intro hs hlt
    exact R.not_superior_rates h hlt hs

def I84_5 (e r L d : ℝ) : Prop := ¬ e * r * L < d

theorem I84_5_iff (e r L d : ℝ) : I84_5 e r L d ↔ Immigration.stayLoss e r L d ≤ Immigration.removedLoss e L := by
  have hd : Immigration.stayLoss e r L d - Immigration.removedLoss e L = d - e * r * L := by
    unfold Immigration.stayLoss Immigration.removedLoss; ring
  unfold I84_5
  constructor
  · intro h; have := not_lt.mp h; linarith
  · intro h hlt; linarith

end I84

section I85

def I85_1 : Prop := ∀ q k c D : ℝ, c < D → Immigration.reportLoss q 0 k c < D

theorem I85_1_iff : I85_1 ↔ True :=
  iff_true_intro fun _ _ _ _ hc => Immigration.report_first hc

def I85_2 (q f k D : ℝ) : Prop := D < q * f * k

theorem I85_2_iff (q f k D : ℝ) : I85_2 q f k D ↔ 0 < Immigration.holdGain q f k D :=
  (Immigration.hold_iff q f k D).symm

def I85_2e : Prop :=
  ∀ (q : ℕ → ℝ) (f k D : ℝ), Tendsto q atTop (nhds 0) → 0 < D → ∀ᶠ t in atTop, Immigration.holdGain (q t) f k D < 0

theorem I85_2e_iff : I85_2e ↔ True :=
  iff_true_intro fun _ _ _ _ hq hD => Immigration.hold_ends hq hD

end I85

section I86

variable {W : World}

def I86 (C : Contract W) : Prop :=
  ∀ (L : Contract.Ledger C) (lS lR : C.Law), lS ∈ C.feasible → C.act lS = C.act lR →
    (∀ s b, L.burden lS s b ≤ L.burden lR s b) → (∀ s b, L.receipt lR s b ≤ L.receipt lS s b) →
    (∃ s b, L.burden lS s b < L.burden lR s b) → ¬ C.Justified lR

theorem I86_iff (C : Contract W) : I86 C ↔ True :=
  iff_true_intro fun L _ _ hl hact hb hr hlt => Immigration.crimmigration_not_justified L hl hact hb hr hlt

end I86

section I87

variable {W : World}

open Classical in

def I87_1 {ι : Type*} (N : Finset ι) (v e : ι → ℝ) : Prop :=
  Immigration.admitSurplus (N.filter fun i => e i < v i) v e = Immigration.chargeSurplus N v e ∧
    ∀ S ⊆ N, Immigration.admitSurplus S v e ≤ Immigration.chargeSurplus N v e

theorem I87_1_iff {ι : Type*} (N : Finset ι) (v e : ι → ℝ) : I87_1 N v e ↔ True :=
  iff_true_intro ⟨Immigration.charge_attains N v e, fun _ hS => Immigration.admit_le_charge hS v e⟩

def I87_1f {ι : Type*} (N : Finset ι) (v e : ι → ℝ) : Prop :=
  (∀ i ∈ N, e i ≤ 0) → (∀ i ∈ N, 0 ≤ v i) → Immigration.chargeSurplus N v e = Immigration.admitSurplus N v e

theorem I87_1f_iff {ι : Type*} (N : Finset ι) (v e : ι → ℝ) : I87_1f N v e ↔ True :=
  iff_true_intro fun he hv => Immigration.charge_free he hv

def I87_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (ι : Type) (G : Finset W.Being) (k0 : C.State → ℝ) (lQ lC : C.Law) (N S : Finset ι) (v e : ι → ℝ),
    Contract.SharesGain C G lQ lC → Contract.Surplus C G k0 lQ (Immigration.admitSurplus S v e) →
    Contract.Surplus C G k0 lC (Immigration.chargeSurplus N v e) →
    (∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) → S ⊆ N → ∀ i ∈ N, i ∉ S → e i < v i →
    ¬ C.Justified lQ

theorem I87_2_iff (C : Contract W) [Nonempty C.State] : I87_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hSG hQ hC hout hS _ hi hiS hv =>
    Immigration.quota_not_justified_of_sharesGain hSG hQ hC hout hS hi hiS hv

def I87_2q : Prop :=
  ∀ V w T t : ℝ, Space.NoPreempt V (fun x => w * (T - x)) t → V - w * (T - t) ≤ 0

theorem I87_2q_iff : I87_2q ↔ True :=
  iff_true_intro fun _ _ _ _ h => Immigration.queue_dissipates h

def I87_3 : Prop :=
  ∀ A v c : ℝ, (A < c → c < v → ¬ Immigration.EntersUpfront A v c ∧ Immigration.EntersDeferred v c) ∧
    (Immigration.EntersUpfront A v c → Immigration.EntersDeferred v c)

theorem I87_3_iff : I87_3 ↔ True :=
  iff_true_intro fun _ _ _ => ⟨fun hA hv => Immigration.upfront_excludes_poor hA hv,
    fun h => Immigration.deferred_of_upfront h⟩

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

def I88_2 : Prop := ∀ (g : ℕ → ℝ) (P : ℝ), Monotone g → ∀ t₀ : ℕ, P ≤ g t₀ → ∀ t ≥ t₀, ¬ g t < P

theorem I88_2_iff : I88_2 ↔ True :=
  iff_true_intro fun _ _ hg _ h0 => Immigration.settle_after hg h0

end I88

section I7

variable {W : World}

def I7_2 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (P : Finset Place), (∀ c, W.lineage c = W.lineage b → W.place c ∈ P) →
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b)

theorem I7_2_iff (C : Contract W) : I7_2 C ↔ True :=
  iff_true_intro fun b P hP => Lineages.distributed_copies (C := C) b P hP

open Classical in

def I7_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being), W.actor x → W.actor y → ∀ (lx ly : C.Law) (g H : ℝ),
    (∀ s b, C.welfare lx s b = if C.bad s x then g - H else g) →
    (∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) → ∀ (T : ℕ) (φ : ℝ → ℝ), C.value T φ lx = C.value T φ ly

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
end Clauses
end Lex
