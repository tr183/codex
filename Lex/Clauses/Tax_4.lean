import Lex.Clauses.Tax_3
import Lex.CopiesPair
import Lex.Polities
import Lex.PublicDebt
import Lex.JointCrimeCourts
import Lex.DisclosureBoundedTransfers
import Lex.TaxAdmin
import Lex.TaxGaps
import Lex.TaxInternational

open Finset

namespace Lex
namespace Clauses
namespace Tax

section X13

def X13_2 {W : World} (p r : W.Being) : Prop := copies r ≤ copies p

theorem X13_2_iff {W : World} {C : Contract W} {lN lS : C.Law} {p r : W.Being} {t : C.State → ℝ}
    (h : CopiesPair.Transfer C lN lS p r t) (hp : W.kind p ≠ .animal) (hr : W.kind r ≠ .animal)
    (hpos : ∃ s, 0 < t s) (hsame : ∀ s b, b ≠ p → b ≠ r → C.welfare lS s b = C.welfare lN s b) :
    X13_2 p r ↔ C.Prefers lS lN := by
  constructor
  · exact CopiesPair.transfer_prefers_copies h hp hr
  · intro hP
    by_contra hc
    exact CopiesPair.transfer_not_prefers_copies h hp hr (lt_of_not_ge hc) hpos hsame hP

end X13

section X11

def X11_3 (J : Type*) [Fintype J] (κ β ν tC : ℝ) : Prop := Lex.Tax.tNash J κ β ν < tC

theorem X11_3_iff {J : Type*} [Fintype J] [Nonempty J] {a κ β ν tC : ℝ} (hκ : 0 < κ) (hν : 1 < ν) :
    X11_3 J κ β ν tC ↔
      ∀ i : J, Lex.Tax.Wj a κ β ν (fun _ => Lex.Tax.tNash J κ β ν) i < Lex.Tax.Wj a κ β ν (fun _ => tC) i := by
  constructor
  · intro h i; exact Lex.Tax.coordinated_beats_race hκ hν h i
  · intro h
    have h1 := h (Classical.arbitrary J)
    rw [Lex.Tax.Wj_const, Lex.Tax.Wj_const] at h1
    unfold X11_3
    by_contra hc
    have hc' : tC ≤ Lex.Tax.tNash J κ β ν := le_of_not_gt hc
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ν - 1) hκ.le)
      (sub_nonneg.2 hc')]

end X11

section X30

def X30_2 (θ : ℝ) : Prop := θ < 1

theorem X30_2_iff {abar a θ : ℝ} (hθ0 : 0 ≤ θ) (ha : 0 < a - abar + 1 / 2) :
    X30_2 θ ↔ Polities.regionW abar a 1 < Polities.regionW abar a θ := by
  have e : Polities.regionW abar a θ - Polities.regionW abar a 1 = (1 - θ) * (a - abar + (1 + θ) / 2) := by
    unfold Polities.regionW; ring
  unfold X30_2
  constructor
  · intro h; exact Polities.full_revenue_dominated h (by linarith)
  · intro h
    by_contra hc
    have hc' : 1 ≤ θ := le_of_not_gt hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc') (show (0 : ℝ) ≤ a - abar + (1 + θ) / 2 by linarith)]

end X30

section X24

def X24_1 (mc p : ℝ) : Prop := p = mc

theorem X24_1_iff (mc p : ℝ) :
    X24_1 mc p ↔ ∀ v q : ℝ, PublicDebt.useSurplus ({()} : Finset Unit) (fun _ => v) mc q ≤
      PublicDebt.useSurplus ({()} : Finset Unit) (fun _ => v) mc p := by
  constructor
  · intro h v q; rw [h]; exact PublicDebt.charge_at_cost_best _ _ mc q
  · intro h
    by_contra hne
    have h1 := h ((p + mc) / 2) mc
    unfold PublicDebt.useSurplus at h1
    simp only [Finset.sum_singleton] at h1
    rcases lt_or_gt_of_ne hne with hl | hl <;> split_ifs at h1 <;> linarith

end X24

section X26

def X26 (β V Ve : ℝ) : Prop := V - Ve < β * V

theorem X26_iff (β V Ve : ℝ) : X26 β V Ve ↔ (1 - β) * V < Ve := PublicDebt.buchanan_iff.symm

end X26

section X27

def X27_2 (k π : ℝ) : Prop := π ≤ k / 2

theorem X27_2_iff {M k π : ℝ} (hM : 0 < M) (hk : 0 < k) :
    X27_2 k π ↔ ¬ ∃ π', π' < π ∧ PublicDebt.inflRev M k π ≤ PublicDebt.inflRev M k π' := by
  unfold X27_2
  constructor
  · rintro h ⟨π', h1, h2⟩
    have e : PublicDebt.inflRev M k π - PublicDebt.inflRev M k π' = M * (π - π') * (1 - (π + π') / k) := by
      unfold PublicDebt.inflRev; ring
    have h3 : (π + π') / k < 1 := (div_lt_one hk).2 (by linarith)
    have : 0 < M * (π - π') * (1 - (π + π') / k) := mul_pos (mul_pos hM (by linarith)) (by linarith)
    linarith
  · intro h
    by_contra hc
    obtain ⟨e, hlt, -⟩ := PublicDebt.inflation_laffer hM hk (lt_of_not_ge hc)
    exact h ⟨k - π, hlt, e.ge⟩

end X27

section X36

def X36_1 (g p ε s : ℝ) : Prop := g / (p - ε) ≤ s

theorem X36_1_iff {g p ε s : ℝ} (hp : ε < p) : X36_1 g p ε s ↔ JointCrimeCourts.Deterred g p ε s :=
  (JointCrimeCourts.least_sanction_iff hp).symm

end X36

section X37

def X37_1 (p₁ K r : ℝ) : Prop := r = p₁ * K

theorem X37_1_iff {p p₁ σ K r : ℝ} (hσ : 0 < σ) :
    X37_1 p₁ K r ↔ (p * K ≤ σ * r + (p - σ * p₁) * K ∧
      ∀ r' < r, ¬ p * K ≤ σ * r' + (p - σ * p₁) * K) := by
  simp only [DisclosureBoundedTransfers.signal_price_deters_iff hσ]
  unfold X37_1
  constructor
  · rintro rfl; exact ⟨le_rfl, fun r' h h' => by linarith⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact h2 _ (lt_of_le_of_ne h1 (Ne.symm hne)) le_rfl

end X37

section X38

def X38_2 (R e q P : ℝ) : Prop := R ≤ q * P / e

theorem X38_2_iff {R e q P : ℝ} (he : 0 < e) : X38_2 R e q P ↔ R * e - q * P ≤ 0 := by
  rw [TaxAdmin.false_report_unprofitable_iff]; unfold X38_2; exact le_div_iff₀ he

end X38

section X40

def X40_4 (re rc : ℝ) : Prop := re ≤ rc

theorem X40_4_iff {ρ t f π rc re : ℝ} (hπ : 0 < π) (hexact : t = ρ * (t + f)) :
    X40_4 re rc ↔ TaxGaps.complyCostH t π rc ≤ TaxGaps.evadeCostH ρ t f π re :=
  (TaxGaps.hardship_keeps_iff hπ hexact).symm

end X40

section X41

def X41_2 (G X : ℝ) : Prop := X < G

theorem X41_2_iff (G X : ℝ) : X41_2 G X ↔ 0 < G - X := TaxAdmin.publication_test_iff.symm

end X41

section Interest

theorem interest_normal_iff {r i x : ℝ} (hr : 0 < 1 + r) (hx : x ≠ 0) :
    i = r ↔ ∀ n : ℕ, TaxInternational.pv r n (x * (1 + i) ^ n) = x := by
  constructor
  · rintro rfl n
    unfold TaxInternational.pv; rw [mul_div_assoc, div_self (pow_ne_zero n hr.ne'), mul_one]
  · intro h
    have h1 := h 1
    unfold TaxInternational.pv at h1
    rw [pow_one, pow_one, div_eq_iff hr.ne'] at h1
    have e : x * (i - r) = x * (1 + i) - x * (1 + r) := by ring
    rw [h1, sub_self] at e
    rcases mul_eq_zero.1 e with h2 | h2
    · exact absurd h2 hx
    · linarith

def X45_2 (r i : ℝ) : Prop := i = r

theorem X45_2_iff {r i x : ℝ} (hr : 0 < 1 + r) (hx : x ≠ 0) :
    X45_2 r i ↔ ∀ n : ℕ, TaxInternational.pv r n (x * (1 + i) ^ n) = x := interest_normal_iff hr hx

def X46_2 (r i : ℝ) : Prop := i = r

theorem X46_2_iff {r i x : ℝ} (hr : 0 < 1 + r) (hx : x ≠ 0) :
    X46_2 r i ↔ ∀ n : ℕ, TaxInternational.pv r n (x * (1 + i) ^ n) = x := interest_normal_iff hr hx

end Interest

section X46

def X46_4 (F x : ℝ) : Prop := F ≤ x ∧ x ≤ F

theorem X46_4_iff (F x : ℝ) : X46_4 F x ↔ ∀ g, TaxInternational.exitW g F F ≤ TaxInternational.exitW g F x := by
  constructor
  · rintro ⟨h1, h2⟩ g
    rw [le_antisymm h2 h1]
  · intro h
    by_contra hc
    have hne : x ≠ F := fun e => hc ⟨e.ge, e.le⟩
    obtain ⟨g, hg⟩ := TaxInternational.exit_charge_unique hne
    exact absurd (h g) (not_le.2 hg)

end X46

section X47

def X47_2 (lam V K : ℝ) : Prop := K < lam * V

theorem X47_2_iff {W : World} {C : Contract W} {l0 lE : C.Law} {lam V K : ℝ} (share : C.State → W.Being → ℝ)
    (hsh : ∀ s b, 0 ≤ share s b) (hpos : ∃ s b, 0 < share s b)
    (hMR : ∀ s b, C.welfare lE s b - C.welfare l0 s b = share s b * (lam * V - K)) :
    X47_2 lam V K ↔ C.ParetoBetter lE l0 := by
  unfold X47_2
  constructor
  · intro hK
    refine ⟨fun s b => ?_, ?_⟩
    · have := mul_nonneg (hsh s b) (sub_nonneg.2 hK.le); linarith [hMR s b]
    · obtain ⟨s, b, hb⟩ := hpos
      refine ⟨s, b, ?_⟩
      have := mul_pos hb (sub_pos.2 hK); linarith [hMR s b]
  · rintro ⟨-, s, b, hlt⟩
    by_contra hc
    have : share s b * (lam * V - K) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hsh s b) (by linarith [le_of_not_gt hc])
    linarith [hMR s b]

end X47

end Tax
end Clauses
end Lex
