import Lex.TaxBases
import Lex.SharesGain

open Finset Filter

namespace Lex.TaxInternational

open Contract

section Neutrality

variable {I J : Type*}

def CEN (τ : I → J → ℝ) : Prop := ∀ i j j', τ i j = τ i j'

def CIN (τ : I → J → ℝ) : Prop := ∀ i i' j, τ i j = τ i' j

def CON (τ : I → J → ℝ) : Prop := ∀ i i' j j', τ i j - τ i j' = τ i' j - τ i' j'

theorem CEN.con {τ : I → J → ℝ} (h : CEN τ) : CON τ := fun i i' j j' => by
  rw [h i j j', h i' j j']; ring

theorem CIN.con {τ : I → J → ℝ} (h : CIN τ) : CON τ := fun i i' j j' => by
  rw [h i i' j, h i i' j']

theorem CEN.wedge_zero {τ : I → J → ℝ} (h : CEN τ) (i : I) (j j' : J) : τ i j - τ i j' = 0 := by
  rw [h i j j']; ring

theorem cen_cin_iff {τ : I → J → ℝ} : CEN τ ∧ CIN τ ↔ ∀ i i' j j', τ i j = τ i' j' := by
  constructor
  · rintro ⟨hE, hI⟩ i i' j j'
    rw [hE i j j', hI i i' j']
  · intro h
    exact ⟨fun i j j' => h i i j j', fun i i' j => h i i' j j⟩

theorem all_three_iff {τ : I → J → ℝ} : CEN τ ∧ CIN τ ∧ CON τ ↔ ∀ i i' j j', τ i j = τ i' j' := by
  constructor
  · rintro ⟨hE, hI, -⟩
    exact cen_cin_iff.1 ⟨hE, hI⟩
  · intro h
    obtain ⟨hE, hI⟩ := cen_cin_iff.2 h
    exact ⟨hE, hI, hE.con⟩

theorem not_all_three {τ : I → J → ℝ} (h : ∃ i i' j j', τ i j ≠ τ i' j') : ¬ (CEN τ ∧ CIN τ) := by
  obtain ⟨i, i', j, j', hne⟩ := h
  intro hc
  exact hne (cen_cin_iff.1 hc i i' j j')

theorem credit_cen (r : I → ℝ) : CEN (fun i (_ : J) => r i) := fun _ _ _ => rfl

theorem credit_cin_iff [Nonempty J] (r : I → ℝ) : CIN (fun i (_ : J) => r i) ↔ ∀ i i', r i = r i' :=
  ⟨fun h i i' => h i i' (Classical.arbitrary J), fun h i i' _ => h i i'⟩

theorem exemption_cin (s : J → ℝ) : CIN (fun (_ : I) j => s j) := fun _ _ _ => rfl

theorem exemption_cen_iff [Nonempty I] (s : J → ℝ) : CEN (fun (_ : I) j => s j) ↔ ∀ j j', s j = s j' :=
  ⟨fun h j j' => h (Classical.arbitrary I) j j', fun h _ j j' => h j j'⟩

theorem deduction_not_con {r : I → ℝ} {s : J → ℝ} {i i' : I} {j j' : J} (hr : r i ≠ r i') (hs : s j ≠ s j') :
    ¬ CON (fun i j => s j + r i * (1 - s j)) := by
  intro h
  have e : (s j + r i * (1 - s j)) - (s j' + r i * (1 - s j')) =
      (s j + r i' * (1 - s j)) - (s j' + r i' * (1 - s j')) := h i i' j j'
  have hz : (r i - r i') * (s j' - s j) = 0 := by linear_combination e
  rcases mul_eq_zero.1 hz with h1 | h1
  · exact hr (by linarith)
  · exact hs (by linarith)

theorem deduction_not_cen_cin {r : I → ℝ} {s : J → ℝ} {i i' : I} {j j' : J} (hr : r i ≠ r i')
    (hs : s j ≠ s j') : ¬ CEN (fun i j => s j + r i * (1 - s j)) ∧ ¬ CIN (fun i j => s j + r i * (1 - s j)) :=
  ⟨fun h => deduction_not_con hr hs h.con, fun h => deduction_not_con hr hs h.con⟩

theorem limited_credit_not_con :
    ¬ CON (fun (i : Fin 2) (j : Fin 2) => max (![1 / 5, 2 / 5] i : ℝ) (![0, 3 / 10] j)) := by
  intro h
  have e := h 0 1 0 1
  norm_num [max_def] at e

theorem const_all_three (c : ℝ) :
    CEN (fun (_ : I) (_ : J) => c) ∧ CIN (fun (_ : I) (_ : J) => c) ∧ CON (fun (_ : I) (_ : J) => c) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Neutrality

section Location

noncomputable def out (a₁ a₂ K k : ℝ) : ℝ := a₁ * k - k ^ 2 / 2 + (a₂ * (K - k) - (K - k) ^ 2 / 2)

noncomputable def kEq (a₁ a₂ K d : ℝ) : ℝ := (a₁ - a₂ + K - d) / 2

theorem kEq_spec (a₁ a₂ K d : ℝ) : a₁ - kEq a₁ a₂ K d - d = a₂ - (K - kEq a₁ a₂ K d) := by
  unfold kEq; ring

theorem kEq_unique {a₁ a₂ K d k : ℝ} (h : a₁ - k - d = a₂ - (K - k)) : k = kEq a₁ a₂ K d := by
  unfold kEq; linarith

theorem out_gap (a₁ a₂ K k : ℝ) : out a₁ a₂ K (kEq a₁ a₂ K 0) - out a₁ a₂ K k = (k - kEq a₁ a₂ K 0) ^ 2 := by
  unfold out kEq; ring

theorem location_best (a₁ a₂ K k : ℝ) : out a₁ a₂ K k ≤ out a₁ a₂ K (kEq a₁ a₂ K 0) := by
  have := out_gap a₁ a₂ K k
  nlinarith [sq_nonneg (k - kEq a₁ a₂ K 0)]

theorem location_loss (a₁ a₂ K d : ℝ) :
    out a₁ a₂ K (kEq a₁ a₂ K 0) - out a₁ a₂ K (kEq a₁ a₂ K d) = d ^ 2 / 4 := by
  unfold out kEq; ring

theorem location_loss_pos {a₁ a₂ K d : ℝ} (hd : d ≠ 0) :
    out a₁ a₂ K (kEq a₁ a₂ K d) < out a₁ a₂ K (kEq a₁ a₂ K 0) := by
  have := location_loss a₁ a₂ K d
  have : 0 < d ^ 2 := by positivity
  linarith

noncomputable def worldY (a₁ a₂ K k : ℝ) : ℝ := a₁ * k - k ^ 2 / 2 + a₂ * (K - k)

noncomputable def natY (a₁ a₂ s K k : ℝ) : ℝ := a₁ * k - k ^ 2 / 2 + (1 - s) * a₂ * (K - k)

theorem world_gap (a₁ a₂ K k : ℝ) : worldY a₁ a₂ K (a₁ - a₂) - worldY a₁ a₂ K k = (k - (a₁ - a₂)) ^ 2 / 2 := by
  unfold worldY; ring

theorem nat_gap (a₁ a₂ s K k : ℝ) :
    natY a₁ a₂ s K (a₁ - (1 - s) * a₂) - natY a₁ a₂ s K k = (k - (a₁ - (1 - s) * a₂)) ^ 2 / 2 := by
  unfold natY; ring

theorem deduction_choice {a₁ a₂ s r k : ℝ} (hr : r < 1) :
    ((1 - r) * (a₁ - k) = (1 - r) * ((1 - s) * a₂) ↔ k = a₁ - (1 - s) * a₂) ∧
      ((1 - r) * (a₁ - k) = (1 - r) * a₂ ↔ k = a₁ - a₂) := by
  have h0 : (1 - r) ≠ 0 := by linarith
  constructor
  · constructor
    · intro h; have := mul_left_cancel₀ h0 h; linarith
    · intro h; rw [h]; ring
  · constructor
    · intro h; have := mul_left_cancel₀ h0 h; linarith
    · intro h; rw [h]; ring

theorem national_gain (a₁ a₂ s K : ℝ) :
    natY a₁ a₂ s K (a₁ - (1 - s) * a₂) - natY a₁ a₂ s K (a₁ - a₂) = (s * a₂) ^ 2 / 2 := by
  unfold natY; ring

theorem national_rule_loss (a₁ a₂ s K : ℝ) :
    worldY a₁ a₂ K (a₁ - a₂) - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) = (s * a₂) ^ 2 / 2 := by
  unfold worldY; ring

end Location

section Assignment

theorem source_schedule_le {ι : Type*} {T : ℝ → ℝ} (hT : ConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) (S : Finset ι)
    (y : ι → ℝ) (hy : ∀ i ∈ S, 0 ≤ y i) : ∑ i ∈ S, T (y i) ≤ T (∑ i ∈ S, y i) :=
  TaxBases.split_gifts_le hT h0 S y hy

theorem source_schedule_lt {T : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) (h0 : T 0 = 0) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : T a + T b < T (a + b) := by
  have hs : 0 < a + b := by linarith
  have hne : a + b ≠ 0 := hs.ne'
  have hx : a + b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 hs.le
  have hz : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 le_rfl
  have h1 := hT.2 hx hz hne (div_pos ha hs) (div_pos hb hs) (by rw [← add_div]; exact div_self hne)
  have h2 := hT.2 hx hz hne (div_pos hb hs) (div_pos ha hs) (by rw [← add_div, add_comm]; exact div_self hne)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h1 h2
  have e1 : a / (a + b) * (a + b) = a := by field_simp
  have e2 : b / (a + b) * (a + b) = b := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have e3 : a / (a + b) * T (a + b) + b / (a + b) * T (a + b) = T (a + b) := by
    rw [← add_mul, ← add_div, div_self hne, one_mul]
  linarith

theorem reach_loss {μ θ t R : ℝ} (hμ : 0 < μ) (hθ : θ < 1) (ht : 0 < t) (hR : 0 < R) :
    0 < μ * ((1 - θ) * (t * R)) := by
  have : 0 < 1 - θ := by linarith
  positivity

end Assignment

section Pricing

noncomputable def base₁ (P₁ M p π : ℝ) : ℝ := P₁ - (π - p) * M

noncomputable def base₂ (P₂ M p π : ℝ) : ℝ := P₂ + (π - p) * M

noncomputable def groupTax (t₁ t₂ P₁ P₂ M p π : ℝ) : ℝ := t₁ * base₁ P₁ M p π + t₂ * base₂ P₂ M p π

theorem arm_length_bases (P₁ P₂ M p : ℝ) : base₁ P₁ M p p = P₁ ∧ base₂ P₂ M p p = P₂ := by
  unfold base₁ base₂; constructor <;> ring

theorem groupTax_sub (t₁ t₂ P₁ P₂ M p π : ℝ) :
    groupTax t₁ t₂ P₁ P₂ M p π - groupTax t₁ t₂ P₁ P₂ M p p = -((t₁ - t₂) * (π - p) * M) := by
  unfold groupTax base₁ base₂; ring

theorem shift_best {t₁ t₂ P₁ P₂ M p δ π : ℝ} (ht : t₂ < t₁) (hM : 0 < M) (hπ : π ≤ p + δ) :
    groupTax t₁ t₂ P₁ P₂ M p (p + δ) ≤ groupTax t₁ t₂ P₁ P₂ M p π ∧
      (π < p + δ → groupTax t₁ t₂ P₁ P₂ M p (p + δ) < groupTax t₁ t₂ P₁ P₂ M p π) := by
  have e : groupTax t₁ t₂ P₁ P₂ M p π - groupTax t₁ t₂ P₁ P₂ M p (p + δ) = (t₁ - t₂) * (p + δ - π) * M := by
    unfold groupTax base₁ base₂; ring
  constructor
  · have := mul_nonneg (mul_nonneg (sub_pos.2 ht).le (sub_nonneg.2 hπ)) hM.le
    linarith
  · intro h
    have := mul_pos (mul_pos (sub_pos.2 ht) (sub_pos.2 h)) hM
    linarith

theorem base_sum_invariant (P₁ P₂ M p π : ℝ) : base₁ P₁ M p π + base₂ P₂ M p π = P₁ + P₂ := by
  unfold base₁ base₂; ring

noncomputable def formulaTax (t₁ t₂ w P₁ P₂ M p π : ℝ) : ℝ :=
  t₁ * (w * (base₁ P₁ M p π + base₂ P₂ M p π)) + t₂ * ((1 - w) * (base₁ P₁ M p π + base₂ P₂ M p π))

theorem formula_shift_proof (t₁ t₂ w P₁ P₂ M p π : ℝ) :
    formulaTax t₁ t₂ w P₁ P₂ M p π = formulaTax t₁ t₂ w P₁ P₂ M p p := by
  unfold formulaTax; rw [base_sum_invariant, base_sum_invariant]

noncomputable def factorTax (t₁ t₂ L₁ L P : ℝ) : ℝ := t₁ * (L₁ / L * P) + t₂ * ((L - L₁) / L * P)

theorem formula_factor_wedge (t₁ t₂ L₁ L P e : ℝ) :
    factorTax t₁ t₂ L₁ L P - factorTax t₁ t₂ (L₁ - e) L P = (t₁ - t₂) * P * e / L := by
  unfold factorTax; ring

theorem destination_shift_proof (D X K M π π' : ℝ) :
    TaxBases.dbcftBase D X K M π' = TaxBases.dbcftBase D X K M π :=
  (TaxBases.dbcft_shift_proof D X K M π π').1

theorem no_rule_loss {μ t₁ t₂ δ M : ℝ} (hμ : 0 < μ) (ht : t₂ < t₁) (hδ : 0 < δ) (hM : 0 < M) :
    0 < μ * ((t₁ - t₂) * δ * M) := by
  have := sub_pos.2 ht
  positivity

end Pricing

section Deferral

noncomputable def pv (r : ℝ) (n : ℕ) (x : ℝ) : ℝ := x / (1 + r) ^ n

theorem deferral_lowers {τ Y r : ℝ} {n : ℕ} (hτ : 0 < τ) (hY : 0 < Y) (hr : 0 < r) (hn : 0 < n) :
    pv r n (τ * Y) < τ * Y :=
  div_lt_self (mul_pos hτ hY) (one_lt_pow₀ (by linarith) hn.ne')

theorem interest_charge_neutral {r : ℝ} (hr : 0 < 1 + r) (τ Y : ℝ) (n : ℕ) :
    pv r n (τ * Y * (1 + r) ^ n) = τ * Y := by
  unfold pv; rw [mul_div_assoc, div_self (pow_ne_zero n hr.ne'), mul_one]

theorem deferral_wedge_pos {τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) :
    0 < τ - τ / (1 + r) ^ n := by
  have := div_lt_self hτ (one_lt_pow₀ (by linarith : 1 < 1 + r) hn.ne')
  linarith

end Deferral

section Exit

noncomputable def exitW (g F x : ℝ) : ℝ := if x ≤ g + F then g else 0

theorem exit_charge_best (g F x : ℝ) : exitW g F x ≤ exitW g F F := by
  unfold exitW
  split_ifs with h1 h2 h2 <;> linarith

theorem exit_charge_unique {F x : ℝ} (hx : x ≠ F) : ∃ g, exitW g F x < exitW g F F := by
  refine ⟨(x - F) / 2, ?_⟩
  rcases lt_or_gt_of_ne hx with h | h <;> unfold exitW <;> split_ifs <;> linarith

theorem exit_idle {g F x : ℝ} (h : (x ≤ g + F ∧ F ≤ g + F) ∨ (g + F < x ∧ g + F < F)) :
    exitW g F x = exitW g F F := by
  unfold exitW
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> first | rfl | linarith

theorem netLoss_eq (τ A E E' : ℝ) : (τ * A + E) - E' = τ * A + (E - E') := by ring

theorem accrued_gains_charge_best (g τ A E x : ℝ) :
    (τ * A + E) - E = τ * A ∧ exitW g ((τ * A + E) - E) x ≤ exitW g ((τ * A + E) - E) (τ * A) := by
  have e : (τ * A + E) - E = τ * A := by ring
  refine ⟨e, ?_⟩
  rw [e]
  exact exit_charge_best g (τ * A) x

theorem stepup_needed {τ τ' A E : ℝ} (h : τ' * A ≠ 0) :
    (τ * A + E) - (τ' * A + E) = (τ - τ') * A ∧
      ∃ g, exitW g ((τ - τ') * A) (τ * A) < exitW g ((τ - τ') * A) ((τ - τ') * A) := by
  refine ⟨by ring, exit_charge_unique ?_⟩
  intro hc
  apply h
  linarith

end Exit

section Minimum

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem minimum_binds {a κ β ν m : ℝ} (hβ : 0 < β) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J)
    (hm : Tax.tNash J κ β ν ≤ m) (i : J) {x : ℝ} (hx : m ≤ x) :
    Tax.Wj a κ β ν (Function.update (fun _ : J => m) i x) i ≤ Tax.Wj a κ β ν (fun _ : J => m) i ∧
      (m < x → Tax.Wj a κ β ν (Function.update (fun _ : J => m) i x) i < Tax.Wj a κ β ν (fun _ : J => m) i) := by
  obtain ⟨hm0, hm1⟩ := Tax.mfrac_pos (J := J) hn
  have hν0 : 0 < ν := by linarith
  have hP : 0 < ν * β * Tax.mfrac J := mul_pos (mul_pos hν0 hβ) hm0
  have hT : ν * β * Tax.mfrac J * Tax.tNash J κ β ν = κ * (ν - 1) := by
    unfold Tax.tNash
    field_simp
  have hL : κ * (ν - 1) - ν * β * Tax.mfrac J * m ≤ 0 := by
    rw [← hT]
    nlinarith [mul_le_mul_of_nonneg_left hm hP.le]
  have hQ : 0 < β * Tax.mfrac J * (ν - Tax.mfrac J / 2) := mul_pos (mul_pos hβ hm0) (by linarith)
  have e := Tax.deviation (a := a) (κ := κ) (ν := ν) hβ m (x - m) i
  rw [add_sub_cancel] at e
  have h1 : (x - m) * (κ * (ν - 1) - ν * β * Tax.mfrac J * m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx) hL
  constructor
  · nlinarith [mul_nonneg hQ.le (sq_nonneg (x - m))]
  · intro hlt
    have : 0 < (x - m) ^ 2 := by have := sub_pos.2 hlt; positivity
    nlinarith [mul_pos hQ this]

theorem unenforced_minimum_unravels {a κ β ν m : ℝ} (hβ : 0 < β) (hν : 1 < ν) (hn : 2 ≤ Fintype.card J)
    (hm : m ≠ Tax.tNash J κ β ν) :
    ∃ i x, Tax.Wj a κ β ν (fun _ : J => m) i < Tax.Wj a κ β ν (Function.update (fun _ : J => m) i x) i := by
  by_contra h
  push Not at h
  exact hm ((Tax.symmetric_nash (a := a) hβ hν hn).2 m h)

end Minimum

section Veil

variable {W : World} {C : Contract W}

theorem wedge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {a₁ a₂ K d : ℝ} (hd : d ≠ 0) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - out a₁ a₂ K (kEq a₁ a₂ K d) =
      Contract.total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s, location_loss_pos (a₁ := a₁) (a₂ := a₂) (K := K) hd]⟩

theorem wedge_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {a₁ a₂ K d : ℝ} (hd : d ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - out a₁ a₂ K (kEq a₁ a₂ K d) = total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) :
    ¬ C.Justified l :=
  wedge_not_justified_of_sharesGain hd
    (hTr.sharesGain hl' fun s => by linarith [hacc s, location_loss_pos (a₁ := a₁) (a₂ := a₂) (K := K) hd]) hout hacc

theorem national_rule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {a₁ a₂ s K : ℝ} (hs : s * a₂ ≠ 0) (hS : Contract.SharesGain C G l l')
    (hout : ∀ st b, b ∉ G → C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ st, Contract.total C G l st - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
      Contract.total C G l' st - worldY a₁ a₂ K (a₁ - a₂)) : ¬ C.Justified l := by
  have hlt : worldY a₁ a₂ K (a₁ - (1 - s) * a₂) < worldY a₁ a₂ K (a₁ - a₂) := by
    have := national_rule_loss a₁ a₂ s K
    have : 0 < (s * a₂) ^ 2 := by positivity
    linarith
  obtain ⟨st⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨st, by linarith [hacc st]⟩

theorem national_rule_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {a₁ a₂ s K : ℝ} (hs : s * a₂ ≠ 0) (hl' : l' ∈ C.feasible)
    (hout : ∀ st b, b ∉ G → C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ st, total C G l st - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
      total C G l' st - worldY a₁ a₂ K (a₁ - a₂)) :
    ¬ C.Justified l := by
  have hlt : worldY a₁ a₂ K (a₁ - (1 - s) * a₂) < worldY a₁ a₂ K (a₁ - a₂) := by
    have := national_rule_loss a₁ a₂ s K
    have : 0 < (s * a₂) ^ 2 := by positivity
    linarith
  exact national_rule_not_justified_of_sharesGain hs (hTr.sharesGain hl' fun st => by linarith [hacc st])
    hout hacc

theorem reach_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {μ θ t R c : ℝ} (hc : c < μ * ((1 - θ) * (t * R))) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (-(μ * ((1 - θ) * (t * R)))) = Contract.total C G l' s - (-c)) :
    ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s, hc]⟩

theorem reach_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {μ θ t R c : ℝ} (hc : c < μ * ((1 - θ) * (t * R))) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-(μ * ((1 - θ) * (t * R)))) = total C G l' s - (-c)) :
    ¬ C.Justified l :=
  reach_not_justified_of_sharesGain hc (hTr.sharesGain hl' fun s => by linarith [hacc s]) hout hacc

theorem costlier_rule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {cA cR : ℝ} (hc : cR < cA) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (-cA) = Contract.total C G l' s - (-cR)) : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s, hc]⟩

theorem costlier_rule_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {cA cR : ℝ} (hc : cR < cA) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - (-cA) = total C G l' s - (-cR)) : ¬ C.Justified l :=
  costlier_rule_not_justified_of_sharesGain hc (hTr.sharesGain hl' fun s => by linarith [hacc s]) hout hacc

theorem deferral_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {a₁ a₂ K τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - out a₁ a₂ K (kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      Contract.total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l :=
  wedge_not_justified_of_sharesGain (deferral_wedge_pos hτ hr hn).ne' hS hout hacc

theorem deferral_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {a₁ a₂ K τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - out a₁ a₂ K (kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l :=
  deferral_not_justified_of_sharesGain hτ hr hn
    (hTr.sharesGain hl' fun s => by
      linarith [hacc s, location_loss_pos (a₁ := a₁) (a₂ := a₂) (K := K) (deferral_wedge_pos hτ hr hn).ne'])
    hout hacc

theorem exit_charge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {g F x : ℝ} (hlt : exitW g F x < exitW g F F) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - exitW g F x = Contract.total C G l' s - exitW g F F) :
    ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s, hlt]⟩

theorem exit_charge_not_justified [Nonempty C.State] {G : Finset W.Being} (hTr : Transfers C G) {l l' : C.Law}
    {g F x : ℝ} (hlt : exitW g F x < exitW g F F) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, total C G l s - exitW g F x = total C G l' s - exitW g F F) : ¬ C.Justified l :=
  exit_charge_not_justified_of_sharesGain hlt (hTr.sharesGain hl' fun s => by linarith [hacc s]) hout hacc

end Veil

namespace Models

open Worlds.Gen3 (world B3 econS econS_value econS_badMinority allocC allocC_transfers)

noncomputable def lW : Fin 3 → B3 → ℝ := fun _ => ![7 / 4, 0, 0]

noncomputable def lC : Fin 3 → B3 → ℝ := fun _ => ![2, 0, 0]

theorem wedge_numbers : out 2 0 2 (kEq 2 0 2 0) = 2 ∧ out 2 0 2 (kEq 2 0 2 1) = 7 / 4 := by
  constructor <;> norm_num [out, kEq]

theorem wedge_model : ¬ (allocC fun _ => 2).Justified lW ∧ BadMinority (allocC fun _ => 2) := by
  have : Nonempty (allocC fun _ => (2 : ℝ)).State := ⟨(0 : Fin 3)⟩
  refine ⟨wedge_not_justified (G := {0, 1}) (l' := lC) (a₁ := 2) (a₂ := 0) (K := 2) (d := 1)
    (allocC_transfers _) one_ne_zero (fun s => ⟨by norm_num [lC], by norm_num [lC]⟩) (fun s b hb => ?_)
    (fun s => ?_), econS_badMinority⟩
  · fin_cases b <;> simp_all [lW, lC]
  · rw [wedge_numbers.1, wedge_numbers.2]
    simp [Contract.total, lW, lC]

noncomputable def wN (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 0, 1] b else ![1, 1 / 2, 1] b

theorem transfers_needed :
    (econS Bool Set.univ wN).Justified true ∧ (econS Bool Set.univ wN).Justified false ∧
      (∀ s, total (econS Bool Set.univ wN) Finset.univ false s < total (econS Bool Set.univ wN) Finset.univ true s) ∧
      BadMinority (econS Bool Set.univ wN) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun s => ?_, econS_badMinority⟩
  · cases l'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wN]
    · exact superior_irrefl _
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (1 / 2)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wN, min_def]
  · simp [Contract.total, Fin.sum_univ_three, wN]
    norm_num

noncomputable def lHigh : Fin 3 → B3 → ℝ := fun _ => ![0, 0, 0]

noncomputable def lExact : Fin 3 → B3 → ℝ := fun _ => ![1, 0, 0]

noncomputable def lNone : Fin 3 → B3 → ℝ := fun _ => ![-1 / 2, 0, 0]

theorem exit_model :
    exitW 1 1 3 = 0 ∧ exitW 1 1 1 = 1 ∧ exitW (-1 / 2) 1 0 = -1 / 2 ∧ exitW (-1 / 2) 1 1 = 0 ∧
      ¬ (allocC fun _ => 1).Justified lHigh ∧ ¬ (allocC fun _ => 0).Justified lNone ∧
      BadMinority (allocC fun _ => 1) := by
  have e1 : exitW 1 1 3 = 0 := by norm_num [exitW]
  have e2 : exitW 1 1 1 = 1 := by norm_num [exitW]
  have e3 : exitW (-1 / 2) 1 0 = -1 / 2 := by norm_num [exitW]
  have e4 : exitW (-1 / 2) 1 1 = 0 := by norm_num [exitW]
  refine ⟨e1, e2, e3, e4, ?_, ?_, econS_badMinority⟩
  · have : Nonempty (allocC fun _ => (1 : ℝ)).State := ⟨(0 : Fin 3)⟩
    refine exit_charge_not_justified (G := {0, 1}) (l' := lExact) (g := 1) (F := 1) (x := 3)
      (allocC_transfers _) (by rw [e1, e2]; norm_num) (fun s => ⟨by norm_num [lExact], by norm_num [lExact]⟩)
      (fun s b hb => ?_) (fun s => ?_)
    · fin_cases b <;> simp_all [lHigh, lExact]
    · rw [e1, e2]
      simp [Contract.total, lHigh, lExact]
  · have : Nonempty (allocC fun _ => (0 : ℝ)).State := ⟨(0 : Fin 3)⟩
    refine exit_charge_not_justified (G := {0, 1}) (l' := lHigh) (g := -1 / 2) (F := 1) (x := 0)
      (allocC_transfers _) (by rw [e3, e4]; norm_num) (fun s => ⟨by norm_num [lHigh], by norm_num [lHigh]⟩)
      (fun s b hb => ?_) (fun s => ?_)
    · fin_cases b <;> simp_all [lNone, lHigh]
    · rw [e3, e4]
      simp [Contract.total, lNone, lHigh]

theorem minimum_instance (a x : ℝ) (hx : 2 ≤ x) (i : Fin 2) :
    Tax.Wj a 1 1 2 (Function.update (fun _ : Fin 2 => (2 : ℝ)) i x) i ≤ Tax.Wj a 1 1 2 (fun _ : Fin 2 => 2) i :=
  (minimum_binds (a := a) one_pos (by norm_num) (by simp) (by rw [Tax.Models.tNash_model]; norm_num) i hx).1

theorem minimum_needs_enforcement (a : ℝ) :
    ∃ i x, Tax.Wj a 1 1 2 (fun _ : Fin 2 => (2 : ℝ)) i < Tax.Wj a 1 1 2 (Function.update (fun _ : Fin 2 => 2) i x) i :=
  unenforced_minimum_unravels one_pos (by norm_num) (by simp) (by rw [Tax.Models.tNash_model]; norm_num)

end Models

end Lex.TaxInternational
