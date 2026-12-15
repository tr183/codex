import Lex.CriminalGeneral
import Lex.Lineages
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Sanctions

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger Excess)
open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {W : World} {C : Contract W}

section DayFines

def fineLoss (u : ℝ → ℝ) (w F : ℝ) : ℝ := u w - u (w - F)

def DetersAt (u : ℝ → ℝ) (p g w F : ℝ) : Prop := g ≤ p * fineLoss u w F

theorem fineLoss_id (w F : ℝ) : fineLoss id w F = F := by
  unfold fineLoss
  simp only [id]
  ring

theorem money_deters_iff {p G F : ℝ} (hp : 0 < p) : G ≤ p * F ↔ G / p ≤ F := by
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem fineLoss_anti {u : ℝ → ℝ} (hu : Chooser u) {w w' F : ℝ} (hF : 0 ≤ F) (hw : w ≤ w') :
    fineLoss u w' F ≤ fineLoss u w F := by
  unfold fineLoss
  exact Contract.chooser_incr hu (a := w - F) (b := w) (c := w' - F) (d := w') (by linarith) (by linarith) (by ring)

theorem fineLoss_mono {u : ℝ → ℝ} (hu : Monotone u) (w : ℝ) {F F' : ℝ} (h : F ≤ F') :
    fineLoss u w F ≤ fineLoss u w F' := by
  unfold fineLoss
  linarith [hu (show w - F' ≤ w - F by linarith)]

theorem detersAt_of_richer {u : ℝ → ℝ} (hu : Chooser u) {p g w w' F : ℝ} (hp : 0 ≤ p) (hF : 0 ≤ F)
    (hw : w ≤ w') (h : DetersAt u p g w' F) : DetersAt u p g w F :=
  le_trans h (mul_le_mul_of_nonneg_left (fineLoss_anti hu hF hw) hp)

theorem flat_unequal {u : ℝ → ℝ} {p w w' F : ℝ} (hp : 0 < p) (hlt : fineLoss u w' F < fineLoss u w F) :
    ∃ g, DetersAt u p g w F ∧ ¬ DetersAt u p g w' F :=
  ⟨p * fineLoss u w F, le_rfl, fun h => (not_le.2 (mul_lt_mul_of_pos_left hlt hp)) h⟩

theorem flat_takes_at_least {u : ℝ → ℝ} (hu : Chooser u) {k w wmax F : ℝ} (hF : 0 ≤ F) (hw : w ≤ wmax)
    (h : k ≤ fineLoss u wmax F) : k ≤ fineLoss u w F :=
  h.trans (fineLoss_anti hu hF hw)

theorem log_dayFine {w θ : ℝ} (hw : 0 < w) (hθ : θ < 1) : fineLoss Real.log w (θ * w) = - Real.log (1 - θ) := by
  unfold fineLoss
  rw [show w - θ * w = (1 - θ) * w by ring, Real.log_mul (sub_pos.2 hθ).ne' hw.ne']
  ring

theorem log_dayFine_exact {w : ℝ} (hw : 0 < w) (k : ℝ) : fineLoss Real.log w ((1 - Real.exp (-k)) * w) = k := by
  rw [log_dayFine hw (by linarith [Real.exp_pos (-k)]),
    show (1 : ℝ) - (1 - Real.exp (-k)) = Real.exp (-k) by ring, Real.log_exp]
  ring

theorem log_dayFine_deters_iff {p g w θ : ℝ} (hw : 0 < w) (hθ : θ < 1) :
    DetersAt Real.log p g w (θ * w) ↔ g ≤ p * (- Real.log (1 - θ)) := by
  unfold DetersAt
  rw [log_dayFine hw hθ]

theorem log_flat_strict {w w' F : ℝ} (hF : 0 < F) (hFw : F < w) (hw : w < w') :
    fineLoss Real.log w' F < fineLoss Real.log w F := by
  unfold fineLoss
  have h1 : 0 < w - F := by linarith
  have h2 : 0 < w' - F := by linarith
  have h3 : 0 < w := by linarith
  have h4 : 0 < w' := by linarith
  have key : Real.log (w' * (w - F)) < Real.log (w * (w' - F)) :=
    Real.log_lt_log (mul_pos h4 h1) (by nlinarith)
  rw [Real.log_mul h4.ne' h1.ne', Real.log_mul h3.ne' h2.ne'] at key
  linarith

structure DayFines (L : Ledger C) (lD lF : C.Law) where
  conv : C.State → W.Being → Prop
  k : ℝ
  flat : W.Being → ℝ
  same_conduct : C.act lD = C.act lF
  day_conv : ∀ s b, conv s b → L.burden lD s b = k
  flat_conv : ∀ s b, conv s b → L.burden lF s b = flat b
  not_conv : ∀ s b, ¬ conv s b → L.burden lD s b = L.burden lF s b
  deters_all : ∀ b, k ≤ flat b

namespace DayFines

variable {L : Ledger C} {lD lF : C.Law} (D : DayFines L lD lF)

include D in

theorem burden_le (s : C.State) (b : W.Being) : L.burden lD s b ≤ L.burden lF s b := by
  by_cases hc : D.conv s b
  · rw [D.day_conv s b hc, D.flat_conv s b hc]
    exact D.deters_all b
  · rw [D.not_conv s b hc]

theorem superior (hr : ∀ s b, L.receipt lD s b = L.receipt lF s b) (hs : ∃ s b, D.conv s b ∧ D.k < D.flat b) :
    C.Superior lD lF := by
  obtain ⟨s, b, hc, hk⟩ := hs
  refine L.superior_of_same_conduct D.same_conduct D.burden_le (fun s b => (hr s b).ge) ⟨s, b, Or.inl ?_⟩
  rw [D.day_conv s b hc, D.flat_conv s b hc]
  exact hk

theorem flat_not_justified (hr : ∀ s b, L.receipt lD s b = L.receipt lF s b) (hD : lD ∈ C.feasible)
    (hs : ∃ s b, D.conv s b ∧ D.k < D.flat b) : ¬ C.Justified lF :=
  fun hj => hj.2 lD hD (D.superior hr hs)

end DayFines

end DayFines

section Confiscation

theorem confiscation_deters_iff {p G F : ℝ} : G ≤ p * (G + F) ↔ (1 - p) * G ≤ p * F := by
  constructor <;> intro h <;> linarith

theorem confiscation_deters_more {p G A : ℝ} (hp : 0 ≤ p) (hG : 0 ≤ G) (h : G ≤ p * A) : G ≤ p * (G + A) := by
  nlinarith [mul_nonneg hp hG]

theorem confiscation_strict {p A : ℝ} (hp : 0 < p) (hA : 0 < A) :
    ∃ G, p * A < G ∧ G ≤ p * (G + A) := by
  refine ⟨p * A * (1 + p), ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos hp hp) hA]
  · nlinarith [mul_pos (mul_pos (mul_pos hp hp) hp) hA]

theorem confiscation_superior (F : Windfalls C) {lN lK : C.Law} {o v : W.Being} {G : C.State → ℝ}
    (hG : ∀ s, 0 ≤ G s) (hpos : ∃ s, 0 < G s)
    (hgo : ∀ s, F.gets lK s o = F.gets lN s o - G s) (hwo : ∀ s, F.windfall lK s o = F.windfall lN s o - G s)
    (hv : ∀ s, C.welfare lK s v = C.welfare lN s v + G s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lK s b = C.welfare lN s b) : C.Superior lK lN := by
  have ho : ∀ s, C.welfare lK s o = C.welfare lN s o := fun s => by
    rw [F.welfare_eq, F.welfare_eq, hgo, hwo]
    ring
  obtain ⟨s₁, hs⟩ := hpos
  exact superior_of_paretoBetter (Contract.paretoBetter_of_pair (fun s => (ho s).ge)
    (fun s => by rw [hv]; linarith [hG s]) (fun s b hbo hbv => (hrest s b hbo hbv).ge)
    ⟨s₁, Or.inr (by rw [hv]; linarith)⟩)

theorem confiscation_before_prison (F : Windfalls C) {lP lC : C.Law} {o v : W.Being} {x : C.State → ℝ}
    (hx : ∀ s, 0 ≤ x s) (hpos : ∃ s, 0 < x s)
    (hgo : ∀ s, F.gets lC s o = F.gets lP s o) (hwo : ∀ s, F.windfall lC s o = F.windfall lP s o - x s)
    (hv : ∀ s, C.welfare lC s v = C.welfare lP s v + x s)
    (hrest : ∀ s b, b ≠ o → b ≠ v → C.welfare lC s b = C.welfare lP s b) : C.Superior lC lP := by
  have ho : ∀ s, C.welfare lC s o = C.welfare lP s o + x s := fun s => by
    rw [F.welfare_eq, F.welfare_eq, hgo, hwo]
    ring
  obtain ⟨s₁, hs⟩ := hpos
  exact superior_of_paretoBetter (Contract.paretoBetter_of_pair (fun s => by rw [ho]; linarith [hx s])
    (fun s => by rw [hv]; linarith [hx s]) (fun s b hbo hbv => (hrest s b hbo hbv).ge)
    ⟨s₁, Or.inr (by rw [hv]; linarith)⟩)

end Confiscation

section Imprisonment

theorem term_deters_iff {p v g t : ℝ} (hpv : 0 < p * v) : g ≤ p * (v * t) ↔ g / (p * v) ≤ t := by
  rw [div_le_iff₀ hpv]
  constructor <;> intro h <;> linarith

theorem term_lawful_iff (tD tI t : ℝ) : (tD ≤ t ∧ tI ≤ t) ↔ max tD tI ≤ t := max_le_iff.symm

theorem longer_term_not_justified (L : Ledger C) {lS lL : C.Law} (hl : lS ∈ C.feasible)
    (hact : C.act lS = C.act lL) (hr : ∀ s b, L.receipt lS s b = L.receipt lL s b)
    {conv : C.State → W.Being → Prop} {v t t' : ℝ} (hv : 0 < v) (htt : t < t')
    (hS : ∀ s b, conv s b → L.burden lS s b = v * t) (hL : ∀ s b, conv s b → L.burden lL s b = v * t')
    (hN : ∀ s b, ¬ conv s b → L.burden lL s b = L.burden lS s b) (hex : ∃ s b, conv s b) :
    ¬ C.Justified lL := by
  have hlt : v * t < v * t' := mul_lt_mul_of_pos_left htt hv
  have hsup : C.Superior lS lL := by
    refine L.superior_of_same_conduct hact (fun s b => ?_) (fun s b => (hr s b).ge) ?_
    · by_cases hc : conv s b
      · rw [hS s b hc, hL s b hc]
        exact hlt.le
      · rw [hN s b hc]
    · obtain ⟨s, b, hc⟩ := hex
      exact ⟨s, b, Or.inl (by rw [hS s b hc, hL s b hc]; exact hlt)⟩
  exact fun hj => hj.2 lS hl hsup

theorem humane_le {h v tH tM τ : ℝ} (hv : 0 ≤ v) (hvh : v ≤ h) (hτ : 0 ≤ τ) (heq : v * tM = h * tH) :
    v * min τ tM ≤ h * min τ tH := by
  rcases le_total τ tH with h1 | h1
  · rw [min_eq_left h1]
    calc v * min τ tM ≤ v * τ := mul_le_mul_of_nonneg_left (min_le_left _ _) hv
      _ ≤ h * τ := mul_le_mul_of_nonneg_right hvh hτ
  · rw [min_eq_right h1]
    calc v * min τ tM ≤ v * tM := mul_le_mul_of_nonneg_left (min_le_right _ _) hv
      _ = h * tH := heq

theorem humane_lt {h v tH tM τ : ℝ} (hv : 0 < v) (hvh : v < h) (hτ : 0 < τ) (hτM : τ < tM)
    (heq : v * tM = h * tH) : v * min τ tM < h * min τ tH := by
  rw [min_eq_left hτM.le]
  rcases le_total τ tH with h1 | h1
  · rw [min_eq_left h1]
    exact mul_lt_mul_of_pos_right hvh hτ
  · rw [min_eq_right h1, ← heq]
    exact mul_lt_mul_of_pos_left hτM hv

theorem humane_superior (L : Ledger C) {lM lH : C.Law} (hact : C.act lM = C.act lH)
    (hr : ∀ s b, L.receipt lM s b = L.receipt lH s b) {h v : ℝ} (hv : 0 < v) (hvh : v < h)
    {tH tM : W.Being → ℝ} (heq : ∀ b, v * tM b = h * tH b) {rel : C.State → W.Being → ℝ}
    (hrel : ∀ s b, 0 ≤ rel s b)
    (bM : ∀ s b, L.burden lM s b = v * min (rel s b) (tM b))
    (bH : ∀ s b, L.burden lH s b = h * min (rel s b) (tH b))
    (hearly : ∃ s b, 0 < rel s b ∧ rel s b < tM b) : C.Superior lM lH := by
  refine L.superior_of_same_conduct hact (fun s b => ?_) (fun s b => (hr s b).ge) ?_
  · rw [bM, bH]
    exact humane_le hv.le hvh.le (hrel s b) (heq b)
  · obtain ⟨s, b, h1, h2⟩ := hearly
    exact ⟨s, b, Or.inl (by rw [bM, bH]; exact humane_lt hv hvh h1 h2 (heq b))⟩

theorem harsh_not_protectsExAnte {lH lM : C.Law} (hM : lM ∈ C.feasible) {s : C.State} {b : W.Being}
    (hlt : C.suffering lM s b < C.suffering lH s b) (hc : ¬ C.consents lH s b)
    (hw : C.expWelfare lH b < C.expWelfare lM b)
    (hs : ∀ b', Contract.expSuffering C lM b' < Contract.expSuffering C lH b) :
    ¬ Contract.ProtectsExAnte C lH := by
  intro hP
  rcases hP s b lM hM hlt with h | h | ⟨b', -, h⟩
  · exact hc h
  · exact absurd h (not_le.2 hw)
  · exact absurd h (not_le.2 (hs b'))

theorem probation_complies_iff {q gb S : ℝ} (hq : 0 < q) : gb ≤ q * S ↔ gb / q ≤ S := by
  rw [div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem detention_pays_earlier {r : ℕ → ℝ} (hr : Antitone r) {d : ℝ} {m n : ℕ} (hmn : m ≤ n) (h : d ≤ r n) :
    d ≤ r m :=
  h.trans (hr hmn)

theorem parole_due {r : ℕ → ℝ} (hr : Antitone r) {d : ℝ} {m n : ℕ} (hnm : n ≤ m) (h : r n < d) : r m < d :=
  (hr hnm).trans_lt h

theorem review_gain (π N d r κ : ℝ) :
    (N * d - π * N * r) - (π * N * d - π * N * r + κ) = (1 - π) * N * d - κ := by
  ring

theorem review_pays_of_long {π d κ : ℝ} (hπ : π < 1) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → κ < (1 - π) * N * d := by
  have hc : 0 < (1 - π) * d := mul_pos (by linarith) hd
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (κ / ((1 - π) * d))
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : κ < N₀ * ((1 - π) * d) := (div_lt_iff₀ hc).1 hN₀
  nlinarith [mul_le_mul_of_nonneg_right h1 hc.le]

end Imprisonment

section Incapacitation

theorem incapacitation_pays_iff (ρ H d : ℝ) : 0 < ρ * H - d ↔ d < ρ * H := sub_pos

theorem detain_iff_posterior {π a c H d : ℝ} (hden : 0 < π * a + (1 - π) * c) :
    d < (π * a / (π * a + (1 - π) * c)) * H ↔ d * (π * a + (1 - π) * c) < π * a * H := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden]

theorem detention_by_kind_misjudges (k : Kind) {b : W.Being} (hb : W.actor b) :
    ∃ s, (W.kind b = k ∧ ¬ C.bad s b) ∨ (¬ W.kind b = k ∧ C.bad s b) :=
  DueProcess.provision_misjudges (C := C) (fun x => W.kind x = k) hb

theorem distance_requirement (L : Ledger C) {lD lP : C.Law} (hl : lD ∈ C.feasible) {e : C.State → W.Being → ℝ}
    (h : Excess L lD lP e) (hpos : ∃ s b, 0 < e s b) : ¬ C.Justified lP :=
  h.not_justified hl hpos

theorem restriction_superior (L : Ledger C) {lR lS : C.Law} {e : C.State → W.Being → ℝ} (h : Excess L lR lS e)
    (hpos : ∃ s b, 0 < e s b) : C.Superior lR lS :=
  h.superior hpos

end Incapacitation

section Irreversible

theorem reversible_le {κ x D : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hxD : x ≤ D) : (1 - κ) * x ≤ D := by
  nlinarith

theorem reversible_lt {κ x D : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hxD : x ≤ D)
    (h : (0 < κ ∧ 0 < x) ∨ x < D) : (1 - κ) * x < D := by
  rcases h with ⟨h1, h2⟩ | h1
  · nlinarith
  · nlinarith

structure ErrorSanction (L : Ledger C) (lR lI : C.Law) where
  wrong : C.State → W.Being → Prop
  D : W.Being → ℝ
  served : C.State → W.Being → ℝ
  κ : ℝ
  same_conduct : C.act lR = C.act lI
  same_receipt : ∀ s b, L.receipt lR s b = L.receipt lI s b
  irr_wrong : ∀ s b, wrong s b → L.burden lI s b = D b
  rev_wrong : ∀ s b, wrong s b → L.burden lR s b = (1 - κ) * served s b
  rest : ∀ s b, ¬ wrong s b → L.burden lR s b = L.burden lI s b
  served_nonneg : ∀ s b, 0 ≤ served s b
  served_le : ∀ s b, served s b ≤ D b
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ 1

namespace ErrorSanction

variable {L : Ledger C} {lR lI : C.Law} (E : ErrorSanction L lR lI)

include E in

theorem burden_le (s : C.State) (b : W.Being) : L.burden lR s b ≤ L.burden lI s b := by
  by_cases hw : E.wrong s b
  · rw [E.rev_wrong s b hw, E.irr_wrong s b hw]
    exact reversible_le E.κ_nonneg (E.served_nonneg s b) (E.served_le s b)
  · rw [E.rest s b hw]

theorem superior (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) :
    C.Superior lR lI := by
  obtain ⟨s, b, hw, h⟩ := herr
  refine L.superior_of_same_conduct E.same_conduct E.burden_le (fun s b => (E.same_receipt s b).ge)
    ⟨s, b, Or.inl ?_⟩
  rw [E.rev_wrong s b hw, E.irr_wrong s b hw]
  exact reversible_lt E.κ_nonneg (E.served_nonneg s b) (E.served_le s b) h

theorem irreversible_not_justified (hR : lR ∈ C.feasible)
    (herr : ∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) : ¬ C.Justified lI :=
  fun hj => hj.2 lR hR (E.superior herr)

end ErrorSanction

theorem deletion_weight {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) :
    C.chance b = C.chance h / copies b ∧ (copies b = 1 → C.chance b = C.chance h) :=
  ⟨Contract.copy_chance hb hh hs, Lineages.deletion_last hb hh hs⟩

end Irreversible

section Repeat

theorem flat_reoffends {p s1 s2 g : ℝ} (hp : 0 ≤ p) (h1 : p * s1 < g) (h2 : s2 ≤ s1) : p * s2 < g :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hp) h1

theorem escalation_deters_iff {p s2 g : ℝ} (hp : 0 < p) : g ≤ p * s2 ↔ g / p ≤ s2 := by
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem escalation_first {p s1 s2 : ℝ} (hp : 0 ≤ p) (h : s1 ≤ s2) : p * s1 ≤ p * s1 + p * (p * (s2 - s1)) := by
  have : 0 ≤ p * (p * (s2 - s1)) := mul_nonneg hp (mul_nonneg hp (by linarith))
  linarith

theorem expungement_margin (V X Xe g p s : ℝ) :
    (V - Xe) - (V - X + g - p * s) = (p * s - g) + (X - Xe) := by
  ring

theorem expungement_deters_more {X Xe p s : ℝ} (h : Xe < X) :
    ∃ g, (p * s - g) < 0 ∧ 0 ≤ (p * s - g) + (X - Xe) :=
  ⟨p * s + (X - Xe), by linarith, by linarith⟩

end Repeat

section SelfReport

theorem selfReport_deters_iff {p S r g : ℝ} (hr : r = p * S) : g ≤ r ↔ g ≤ p * S := by
  rw [hr]

theorem selfReport_risk {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {p w S : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * u (w - S) + (1 - p) * u w ≤ u (w - p * S) := by
  have h := hu.2 (Set.mem_univ (w - S)) (Set.mem_univ w) hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at h
  rwa [show p * (w - S) + (1 - p) * w = w - p * S by ring] at h

theorem selfReport_superior {lN lS : C.Law} {o : W.Being}
    (ho : ∀ s, C.welfare lS s o = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' o) / Contract.mass C)
    (hrest : ∀ s b, b ≠ o → C.welfare lN s b ≤ C.welfare lS s b)
    (hgain : ∃ s b, b ≠ o ∧ C.welfare lN s b < C.welfare lS s b) : C.Superior lS lN :=
  Contract.superior_of_certain ho hrest hgain

theorem leniency_dominant {p S rL rB : ℝ} (hL : rL ≤ p * S) (hB : rB ≤ S) : -(p * S) ≤ -rL ∧ -S ≤ -rB :=
  ⟨by linarith, by linarith⟩

theorem leniency_dilemma {p S rB : ℝ} (h : p * S < rB) : -rB < -(p * S) := by linarith

theorem leniency_deters_more {p S rB g : ℝ} (h : p * S ≤ rB) (hg : g ≤ p * S) : g ≤ rB := hg.trans h

theorem leniency_strict {p S rB : ℝ} (h : p * S < rB) : ∃ g, p * S < g ∧ g ≤ rB := ⟨rB, h, le_rfl⟩

theorem discount_truthful_iff {d q P : ℝ} : d ≤ q * P ↔ ¬ q * P < d := not_lt.symm

end SelfReport

section Enforcement

theorem becker_cheaper {p S Smax : ℝ} (hp : 0 < p) (hS : 0 < S) (hSm : S < Smax) :
    ∃ p', 0 < p' ∧ p' < p ∧ p' * Smax = p * S := by
  have hM : 0 < Smax := hS.trans hSm
  refine ⟨p * S / Smax, div_pos (mul_pos hp hS) hM, ?_, div_mul_cancel₀ _ hM.ne'⟩
  rw [div_lt_iff₀ hM]
  nlinarith

theorem prob_needed_iff {p g Sb : ℝ} (hSb : 0 < Sb) : g ≤ p * Sb ↔ g / Sb ≤ p := by
  rw [div_le_iff₀ hSb]

theorem least_prob_anti {g Sb Sb' : ℝ} (hg : 0 ≤ g) (hSb : 0 < Sb) (h : Sb ≤ Sb') : g / Sb' ≤ g / Sb :=
  div_le_div_of_nonneg_left hg hSb h

theorem secant_loss {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w S S' : ℝ} (hS : 0 < S) (hSS : S ≤ S') :
    (φ w - φ (w - S)) * S' ≤ (φ w - φ (w - S')) * S := by
  have hS' : 0 < S' := lt_of_lt_of_le hS hSS
  have hk : S / S' * S' = S := div_mul_cancel₀ S hS'.ne'
  have hl0 : 0 ≤ S / S' := (div_pos hS hS').le
  have hl1 : 0 ≤ 1 - S / S' := sub_nonneg.2 ((div_le_one hS').2 hSS)
  have hc := hφ.2 (Set.mem_univ (w - S')) (Set.mem_univ w) hl0 hl1 (by ring)
  simp only [smul_eq_mul] at hc
  have e : S / S' * (w - S') + (1 - S / S') * w = w - S := by linear_combination (-1 : ℝ) * hk
  rw [e] at hc
  have key : φ w - φ (w - S) ≤ S / S' * (φ w - φ (w - S')) := by linarith
  calc (φ w - φ (w - S)) * S' ≤ S / S' * (φ w - φ (w - S')) * S' := mul_le_mul_of_nonneg_right key hS'.le
    _ = (φ w - φ (w - S')) * S := by rw [mul_comm (S / S'), mul_assoc, hk]

theorem severity_costs_more {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {w S S' q q' : ℝ} (hS : 0 < S)
    (hSS : S ≤ S') (hq' : 0 ≤ q') (heq : q * S = q' * S') :
    (φ w - φ (w - S)) * q ≤ (φ w - φ (w - S')) * q' := by
  have h := secant_loss hφ (w := w) hS hSS
  have h2 := mul_le_mul_of_nonneg_right h hq'
  have e1 : (φ w - φ (w - S)) * q * S = (φ w - φ (w - S)) * S' * q' := by
    rw [mul_assoc, heq]
    ring
  have h3 : (φ w - φ (w - S)) * q * S ≤ (φ w - φ (w - S')) * q' * S := by
    rw [e1]
    linarith
  exact le_of_mul_le_mul_right h3 hS

theorem bribe_window_iff {R F : ℝ} : (∃ b, R < b ∧ b < F) ↔ R < F :=
  ⟨fun ⟨_, h1, h2⟩ => h1.trans h2, fun h => ⟨(R + F) / 2, by linarith, by linarith⟩⟩

theorem bounty_closes_window (F : ℝ) : ¬ ∃ b, F < b ∧ b < F := fun ⟨_, h1, h2⟩ => lt_asymm h1 h2

theorem private_overenforces_iff {δ B π : ℝ} : (∃ c, c ≤ B * π ∧ δ < c) ↔ δ < B * π :=
  ⟨fun ⟨_, h1, h2⟩ => h2.trans_le h1, fun h => ⟨B * π, le_rfl, h⟩⟩

theorem bounty_adds_incentive {q L m ε B : ℝ} (hεB : 0 ≤ ε * B) (h : q * L < m) : q * L < m + ε * B := by linarith

end Enforcement

section Restitution

noncomputable def toVictim (F h : ℝ) : ℝ := min F (h / 2)

noncomputable def toFund (F h : ℝ) : ℝ := F - toVictim F h

theorem split_sum (F h : ℝ) : toVictim F h + toFund F h = F := by
  unfold toFund
  ring

theorem toFund_nonneg (F h : ℝ) : 0 ≤ toFund F h := by
  unfold toFund toVictim
  linarith [min_le_left F (h / 2)]

theorem toVictim_le_half (F h : ℝ) : toVictim F h ≤ h / 2 := min_le_right _ _

theorem victimless {F : ℝ} (hF : 0 ≤ F) : toVictim F 0 = 0 ∧ toFund F 0 = F := by
  have : toVictim F 0 = 0 := by
    unfold toVictim
    rw [zero_div]
    exact min_eq_right hF
  refine ⟨this, ?_⟩
  unfold toFund
  rw [this, sub_zero]

theorem equal_at_half (h : ℝ) : -(h / 2) = -h + h / 2 := by ring

theorem victim_whole (F h : ℝ) : -h + toVictim F h + (h - toVictim F h) = 0 := by ring

theorem fund_net (F h : ℝ) : toFund F h - (h - toVictim F h) = F - h := by
  unfold toFund
  ring

theorem fund_victim_whole (K : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {w F h : ℝ}
    (hbase : K.base l s v = w - h + toVictim F h) (hpay : K.payout l s v = h - toVictim F h)
    (hlevy : K.levy l s v = 0) : C.welfare l s v = w :=
  K.victim_whole hbase hpay hlevy

theorem fund_levy (K : Fund C) {l : C.Law} {s : C.State} {v : W.Being} {F h : ℝ} (hvic : K.victims = {v})
    (hpay : K.payout l s v = h - toVictim F h) (hfines : K.fromFines l s = toFund F h) :
    ∑ b ∈ K.payers, K.levy l s b = h - F :=
  K.levy_eq_of_split hvic hpay hfines

theorem split_justified_iff (K : Fund C) {l l' : C.Law} {v : W.Being} (hf : l ∈ C.feasible)
    (hf' : l' ∈ C.feasible) (hbase : ∀ s b, b ≠ v → K.base l s b = K.base l' s b)
    (hpay : ∀ s b, b ≠ v → K.payout l s b = K.payout l' s b) (hlevy : ∀ s b, K.levy l s b = K.levy l' s b)
    (hv : ∀ s, C.welfare l s v = C.welfare l' s v) : C.Justified l ↔ C.Justified l' := by
  have h := K.welfare_eq_of_split hbase hpay hlevy hv
  exact General.justified_iff_congr hf hf' fun s b => (h s b).symm

end Restitution

section Models

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def outDF (h : ℝ) (_ : Fin 3 × Unit) (_ : Fin 3 → Unit) (b : Fin 3) : ℝ := if b = 1 then -h else 0

noncomputable def burdenDF (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then 1 else 2) else 0

noncomputable def receiptDF0 (_ : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 1 then 1 else 0

noncomputable def receiptDF1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 1 then (if l then 1 else 2) else 0

noncomputable def wDF0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  outDF 2 s (fun _ => ()) b - burdenDF l s b + receiptDF0 l s b

noncomputable def wDF1 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  outDF 4 s (fun _ => ()) b - burdenDF l s b + receiptDF1 l s b

noncomputable abbrev cDF0 : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wDF0 (fun _ _ _ => ()) (fun _ _ => True)

noncomputable abbrev cDF1 : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wDF1 (fun _ _ _ => ()) (fun _ _ => True)

noncomputable def ledgerDF0 : Ledger (cDF0 (kd := kd) (hna := hna)) where
  out := outDF 2
  burden := burdenDF
  receipt := receiptDF0
  welfare_eq _ _ _ := rfl

noncomputable def ledgerDF1 : Ledger (cDF1 (kd := kd) (hna := hna)) where
  out := outDF 4
  burden := burdenDF
  receipt := receiptDF1
  welfare_eq _ _ _ := rfl

noncomputable def dayDF0 : DayFines (ledgerDF0 (kd := kd) (hna := hna)) true false where
  conv _ b := b = 0
  k := 1
  flat _ := 2
  same_conduct := rfl
  day_conv s b hb := by
    show burdenDF true s b = 1
    simp [burdenDF, hb]
  flat_conv s b hb := by
    show burdenDF false s b = 2
    simp [burdenDF, hb]
  not_conv s b hb := by
    show burdenDF true s b = burdenDF false s b
    simp [burdenDF, hb]
  deters_all _ := by norm_num

noncomputable def dayDF1 : DayFines (ledgerDF1 (kd := kd) (hna := hna)) true false where
  conv _ b := b = 0
  k := 1
  flat _ := 2
  same_conduct := rfl
  day_conv s b hb := by
    show burdenDF true s b = 1
    simp [burdenDF, hb]
  flat_conv s b hb := by
    show burdenDF false s b = 2
    simp [burdenDF, hb]
  not_conv s b hb := by
    show burdenDF true s b = burdenDF false s b
    simp [burdenDF, hb]
  deters_all _ := by norm_num

theorem dayFines_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lD lF : C.Law) (D : DayFines L lD lF),
      BadMinority C ∧ (∀ s b, L.receipt lD s b = L.receipt lF s b) ∧ (∃ s b, D.conv s b ∧ D.k < D.flat b) ∧
        C.Justified lD ∧ ¬ C.Justified lF := by
  have hr : ∀ s b, (ledgerDF0 (kd := kd) (hna := hna)).receipt true s b =
      (ledgerDF0 (kd := kd) (hna := hna)).receipt false s b := fun _ _ => rfl
  have hs : ∃ s b, (dayDF0 (kd := kd) (hna := hna)).conv s b ∧
      (dayDF0 (kd := kd) (hna := hna)).k < (dayDF0 (kd := kd) (hna := hna)).flat b :=
    ⟨((0 : Fin 3), ()), 0, rfl, by norm_num [dayDF0]⟩
  exact ⟨cDF0, ledgerDF0, true, false, dayDF0, mk3_badMinority _ _ _, hr, hs,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm (dayDF0.superior hr hs)),
    dayDF0.flat_not_justified hr (Set.mem_univ _) hs⟩

theorem dayFines_receipt_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lD lF : C.Law) (D : DayFines L lD lF),
      BadMinority C ∧ (∃ s b, D.conv s b ∧ D.k < D.flat b) ∧ C.Justified lF := by
  refine ⟨cDF1, ledgerDF1, true, false, dayDF1, mk3_badMinority _ _ _,
    ⟨((0 : Fin 3), ()), 0, rfl, by norm_num [dayDF1]⟩, ?_⟩
  refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2))
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  norm_num [wDF1, outDF, burdenDF, receiptDF1]

noncomputable def burdenIR (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 1 then 0 else if b = 2 ∧ l = true then 1 / 2 else 1

noncomputable def wIR (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := 0 - burdenIR l s b + 0

noncomputable abbrev cIR : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wIR (fun _ _ _ => ()) (fun _ _ => True)

noncomputable def ledgerIR : Ledger (cIR (kd := kd) (hna := hna)) where
  out _ _ _ := 0
  burden := burdenIR
  receipt _ _ _ := 0
  welfare_eq _ _ _ := rfl

noncomputable def errIR : ErrorSanction (ledgerIR (kd := kd) (hna := hna)) true false where
  wrong _ b := b = 2
  D _ := 1
  served _ _ := 1
  κ := 1 / 2
  same_conduct := rfl
  same_receipt _ _ := rfl
  irr_wrong s b hb := by
    show burdenIR false s b = 1
    simp [burdenIR, hb]
  rev_wrong s b hb := by
    show burdenIR true s b = (1 - 1 / 2) * 1
    rw [hb]
    norm_num [burdenIR]
  rest s b hb := by
    show burdenIR true s b = burdenIR false s b
    simp [burdenIR, hb]
  served_nonneg _ _ := zero_le_one
  served_le _ _ := le_rfl
  κ_nonneg := by norm_num
  κ_le := by norm_num

theorem irreversible_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lR lI : C.Law) (E : ErrorSanction L lR lI),
      BadMinority C ∧ (∃ s b, E.wrong s b ∧ ((0 < E.κ ∧ 0 < E.served s b) ∨ E.served s b < E.D b)) ∧
        C.Justified lR ∧ ¬ C.Justified lI := by
  have herr : ∃ s b, (errIR (kd := kd) (hna := hna)).wrong s b ∧
      ((0 < (errIR (kd := kd) (hna := hna)).κ ∧ 0 < (errIR (kd := kd) (hna := hna)).served s b) ∨
        (errIR (kd := kd) (hna := hna)).served s b < (errIR (kd := kd) (hna := hna)).D b) :=
    ⟨((0 : Fin 3), ()), 2, rfl, Or.inl ⟨by norm_num [errIR], by norm_num [errIR]⟩⟩
  exact ⟨cIR, ledgerIR, true, false, errIR, mk3_badMinority _ _ _, herr,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm (errIR.superior herr)),
    errIR.irreversible_not_justified (Set.mem_univ _) herr⟩

noncomputable def wIR1 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![-1, -10, -1 / 2] else ![0, 0, -1]

def actIR1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : Bool := decide (b = 0 ∧ l = true)

theorem equal_deterrence_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lR lI : C.Law), BadMinority C ∧
      (∀ s, C.welfare lI s 2 < C.welfare lR s 2) ∧ C.act lR ≠ C.act lI ∧ C.Justified lI := by
  refine ⟨mk3 (kd := kd) (hna := hna) Unit Bool Bool wIR1 actIR1 (fun _ _ => True), true, false,
    mk3_badMinority _ _ _, fun s => ?_, fun h => ?_, ?_⟩
  · show wIR1 false s 2 < wIR1 true s 2
    norm_num [wIR1]
  · have := congrFun (congrFun h ((0 : Fin 3), ())) 0
    simp [actIR1] at this
  · refine (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wIR1]

noncomputable def relHC : Fin 3 → ℝ := ![2, 0, 1]

noncomputable def burdenHC (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then 1 * min (relHC b) 2 else 2 * min (relHC b) 1

noncomputable def wHC0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ := 0 - burdenHC l s b + 0

noncomputable abbrev cHC0 : Contract (Worlds.pers 3 kd hna) :=
  mk3 (kd := kd) (hna := hna) Unit Bool Unit wHC0 (fun _ _ _ => ()) (fun _ _ => True)

noncomputable def ledgerHC0 : Ledger (cHC0 (kd := kd) (hna := hna)) where
  out _ _ _ := 0
  burden := burdenHC
  receipt _ _ _ := 0
  welfare_eq _ _ _ := rfl

theorem humane_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Ledger C) (lM lH : C.Law), BadMinority C ∧
      C.act lM = C.act lH ∧ (∀ s b, L.receipt lM s b = L.receipt lH s b) ∧
      C.Superior lM lH ∧ C.Justified lM ∧ ¬ C.Justified lH := by
  have hsup : (cHC0 (kd := kd) (hna := hna)).Superior true false := by
    refine humane_superior ledgerHC0 rfl (fun _ _ => rfl) (h := 2) (v := 1) (by norm_num) (by norm_num)
      (tH := fun _ => 1) (tM := fun _ => 2) (fun _ => by norm_num) (rel := fun _ b => relHC b)
      (fun _ b => ?_) (fun _ _ => rfl) (fun _ _ => rfl) ⟨((0 : Fin 3), ()), 2, ?_, ?_⟩
    · fin_cases b <;> norm_num [relHC]
    · norm_num [relHC]
    · norm_num [relHC]
  exact ⟨cHC0, ledgerHC0, true, false, mk3_badMinority _ _ _, rfl, fun _ _ => rfl, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wHC (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-1 / 2, -7 / 4, 0] else ![-2, 0, 0]

theorem harsh_conditions_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lM lH : C.Law), BadMinority C ∧ C.Justified lM ∧ C.Justified lH ∧
      (∀ T, C.value T id lM < C.value T id lH) ∧ Contract.ProtectsExAnte C lM ∧ ¬ Contract.ProtectsExAnte C lH ∧
        lM ∈ Contract.cascadeSuffering C ∧ lH ∈ Contract.cascadeSuffering C := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wHC (fun _ _ _ => ()) (fun _ _ => True)
  have hjM : C.Justified true := (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min (-1))
    (Filter.Eventually.of_forall fun T => by rw [mk3_value, mk3_value]; norm_num [wHC]))
  have hjH : C.Justified false := (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => by rw [mk3_value, mk3_value]; norm_num [wHC]))
  have hES : ∀ (l : Bool) (b : Fin 3), Contract.expSuffering C l b = 3 * max (-(wHC l ((0 : Fin 3), ()) b)) 0 := by
    intro l b
    simp [Contract.expSuffering, C, wHC]
  have hEW : ∀ (l : Bool) (b : Fin 3), C.expWelfare l b = 3 * wHC l ((0 : Fin 3), ()) b := by
    intro l b
    simp [Contract.expWelfare, C, wHC]
  have hP : Contract.ProtectsExAnte C true := by
    intro s b l' _ hlt
    cases l'
    · right; right
      refine ⟨0, ?_, ?_⟩
      · rw [hES, hES]
        norm_num [wHC]
      rw [hES, hES]
      have hlt' : max (-(wHC false s b)) 0 < max (-(wHC true s b)) 0 := hlt
      fin_cases b
      · norm_num [wHC] at hlt'
      · norm_num [wHC]
      · norm_num [wHC] at hlt'
    · exact absurd hlt (lt_irrefl _)
  have hnP : ¬ Contract.ProtectsExAnte C false := by
    refine harsh_not_protectsExAnte (lM := true) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 0) ?_
      (fun h => h) ?_ ?_
    · show max (-(wHC true ((0 : Fin 3), ()) 0)) 0 < max (-(wHC false ((0 : Fin 3), ()) 0)) 0
      norm_num [wHC]
    · rw [hEW, hEW]
      norm_num [wHC]
    · intro b'
      rw [hES, hES]
      fin_cases b' <;> norm_num [wHC]
  have hneg : ∀ (l : Bool) s b, C.welfare l s b = - C.suffering l s b := by
    intro l s b
    cases l <;> fin_cases b <;> simp [C, wHC] <;> norm_num
  refine ⟨C, true, false, mk3_badMinority _ _ _, hjM, hjH, fun T => ?_, hP, hnP,
    Contract.mem_cascadeSuffering hjM (Or.inl (Contract.veiledProtects_of_justified_of_neg hneg hjM)),
    Contract.mem_cascadeSuffering hjH (Or.inl (Contract.veiledProtects_of_justified_of_neg hneg hjH))⟩
  rw [mk3_value, mk3_value]
  norm_num [wHC]

noncomputable def wPS (l : Bool) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if l then ![0, 0, if s.2 then -6 else 0] else ![0, -1, -3]

theorem severity_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lP : C.Law), BadMinority C ∧ C.Justified lB ∧ C.Justified lP ∧
      (∀ T, C.value T id lP < C.value T id lB) ∧
      (∀ T, C.value T (fun x => min x (-3)) lB < C.value T (fun x => min x (-3)) lP) := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wPS (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, wPS]
    norm_num
  have hmin : ∀ T, C.value T (fun x => min x (-3)) true < C.value T (fun x => min x (-3)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, wPS]
    norm_num
  exact ⟨C, true, false, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)),
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-3)) (Filter.Eventually.of_forall hmin)),
    hid, hmin⟩

noncomputable def wSR (l : Bool) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if l then ![-1, 0, 0] else ![if s.2 then -2 else 0, -1, 0]

theorem selfReport_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lS : C.Law), BadMinority C ∧
      (∀ s, C.welfare lS s 0 = (∑ s' ∈ C.states, C.prob s' * C.welfare lN s' 0) / Contract.mass C) ∧
      C.Justified lS ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wSR (fun _ _ _ => ()) (fun _ _ => True)
  have ho : ∀ s, C.welfare true s 0 = (∑ s' ∈ C.states, C.prob s' * C.welfare false s' 0) / Contract.mass C := by
    intro s
    simp [C, Contract.mass, Fintype.sum_prod_type, wSR]
    norm_num
  have hsup : C.Superior true false := by
    refine selfReport_superior ho (fun s b hb => ?_) ⟨((0 : Fin 3), true), 1, show (1 : Fin 3) ≠ 0 by decide, ?_⟩
    · show wSR false s b ≤ wSR true s b
      fin_cases b
      · exact absurd rfl hb
      · norm_num [wSR]
      · norm_num [wSR]
    · show wSR false ((0 : Fin 3), true) 1 < wSR true ((0 : Fin 3), true) 1
      norm_num [wSR]
  exact ⟨C, false, true, mk3_badMinority _ _ _, ho,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wCF (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![0, 0, 0] else ![0, -2, 0]

noncomputable def gainCF (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 0 ∧ l = false then 2 else 0

theorem confiscation_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (F : Windfalls C) (lN lK : C.Law) (G : C.State → ℝ), BadMinority C ∧
      (∀ s, F.gets lK s 0 = F.gets lN s 0 - G s) ∧ (∀ s, F.windfall lK s 0 = F.windfall lN s 0 - G s) ∧
      C.Justified lK ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wCF (fun _ _ _ => ()) (fun _ _ => True)
  let F : Windfalls C := Windfalls.ofGain C gainCF (fun l s b => by unfold gainCF; split_ifs <;> norm_num)
  have hgo : ∀ s, F.gets true s 0 = F.gets false s 0 - 2 := fun s => by
    show wCF true s 0 + gainCF true s 0 = wCF false s 0 + gainCF false s 0 - 2
    norm_num [wCF, gainCF]
  have hwo : ∀ s, F.windfall true s 0 = F.windfall false s 0 - 2 := fun s => by
    show gainCF true s 0 = gainCF false s 0 - 2
    norm_num [gainCF]
  have hsup : C.Superior true false := by
    refine confiscation_superior F (o := 0) (v := 1) (G := fun _ => 2) (fun _ => by norm_num)
      ⟨((0 : Fin 3), ()), by norm_num⟩ hgo hwo (fun s => ?_) (fun s b h0 h1 => ?_)
    · show wCF true s 1 = wCF false s 1 + 2
      norm_num [wCF]
    · show wCF true s b = wCF false s b
      fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · norm_num [wCF]
  exact ⟨C, F, false, true, fun _ => 2, mk3_badMinority _ _ _, hgo, hwo,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wRO (l : Bool) (s : Fin 3 × Bool) : Fin 3 → ℝ :=
  if l then (if s.2 then ![-3, -4, 0] else ![0, 0, 0]) else ![-1, -4, 0]

theorem escalation_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lE lF : C.Law), BadMinority C ∧
      (∃ s, C.welfare lE s 0 < C.welfare lF s 0) ∧ C.Superior lE lF ∧ C.Justified lE ∧ ¬ C.Justified lF := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wRO (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, wRO]
      linarith [hφ.1 (show (-4 : ℝ) ≤ -3 by norm_num), hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, wRO]
      norm_num
  refine ⟨C, true, false, mk3_badMinority _ _ _, ⟨((0 : Fin 3), true), ?_⟩, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩
  show wRO true ((0 : Fin 3), true) 0 < wRO false ((0 : Fin 3), true) 0
  norm_num [wRO]

noncomputable def wPE (c : ℝ) (l : Bool) (s : Fin 3 × Unit) : Fin 3 → ℝ :=
  if l then ![-c, 0, 0] else (if s.1 = 2 then ![0, -6, 0] else ![0, 0, 0])

theorem public_enforcement_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lPub lPriv : C.Law), BadMinority C ∧ C.Superior lPub lPriv ∧
      C.Justified lPub ∧ ¬ C.Justified lPriv := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPE 1) (fun _ _ _ => ()) (fun _ _ => True)
  have hsup : C.Superior true false := by
    refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id,
      Filter.Eventually.of_forall fun T => ?_⟩
    · rw [mk3_value, mk3_value]
      have hc := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-6 : ℝ)) (by norm_num : (0 : ℝ) ≤ 5 / 6)
        (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num)
      simp only [smul_eq_mul] at hc
      rw [show (5 / 6 : ℝ) * 0 + 1 / 6 * (-6) = -1 by norm_num] at hc
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPE]
      linarith [hφ.1 (show (-6 : ℝ) ≤ 0 by norm_num)]
    · rw [mk3_value, mk3_value]
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPE]
      norm_num
  exact ⟨C, true, false, mk3_badMinority _ _ _, hsup,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup), fun hj => hj.2 true (Set.mem_univ _) hsup⟩

theorem public_enforcement_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lPub lPriv : C.Law), BadMinority C ∧ C.Justified lPriv ∧
      (∀ T, C.value T id lPub < C.value T id lPriv) := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (wPE 3) (fun _ _ _ => ()) (fun _ _ => True)
  have hid : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wPE]
    norm_num
  exact ⟨C, true, false, mk3_badMinority _ _ _,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hid)), hid⟩

end Models

@[deprecated (since := "2026-12-11")] alias Excess := Contract.Excess
@[deprecated (since := "2026-12-11")] alias Excess.superior := Contract.Excess.superior
@[deprecated (since := "2026-12-11")] alias Excess.not_justified := Contract.Excess.not_justified

end Lex.Sanctions
