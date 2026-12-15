import Lex.Torts
import Lex.Courts
import Lex.Insolvency
import Lex.Worlds

open Finset

namespace Lex.BenchmarkGaps

section Apportion

variable {X Y : Type*}

def apInjurer [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h θ : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  c x + if y < ybar then (1 - θ) * (π x y * h) else π x y * h

def apVictim [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h θ : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  d y + if y < ybar then θ * (π x y * h) else 0

theorem apInjurer_one [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) :
    apInjurer c π h 1 ybar = Torts.cnInjurer c π h ybar := by
  funext x y
  simp [apInjurer, Torts.cnInjurer]

theorem apVictim_one [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) :
    apVictim d π h 1 ybar = Torts.cnVictim d π h ybar := by
  funext x y
  simp [apVictim, Torts.cnVictim]

theorem ap_nash_iff [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h θ : ℝ} (hd : Monotone d)
    {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) :
    Torts.Nash (apInjurer c π h θ ys) (apVictim d π h θ ys) xs ys ↔
      ∀ y, y < ys → d ys ≤ d y + θ * (π xs y * h) := by
  constructor
  · intro hN y hy
    have h1 := hN.2 y
    simp only [apVictim] at h1
    rw [ite_eq_right (lt_irrefl ys), ite_eq_left hy, add_zero] at h1
    exact h1
  · intro hv
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · simp only [apInjurer]
      rw [ite_eq_right (lt_irrefl ys), ite_eq_right (lt_irrefl ys)]
      have h1 := hE x' ys
      unfold Torts.socialCost2 at h1
      linarith
    · simp only [apVictim]
      rw [ite_eq_right (lt_irrefl ys), add_zero]
      by_cases hy : y' < ys
      · rw [ite_eq_left hy]
        exact hv y' hy
      · rw [ite_eq_right hy, add_zero]
        exact hd (not_lt.1 hy)

theorem ap_nash_mono [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} (hd : Monotone d)
    (hπh : ∀ x y, 0 ≤ π x y * h) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) {θ θ' : ℝ}
    (hθ : θ ≤ θ') (hN : Torts.Nash (apInjurer c π h θ ys) (apVictim d π h θ ys) xs ys) :
    Torts.Nash (apInjurer c π h θ' ys) (apVictim d π h θ' ys) xs ys :=
  (ap_nash_iff hd hE).2 fun y hy => by
    have h1 := (ap_nash_iff hd hE).1 hN y hy
    have h2 := mul_le_mul_of_nonneg_right hθ (hπh xs y)
    linarith

theorem ap_one_nash [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} (hd : Monotone d)
    (hπh : ∀ x y, 0 ≤ π x y * h) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) :
    Torts.Nash (apInjurer c π h 1 ys) (apVictim d π h 1 ys) xs ys :=
  (ap_nash_iff hd hE).2 fun y _ => by
    have h1 := hE xs y
    unfold Torts.socialCost2 at h1
    linarith [hπh xs ys]

theorem ap_fails {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ (d : Bool → ℝ) (π : Unit → Bool → ℝ) (h : ℝ), Monotone d ∧
      Torts.Efficient2 (fun _ : Unit => (0 : ℝ)) d π h () true ∧
      ¬ Torts.Nash (apInjurer (fun _ : Unit => (0 : ℝ)) π h θ true) (apVictim d π h θ true) () true ∧
      Torts.Nash (apInjurer (fun _ : Unit => (0 : ℝ)) π h 1 true) (apVictim d π h 1 true) () true := by
  set d : Bool → ℝ := fun b => if b then 1 else 0 with hd
  set π : Unit → Bool → ℝ := fun _ b => if b then 0 else 1 with hπ
  have hh : 1 < 2 / (1 + θ) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hmono : Monotone d := by
    intro a b hab
    cases a <;> cases b
    · exact le_rfl
    · simp [hd]
    · exact absurd hab (by decide)
    · exact le_rfl
  have hE : Torts.Efficient2 (fun _ : Unit => (0 : ℝ)) d π (2 / (1 + θ)) () true := by
    intro a' b'
    cases b' <;> simp [Torts.socialCost2, hd, hπ]
    linarith
  refine ⟨d, π, 2 / (1 + θ), hmono, hE, fun hN => ?_, ap_one_nash hmono (fun x y => ?_) hE⟩
  · have h2 := hN.2 false
    simp [apVictim, hd, hπ] at h2
    have h3 : θ * (2 / (1 + θ)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by linarith)]
      linarith
    linarith
  · cases y <;> simp [hπ]
    linarith

theorem inexcusable_not_nash [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {y0 ys : Y}
    (hy : y0 ≤ ys) (hlow : d y0 < d ys) (x : X) :
    ¬ Torts.Nash (apInjurer c π h 1 y0) (apVictim d π h 1 y0) x ys := by
  intro hN
  have h1 := hN.2 y0
  simp only [apVictim] at h1
  rw [ite_eq_right (not_lt.2 hy), ite_eq_right (lt_irrefl y0)] at h1
  linarith

def cnegInjurer [LinearOrder X] [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h σ : ℝ) (xbar : X) (ybar : Y)
    (x : X) (y : Y) : ℝ :=
  c x + if x < xbar then (if y < ybar then σ * (π x y * h) else π x y * h) else 0

def cnegVictim [LinearOrder X] [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h σ : ℝ) (xbar : X) (ybar : Y)
    (x : X) (y : Y) : ℝ :=
  d y + if x < xbar then (if y < ybar then (1 - σ) * (π x y * h) else 0) else π x y * h

theorem compNeg_nash [LinearOrder X] [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h σ : ℝ}
    (hc : Monotone c) (hπh : ∀ x y, 0 ≤ π x y * h) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys) :
    Torts.Nash (cnegInjurer c π h σ xs ys) (cnegVictim d π h σ xs ys) xs ys := by
  refine ⟨fun x' => ?_, fun y' => ?_⟩
  · simp only [cnegInjurer]
    rw [ite_eq_right (lt_irrefl xs), add_zero]
    by_cases hx : x' < xs
    · rw [ite_eq_left hx, ite_eq_right (lt_irrefl ys)]
      have h1 := hE x' ys
      unfold Torts.socialCost2 at h1
      linarith [hπh xs ys]
    · rw [ite_eq_right hx, add_zero]
      exact hc (not_lt.1 hx)
  · simp only [cnegVictim]
    rw [ite_eq_right (lt_irrefl xs), ite_eq_right (lt_irrefl xs)]
    have h1 := hE xs y'
    unfold Torts.socialCost2 at h1
    linarith

end Apportion

section ApportionVeil

variable {W : World} {C : Contract W}

theorem inefficientRule_not_justified {X Y : Type*} {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ}
    {G : Finset W.Being} {base : W.Being → ℝ} {lA lV : C.Law} {x : C.State → X} {y : C.State → Y}
    (hR : Torts.Reciprocal C G lA base fun s => Torts.socialCost2 c d π h (x s) (y s)) {s0 : C.State}
    (hne : ¬ Torts.Efficient2 c d π h (x s0) (y s0)) {xs : X} {ys : Y} (hE : Torts.Efficient2 c d π h xs ys)
    (hI : Torts.Insured C G lV base (Torts.socialCost2 c d π h xs ys))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b = C.welfare lA s b) (hG : G.Nonempty) (hlV : lV ∈ C.feasible) :
    C.Superior lV lA ∧ ¬ C.Justified lA := by
  have hlt : Torts.socialCost2 c d π h xs ys < Torts.socialCost2 c d π h (x s0) (y s0) := by
    obtain ⟨x', hx'⟩ := not_forall.1 hne
    obtain ⟨y', hy'⟩ := not_forall.1 hx'
    exact lt_of_le_of_lt (hE x' y') (not_le.1 hy')
  obtain ⟨b0, hb0⟩ := hG
  have hsup := Torts.reciprocal_superior hR hI (fun s => hE (x s) (y s)) hout hb0 hlt
  exact ⟨hsup, Contract.not_justified_of_superior hlV hsup⟩

theorem samePath_tie {lA lV : C.Law} (h : ∀ s b, C.welfare lA s b = C.welfare lV s b) :
    ¬ C.Superior lA lV ∧ ¬ C.Superior lV lA :=
  ⟨Contract.not_superior_of_le fun s b => (h s b).le, Contract.not_superior_of_le fun s b => (h s b).ge⟩

theorem fullRecovery_superior {lV lF : C.Law}
    (h : ∀ s b, C.welfare lF s b = (∑ t ∈ C.states, C.prob t * C.welfare lV t b) / Contract.mass C)
    {s0 : C.State} {b0 : W.Being} (h0 : C.welfare lV s0 b0 < C.welfare lF s0 b0) (hf : lF ∈ C.feasible) :
    C.Superior lF lV ∧ ¬ C.Justified lV :=
  ⟨Torts.full_insurance_superior h h0, Contract.not_justified_of_superior hf (Torts.full_insurance_superior h h0)⟩

end ApportionVeil

namespace ApModels

open Worlds Tab3

noncomputable def wS (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = s then -3 else -1 / 2) else -3 / 2

theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; split_ifs <;> norm_num

theorem split_justified : (mk3 Bool wS wS_nonpos).Justified true ∧ (mk3 Bool wS wS_nonpos).Justified false := by
  refine ⟨justified_bool chooser_id ?_, justified_bool (chooser_min (-3 / 2)) ?_⟩
  · simp [wS, Fin.sum_univ_three]
    norm_num
  · simp [wS, Fin.sum_univ_three]
    norm_num

noncomputable def wR (l : Bool) (_s _b : Fin 3) : ℝ := if l then -1 else -3 / 2

theorem wR_nonpos (l : Bool) (s b : Fin 3) : wR l s b ≤ 0 := by
  unfold wR; split_ifs <;> norm_num

theorem responsive_only : (mk3 Bool wR wR_nonpos).Justified true ∧ ¬ (mk3 Bool wR wR_nonpos).Justified false := by
  have hsup : (mk3 Bool wR wR_nonpos).Superior true false := by
    refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, 0, ?_⟩
    · rw [welfare_mk3, welfare_mk3]; simp [wR]; norm_num
    · rw [welfare_mk3, welfare_mk3]; simp [wR]; norm_num
  exact ⟨justified_bool chooser_id (by simp [wR]; norm_num),
    Contract.not_justified_of_superior (Set.mem_univ _) hsup⟩

noncomputable def wI (l : Bool) (s b : Fin 3) : ℝ := if l then (if b = s then -3 else 0) else -1

theorem wI_nonpos (l : Bool) (s b : Fin 3) : wI l s b ≤ 0 := by
  unfold wI; split_ifs <;> norm_num

theorem inadvertent_only : ¬ (mk3 Bool wI wI_nonpos).Justified true := by
  refine (fullRecovery_superior (C := mk3 Bool wI wI_nonpos) (lV := true) (lF := false) (s0 := (0 : Fin 3))
    (b0 := (0 : Fin 3)) (fun s b => ?_) ?_
    (Set.mem_univ _)).2
  · rw [welfare_mk3, mass_mk3]
    fin_cases b <;> simp [wI]
  · rw [welfare_mk3, welfare_mk3]; simp [wI]

theorem g3 : BadMinority (mk3 Bool wS wS_nonpos) ∧ BadMinority (mk3 Bool wR wR_nonpos) ∧
    BadMinority (mk3 Bool wI wI_nonpos) :=
  ⟨badMinority_mk3, badMinority_mk3, badMinority_mk3⟩

end ApModels

section EvenBench

noncomputable def evenChange (q : ℝ) (m : ℕ) : ℝ := Majority.tail q (2 * m + 2) (m + 2)

noncomputable def evenKeep (q : ℝ) (m : ℕ) : ℝ := Majority.tail q (2 * m + 2) (m + 1)

noncomputable def tieChance (q : ℝ) (m : ℕ) : ℝ := Majority.point q (2 * m + 2) (m + 1)

theorem even_avg (q : ℝ) (m : ℕ) : (evenKeep q m + evenChange q m) / 2 = Majority.jury q m := by
  have h := Courts.even_bench_eq_odd_jury q m
  rw [Courts.tail_eq_majority, Courts.tail_eq_majority, Courts.tail_eq_majority] at h
  unfold evenKeep evenChange Majority.jury
  linarith

theorem even_gap (q : ℝ) (m : ℕ) : evenKeep q m - evenChange q m = tieChance q m := by
  unfold evenKeep evenChange tieChance
  rw [show m + 2 = m + 1 + 1 by ring]
  exact Majority.tail_sub_succ q (2 * m + 2) (m + 1)

theorem tieChance_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) : 0 < tieChance q m := by
  unfold tieChance Majority.point
  have : 0 < ((2 * m + 2).choose (m + 1) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have : 0 < 1 - q := by linarith
  positivity

theorem even_bias {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) :
    (1 - evenChange q m) - (1 - evenKeep q m) = tieChance q m ∧ 0 < tieChance q m :=
  ⟨by linarith [even_gap q m], tieChance_pos h0 h1 m⟩

theorem even_loss_sub (q : ℝ) (m : ℕ) (a b : ℝ) :
    a * (1 - evenChange q m) + b * (1 - evenKeep q m) - (a + b) * (1 - Majority.jury q m) =
      tieChance q m / 2 * (a - b) := by
  have h1 := even_avg q m
  have h2 := even_gap q m
  rw [← h1, ← h2]
  ring

theorem even_lt_iff {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m : ℕ) (a b : ℝ) :
    a * (1 - evenChange q m) + b * (1 - evenKeep q m) < (a + b) * (1 - Majority.jury q m) ↔ a < b := by
  have h := even_loss_sub q m a b
  have hp := tieChance_pos h0 h1 m
  constructor
  · intro hlt
    by_contra hab
    have : 0 ≤ tieChance q m / 2 * (a - b) := mul_nonneg (by linarith) (by linarith [not_lt.1 hab])
    linarith
  · intro hab
    have : tieChance q m / 2 * (a - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

theorem even_worth_iff (q : ℝ) (m : ℕ) (a b κ : ℝ) :
    a * (1 - evenChange q m) + b * (1 - evenKeep q m) + κ < (a + b) * (1 - Majority.jury q m) ↔
      κ < tieChance q m / 2 * (b - a) := by
  have h := even_loss_sub q m a b
  constructor <;> intro h' <;> nlinarith

variable {W : World} {C : Contract W}

open Classical in

theorem evenSQ_gain {lO lE : C.Law} (R : Courts.Reform C lO lE) (keep : W.Being → Prop) {q : ℝ} {m : ℕ}
    {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b) :
    R.gain = tieChance q m / 2 *
      ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1) := by
  unfold Courts.Reform.gain
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hO b hb, hE b hb, ← even_avg q m]
  have h2 := even_gap q m
  split_ifs
  · rw [← h2]; ring
  · rw [← h2]; ring

open Classical in

theorem evenSQ_not_superior {lO lE : C.Law} (R : Courts.Reform C lO lE) (keep : W.Being → Prop) {q : ℝ} {m : ℕ}
    {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b)
    (hlt : tieChance q m / 2 * ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1) <
      R.burden) : ¬ C.Superior lE lO :=
  R.not_superior (by rw [evenSQ_gain R keep hO hE]; exact hlt)

open Classical in

theorem odd_not_superior {lO lE : C.Law} (R : Courts.Reform C lO lE) (hp : R.Progressive) (keep : W.Being → Prop)
    {q : ℝ} {m : ℕ} {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b)
    (hpos : 0 < tieChance q m / 2 * ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1)) :
    ¬ C.Superior lO lE := by
  rw [← evenSQ_gain R keep hO hE] at hpos
  exact Contract.not_superior_of_lt (chooser_min R.t)
    ((R.eventually_value_min_sub hp).mono fun T hT => by linarith)

open Classical in

theorem evenSQ_util {lO lE : C.Law} (R : Courts.Reform C lO lE) (keep : W.Being → Prop) {q : ℝ} {m : ℕ}
    {case : W.Being → ℝ}
    (hO : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (1 - Majority.jury q m) * case b)
    (hE : ∀ b ∈ R.parties, Courts.mass C R.wrong' b =
      (1 - if keep b then evenKeep q m else evenChange q m) * case b)
    (hgt : R.burden < tieChance q m / 2 *
      ∑ b ∈ R.parties, C.chance b * R.L b * case b * (if keep b then 1 else -1)) :
    ∀ᶠ T in Filter.atTop, C.value T id lO < C.value T id lE := by
  rw [← evenSQ_gain R keep hO hE] at hgt
  exact R.eventually_value_id_sub.mono fun T hT => by linarith

end EvenBench

section Unanimity

theorem quota_iff {f : ℕ → ℝ} (hf : StrictMono f) {τ : ℝ} {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (∀ k ≤ n, (τ < f k ↔ j ≤ k)) ↔ (f (j - 1) ≤ τ ∧ τ < f j) := by
  constructor
  · intro h
    refine ⟨not_lt.1 fun hlt => ?_, (h j hjn).2 le_rfl⟩
    have := (h (j - 1) (by omega)).1 hlt
    omega
  · rintro ⟨h1, h2⟩ k _
    constructor
    · intro hk'
      by_contra hjk
      have : f k ≤ f (j - 1) := hf.monotone (by omega)
      linarith
    · intro hjk
      exact lt_of_lt_of_le h2 (hf.monotone hjk)

noncomputable def lr (a b : ℝ) (n k : ℕ) : ℝ := (a / b) ^ k * ((1 - a) / (1 - b)) ^ (n - k)

theorem lr_pos {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) (n k : ℕ) : 0 < lr a b n k := by
  have : 0 < (1 - a) / (1 - b) := div_pos (by linarith) (by linarith)
  have : 0 < a / b := div_pos (by linarith) hb
  unfold lr
  positivity

theorem lr_strictMono {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) (n : ℕ) : StrictMono (lr a b n) := by
  have hr : 1 < a / b := (one_lt_div hb).2 hba
  have hs0 : 0 < (1 - a) / (1 - b) := div_pos (by linarith) (by linarith)
  have hs1 : (1 - a) / (1 - b) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold lr
  rcases lt_or_ge k n with hk | hk
  · obtain ⟨e, he⟩ : ∃ e, n - k = e + 1 := ⟨n - k - 1, by omega⟩
    have he' : n - (k + 1) = e := by omega
    rw [he, he', pow_succ, pow_succ]
    have hpos : 0 < (a / b) ^ k * ((1 - a) / (1 - b)) ^ e := by positivity
    have := mul_pos hpos (by linarith : 0 < a / b - (1 - a) / (1 - b))
    nlinarith
  · rw [Nat.sub_eq_zero_of_le hk, Nat.sub_eq_zero_of_le (by omega : n ≤ k + 1), pow_zero, mul_one, mul_one,
      pow_succ]
    have : 0 < (a / b) ^ k := by positivity
    nlinarith

noncomputable def postG (p a b : ℝ) (n k : ℕ) : ℝ :=
  p * (a ^ k * (1 - a) ^ (n - k)) / (p * (a ^ k * (1 - a) ^ (n - k)) + (1 - p) * (b ^ k * (1 - b) ^ (n - k)))

theorem like_eq {a b : ℝ} (hb : b ≠ 0) (hb1 : 1 - b ≠ 0) (n k : ℕ) :
    a ^ k * (1 - a) ^ (n - k) = lr a b n k * (b ^ k * (1 - b) ^ (n - k)) := by
  unfold lr
  rw [div_pow, div_pow]
  field_simp

theorem post_gt_iff {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (_ht0 : 0 < t) (ht1 : t < 1) (n k : ℕ) :
    t < postG p a b n k ↔ t * (1 - p) / ((1 - t) * p) < lr a b n k := by
  unfold postG
  rw [like_eq hb.ne' (by linarith) n k]
  have hB : 0 < b ^ k * (1 - b) ^ (n - k) := by
    have : 0 < 1 - b := by linarith
    positivity
  have hL := lr_pos hb hba ha n k
  set B := b ^ k * (1 - b) ^ (n - k)
  set L := lr a b n k
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by nlinarith)]
  constructor
  · intro h
    have : t * (1 - p) * B < L * ((1 - t) * p) * B := by nlinarith
    exact lt_of_mul_lt_mul_right this hB.le
  · intro h
    have := mul_lt_mul_of_pos_right h hB
    nlinarith

theorem unanimity_iff_threshold {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ n, (t < postG p a b n k ↔ k = n)) ↔
      (lr a b n (n - 1) ≤ t * (1 - p) / ((1 - t) * p) ∧ t * (1 - p) / ((1 - t) * p) < lr a b n n) := by
  rw [← quota_iff (lr_strictMono hb hba ha n) hn le_rfl]
  refine forall₂_congr fun k hk => ?_
  rw [post_gt_iff hp0 hp1 hb hba ha ht0 ht1]
  have : k = n ↔ n ≤ k := by omega
  rw [this]

theorem majority_iff_threshold {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (m : ℕ) :
    (∀ k ≤ 2 * m + 1, (t < postG p a b (2 * m + 1) k ↔ m + 1 ≤ k)) ↔
      (lr a b (2 * m + 1) m ≤ t * (1 - p) / ((1 - t) * p) ∧
        t * (1 - p) / ((1 - t) * p) < lr a b (2 * m + 1) (m + 1)) := by
  have h := quota_iff (lr_strictMono hb hba ha (2 * m + 1)) (τ := t * (1 - p) / ((1 - t) * p))
    (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)
  rw [Nat.add_sub_cancel] at h
  rw [← h]
  refine forall₂_congr fun k _ => ?_
  rw [post_gt_iff hp0 hp1 hb hba ha ht0 ht1]

theorem unanimity_ne_majority {p a b t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (ht0 : 0 < t) (ht1 : t < 1) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ((∀ k ≤ 2 * m + 1, (t < postG p a b (2 * m + 1) k ↔ k = 2 * m + 1)) ∧
      ∀ k ≤ 2 * m + 1, (t < postG p a b (2 * m + 1) k ↔ m + 1 ≤ k)) := by
  rintro ⟨hU, hM⟩
  have h1 := ((unanimity_iff_threshold hp0 hp1 hb hba ha ht0 ht1 (by omega : 1 ≤ 2 * m + 1)).1 hU).1
  have h2 := ((majority_iff_threshold hp0 hp1 hb hba ha ht0 ht1 m).1 hM).2
  have h3 : lr a b (2 * m + 1) (m + 1) ≤ lr a b (2 * m + 1) (2 * m + 1 - 1) :=
    (lr_strictMono hb hba ha _).monotone (by omega)
  linarith

noncomputable def voteLoss (g i : ℕ → ℝ) (n : ℕ) (D : ℕ → Prop) [DecidablePred D] : ℝ :=
  ∑ k ∈ range (n + 1), if D k then i k else g k

open Classical in

theorem bayes_le (g i : ℕ → ℝ) (n : ℕ) (D : ℕ → Prop) [DecidablePred D] :
    voteLoss g i n (fun k => i k < g k) ≤ voteLoss g i n D := by
  unfold voteLoss
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> linarith

open Classical in

theorem bayes_lt (g i : ℕ → ℝ) (n : ℕ) (D : ℕ → Prop) [DecidablePred D] {k0 : ℕ} (hk0 : k0 ≤ n)
    (hdiff : ¬ (D k0 ↔ i k0 < g k0)) (hne : g k0 ≠ i k0) :
    voteLoss g i n (fun k => i k < g k) < voteLoss g i n D := by
  unfold voteLoss
  refine Finset.sum_lt_sum (fun k _ => by split_ifs <;> linarith)
    ⟨k0, Finset.mem_range.2 (by omega), ?_⟩
  by_cases hD : D k0 <;> by_cases hb : i k0 < g k0
  · exact absurd ⟨fun _ => hb, fun _ => hD⟩ hdiff
  · rw [ite_eq_right hb, ite_eq_left hD]
    exact lt_of_le_of_ne (not_lt.1 hb) hne
  · rw [ite_eq_left hb, ite_eq_right hD]
    exact hb
  · exact absurd ⟨fun h => absurd h hD, fun h => absurd h hb⟩ hdiff

noncomputable def gW (p a c2 : ℝ) (n k : ℕ) : ℝ := p * c2 * ((n.choose k : ℝ) * (a ^ k * (1 - a) ^ (n - k)))

noncomputable def iW (p b c1 : ℝ) (n k : ℕ) : ℝ := (1 - p) * c1 * ((n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k)))

theorem bayes_iff_lr {p a b c1 c2 : ℝ} (hp0 : 0 < p) (_hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (_hc1 : 0 < c1) (hc2 : 0 < c2) {n k : ℕ} (hk : k ≤ n) :
    (iW p b c1 n k < gW p a c2 n k ↔ c1 * (1 - p) / (c2 * p) < lr a b n k) ∧
      (gW p a c2 n k < iW p b c1 n k ↔ lr a b n k < c1 * (1 - p) / (c2 * p)) := by
  unfold iW gW
  rw [like_eq (a := a) hb.ne' (by linarith) n k]
  have hB : 0 < (n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k)) := by
    have : 0 < 1 - b := by linarith
    have : 0 < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hk)
    positivity
  set B := (n.choose k : ℝ) * (b ^ k * (1 - b) ^ (n - k))
  have e : (n.choose k : ℝ) * (lr a b n k * (b ^ k * (1 - b) ^ (n - k))) = lr a b n k * B := by ring
  rw [e]
  set L := lr a b n k
  have hpc : 0 < c2 * p := mul_pos hc2 hp0
  rw [div_lt_iff₀ hpc, lt_div_iff₀ hpc]
  constructor
  · constructor
    · intro h
      have : c1 * (1 - p) * B < L * (c2 * p) * B := by nlinarith
      exact lt_of_mul_lt_mul_right this hB.le
    · intro h
      have := mul_lt_mul_of_pos_right h hB
      nlinarith
  · constructor
    · intro h
      have : L * (c2 * p) * B < c1 * (1 - p) * B := by nlinarith
      exact lt_of_mul_lt_mul_right this hB.le
    · intro h
      have := mul_lt_mul_of_pos_right h hB
      nlinarith

theorem tStar_odds {p c1 c2 : ℝ} (hp0 : 0 < p) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    c1 / (c1 + c2) * (1 - p) / ((1 - c1 / (c1 + c2)) * p) = c1 * (1 - p) / (c2 * p) := by
  have h : c1 + c2 ≠ 0 := by linarith
  have h2 : 1 - c1 / (c1 + c2) = c2 / (c1 + c2) := by field_simp; ring
  rw [h2]
  field_simp

open Classical in

theorem unanimity_best_iff {p a b c1 c2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (hc1 : 0 < c1) (hc2 : 0 < c2) {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ n, (iW p b c1 n k < gW p a c2 n k ↔ k = n)) ↔
      (lr a b n (n - 1) ≤ c1 * (1 - p) / (c2 * p) ∧ c1 * (1 - p) / (c2 * p) < lr a b n n) := by
  rw [← quota_iff (lr_strictMono hb hba ha n) hn le_rfl]
  refine forall₂_congr fun k hk => ?_
  rw [(bayes_iff_lr hp0 hp1 hb hba ha hc1 hc2 hk).1]
  have : k = n ↔ n ≤ k := by omega
  rw [this]

open Classical in

theorem unanimity_worse {p a b c1 c2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 < b) (hba : b < a) (ha : a < 1)
    (hc1 : 0 < c1) (hc2 : 0 < c2) {n : ℕ} (hn : 1 ≤ n)
    (hout : c1 * (1 - p) / (c2 * p) < lr a b n (n - 1) ∨ lr a b n n < c1 * (1 - p) / (c2 * p)) :
    voteLoss (gW p a c2 n) (iW p b c1 n) n (fun k => iW p b c1 n k < gW p a c2 n k) <
      voteLoss (gW p a c2 n) (iW p b c1 n) n (fun k => k = n) := by
  rcases hout with h | h
  · have hlt := (bayes_iff_lr hp0 hp1 hb hba ha hc1 hc2 (by omega : n - 1 ≤ n)).1.2 h
    refine bayes_lt _ _ n _ (k0 := n - 1) (by omega) (fun hiff => ?_) (ne_of_gt hlt)
    have := hiff.2 hlt
    omega
  · have hlt := (bayes_iff_lr hp0 hp1 hb hba ha hc1 hc2 (le_refl n)).2.2 h
    refine bayes_lt _ _ n _ (k0 := n) le_rfl (fun hiff => ?_) (ne_of_lt hlt)
    exact absurd (hiff.1 rfl) (not_lt.2 hlt.le)

theorem jury_example :
    (lr (3 / 4) (1 / 4) 3 2 = 3 ∧ lr (3 / 4) (1 / 4) 3 3 = 27 ∧ lr (3 / 4) (1 / 4) 3 1 = 1 / 3) ∧
    (∀ k ≤ 3, ((10 / 11 : ℝ) < postG (1 / 3) (3 / 4) (1 / 4) 3 k ↔ k = 3)) ∧
    (∀ k ≤ 3, ((2 / 3 : ℝ) < postG (1 / 3) (3 / 4) (1 / 4) 3 k ↔ k = 3)) ∧
    (∀ k ≤ 2 * 1 + 1, ((1 / 2 : ℝ) < postG (1 / 3) (3 / 4) (1 / 4) (2 * 1 + 1) k ↔ 1 + 1 ≤ k)) := by
  have e2 : lr (3 / 4) (1 / 4) 3 2 = 3 := by norm_num [lr]
  have e3 : lr (3 / 4) (1 / 4) 3 3 = 27 := by norm_num [lr]
  have e1 : lr (3 / 4) (1 / 4) 3 1 = 1 / 3 := by norm_num [lr]
  refine ⟨⟨e2, e3, e1⟩, ?_, ?_, ?_⟩
  · refine (unanimity_iff_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 ?_
    rw [show 3 - 1 = 2 from rfl, e2, e3]
    norm_num
  · refine (unanimity_iff_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2 ?_
    rw [show 3 - 1 = 2 from rfl, e2, e3]
    norm_num
  · refine (majority_iff_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1).2 ?_
    rw [show 2 * 1 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl, e1, e2]
    norm_num

end Unanimity

section NegligentDebt

variable {X : Type*}

theorem reach_more_care {c q : X → ℝ} {h K K' : ℝ} (hK : K < K') (hKh : K < h) {x x' : X}
    (hx : Minimizes (Corporations.cappedCost c q h K) x) (hx' : Minimizes (Corporations.cappedCost c q h K') x') :
    q x' ≤ q x := by
  have h1 := hx x'
  have h2 := hx' x
  unfold Corporations.cappedCost at h1 h2
  rw [min_eq_right hKh.le] at h1
  have hm : K < min h K' := lt_min hKh hK
  by_contra hc
  rw [not_le] at hc
  have := mul_pos (sub_pos.2 hc) (sub_pos.2 hm)
  nlinarith

theorem discharge_underdeters {c q : X → ℝ} {h R : ℝ} (hR : R < h) {xD xs : X}
    (hxD : Minimizes (Corporations.cappedCost c q h R) xD) (hs : Corporations.EfficientCare c q h xs) :
    q xs ≤ q xD :=
  Corporations.judgmentProof_more_risk hR hxD hs

theorem exclusion_deters {c q : X → ℝ} {h R' : ℝ} (hR' : h ≤ R') {x : X} :
    Minimizes (Corporations.cappedCost c q h R') x ↔ Corporations.EfficientCare c q h x :=
  Corporations.minimumCapital_iff hR'

theorem discharge_harmless {c q : X → ℝ} {h R R' : ℝ} (hR : h ≤ R) (hRR : R ≤ R') :
    Corporations.cappedCost c q h R = Corporations.cappedCost c q h R' := by
  funext x
  simp only [Corporations.cappedCost, min_eq_left hR, min_eq_left (hR.trans hRR)]

variable {W : World} {C : Contract W}

theorem negligentDebt_not_justified {c q : X → ℝ} {h : ℝ} {xD xs : X} {G : Finset W.Being} {lD lX : C.Law}
    {base : W.Being → ℝ} (hs : Corporations.EfficientCare c q h xs)
    (hne : ¬ Corporations.EfficientCare c q h xD)
    (hR : Corporations.Reciprocal C G lD base (Corporations.socialCost c q h xD))
    (hI : Corporations.Insured C G lX base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b = C.welfare lD s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lX ∈ C.feasible) : C.Superior lX lD ∧ ¬ C.Justified lD :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

theorem negligentDebt_example :
    Minimizes (Corporations.cappedCost (fun b : Bool => if b then (1 : ℝ) else 0)
        (fun b => if b then 0 else 1 / 2) 4 1) false ∧
      ¬ Corporations.EfficientCare (fun b : Bool => if b then (1 : ℝ) else 0) (fun b => if b then 0 else 1 / 2) 4
        false ∧
      Corporations.EfficientCare (fun b : Bool => if b then (1 : ℝ) else 0) (fun b => if b then 0 else 1 / 2) 4
        true ∧
      Minimizes (Corporations.cappedCost (fun b : Bool => if b then (1 : ℝ) else 0)
        (fun b => if b then 0 else 1 / 2) 4 4) true := by
  refine ⟨fun y => ?_, fun hE => ?_, fun y => ?_, fun y => ?_⟩
  · cases y <;> norm_num [Corporations.cappedCost]
  · have := hE true
    norm_num [Corporations.socialCost] at this
  · cases y <;> norm_num [Corporations.socialCost]
  · cases y <;> norm_num [Corporations.cappedCost]

end NegligentDebt

section Hearing

variable {W : World} {C : Contract W}

structure Hearing (C : Contract W) (l l' : C.Law) where
  parties : Finset W.Being
  payers : Finset W.Being
  disjoint : Disjoint parties payers
  t : ℝ
  voice : W.Being → ℝ
  voice_nonneg : ∀ b ∈ parties, 0 ≤ voice b
  party_ge : ∀ s, ∀ b ∈ parties, C.welfare l s b + voice b ≤ C.welfare l' s b
  party_le : ∀ s, ∀ b ∈ parties, C.welfare l' s b ≤ t
  cost : C.State → W.Being → ℝ
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  payer : ∀ s, ∀ j ∈ payers, C.welfare l' s j = C.welfare l s j - cost s j
  progressive : ∀ s, ∀ j ∈ payers, t ≤ C.welfare l' s j
  other : ∀ s b, b ∉ parties → b ∉ payers → C.welfare l' s b = C.welfare l s b

namespace Hearing

variable {l l' : C.Law} (H : Hearing C l l')

noncomputable def worth : ℝ := ∑ b ∈ H.parties, C.chance b * (C.expect id l' b - C.expect id l b)

noncomputable def voiceWorth : ℝ := ∑ b ∈ H.parties, C.chance b * (Contract.mass C * H.voice b)

noncomputable def burden : ℝ := ∑ j ∈ H.payers, C.chance j * ∑ s ∈ C.states, C.prob s * H.cost s j

theorem separated (b : W.Being) : Courts.Separated C H.t l l' b := by
  by_cases hb : b ∈ H.parties
  · exact Or.inr (Or.inl fun s => ⟨by linarith [H.party_ge s b hb, H.voice_nonneg b hb], H.party_le s b hb⟩)
  · by_cases hj : b ∈ H.payers
    · exact Or.inr (Or.inr (Or.inl fun s => ⟨H.progressive s b hj, by
        rw [H.payer s b hj]; linarith [H.cost_nonneg s b]⟩))
    · exact Or.inl fun s => H.other s b hb hj

theorem voiceWorth_le : H.voiceWorth ≤ H.worth := by
  unfold voiceWorth worth
  refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold Contract.expect Contract.mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  have := H.party_ge s b hb
  simp only [id]
  nlinarith [C.prob_pos s]

theorem value_id_sub {T : ℕ} (hP : H.parties ⊆ W.upto T) (hQ : H.payers ⊆ W.upto T) :
    C.value T id l' - C.value T id l = H.worth - H.burden := by
  rw [Contract.value_eq, Contract.value_eq, ← Finset.sum_sub_distrib,
    Courts.sum_split H.disjoint hP hQ _ fun b hb hj => by
      rw [show C.expect id l' b = C.expect id l b from by
        unfold Contract.expect; exact Finset.sum_congr rfl fun s _ => by rw [H.other s b hb hj], sub_self]]
  have e1 : ∑ b ∈ H.parties, (C.chance b * C.expect id l' b - C.chance b * C.expect id l b) = H.worth := by
    unfold worth
    exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ j ∈ H.payers, (C.chance j * C.expect id l' j - C.chance j * C.expect id l j) = -H.burden := by
    unfold burden
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold Contract.expect
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [H.payer s j hj]
    simp only [id]
    ring
  rw [e1, e2]
  ring

theorem eventually_value_id_sub :
    ∀ᶠ T in Filter.atTop, C.value T id l' - C.value T id l = H.worth - H.burden :=
  (Courts.eventually_subset₂ H.parties H.payers).mono fun _ hT => H.value_id_sub hT.1 hT.2

theorem prefers_iff : C.Prefers l' l ↔ H.burden ≤ H.worth := by
  rw [Courts.prefers_iff_of_separated H.separated]
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and H.eventually_value_id_sub).exists
    linarith
  · intro h
    exact H.eventually_value_id_sub.mono fun T hT => by linarith

theorem superior (h : H.burden < H.worth) : C.Superior l' l :=
  Courts.superior_of_separated H.separated (H.eventually_value_id_sub.mono fun T hT => by linarith)

theorem not_superior (h : H.worth < H.burden) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, h1, h2⟩ := ((hp.apply id chooser_id).and H.eventually_value_id_sub).exists
  linarith

theorem always_due (hV : H.burden < H.voiceWorth) (hf : l' ∈ C.feasible) :
    C.Superior l' l ∧ ¬ C.Justified l :=
  ⟨H.superior (lt_of_lt_of_le hV H.voiceWorth_le),
    Contract.not_justified_of_superior hf (H.superior (lt_of_lt_of_le hV H.voiceWorth_le))⟩

end Hearing

end Hearing

namespace HearModels

open Worlds Tab3

noncomputable def w0 (l : Bool) (_s b : Fin 3) : ℝ := if b = 2 then (if l then -1 / 2 else 0) else -2

theorem w0_nonpos (l : Bool) (s b : Fin 3) : w0 l s b ≤ 0 := by
  unfold w0; split_ifs <;> norm_num

theorem without_voice : (mk3 Bool w0 w0_nonpos).Justified false ∧ ¬ (mk3 Bool w0 w0_nonpos).Justified true := by
  have hsup : (mk3 Bool w0 w0_nonpos).Superior false true := by
    refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, 2, ?_⟩
    · rw [welfare_mk3, welfare_mk3]; simp only [w0]; split_ifs <;> simp_all
      norm_num
    · rw [welfare_mk3, welfare_mk3]; simp [w0]; norm_num
  exact ⟨justified_bool chooser_id (by simp [w0, Fin.sum_univ_three]; norm_num),
    Contract.not_justified_of_superior (Set.mem_univ _) hsup⟩

noncomputable def w1 (l : Bool) (_s b : Fin 3) : ℝ := if b = 2 then (if l then -1 / 2 else 0) else
  (if l then -1 else -2)

theorem w1_nonpos (l : Bool) (s b : Fin 3) : w1 l s b ≤ 0 := by
  unfold w1; split_ifs <;> norm_num

noncomputable def hear1 : Hearing (mk3 Bool w1 w1_nonpos) false true where
  parties := {0, 1}
  payers := {2}
  disjoint := by decide
  t := -1
  voice _ := 1
  voice_nonneg _ _ := zero_le_one
  party_ge s b hb := by
    rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [w1] <;> norm_num
  party_le s b hb := by
    rw [welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [w1]
  cost _ b := if b = 2 then 1 / 2 else 0
  cost_nonneg _ b := by split_ifs <;> norm_num
  payer s j hj := by
    rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_singleton] at hj
    subst hj
    simp [w1]
    norm_num
  progressive s j hj := by
    rw [welfare_mk3]
    simp only [Finset.mem_singleton] at hj
    subst hj
    simp [w1]
    norm_num
  other s b hb hj := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hj
    fin_cases b <;> simp_all

theorem with_voice : (mk3 Bool w1 w1_nonpos).Justified true ∧ ¬ (mk3 Bool w1 w1_nonpos).Justified false := by
  have hV : hear1.burden < hear1.voiceWorth := by
    unfold Hearing.burden Hearing.voiceWorth
    simp [hear1, mass_mk3]
    norm_num
  refine ⟨justified_bool chooser_id (by simp [w1, Fin.sum_univ_three]; norm_num),
    (hear1.always_due hV (Set.mem_univ _)).2⟩

theorem g3 : BadMinority (mk3 Bool w0 w0_nonpos) ∧ BadMinority (mk3 Bool w1 w1_nonpos) :=
  ⟨badMinority_mk3, badMinority_mk3⟩

end HearModels

end Lex.BenchmarkGaps
