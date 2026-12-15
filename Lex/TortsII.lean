import Lex.Torts
import Lex.Speech
import Lex.Worlds

open Finset Filter

namespace Lex.TortsII

open Lex.Torts (socialCost EfficientCare cappedCost HandNegligent hand_iff Nash Efficient2 socialCost2
  judgmentProof_more_risk activity_excess fair_insurance none_inefficient none_minimal minimizes_add_const
  minimizes_mul_const risk_antitone_harm)

section Causation

variable {X : Type*}

def propCost (c q m : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + m x * (q x * h)

theorem proportional_efficient {c π q m : X → ℝ} {h : ℝ} (hcal : ∀ x, m x * q x = π x) {x : X} :
    Minimizes (propCost c q m h) x ↔ EfficientCare c π h x := by
  have e : propCost c q m h = socialCost c π h := by
    funext y
    show c y + m y * (q y * h) = c y + π y * h
    rw [← hcal y]
    ring
  rw [e]
  exact Iff.rfl

open Classical in

noncomputable def prepCost (c q m : X → ℝ) (h : ℝ) (x : X) : ℝ :=
  c x + if 1 / 2 < q x then m x * h else 0

theorem prep_below {c q m : X → ℝ} {h : ℝ} (hq : ∀ x, q x ≤ 1 / 2) : prepCost c q m h = c := by
  funext y
  simp only [prepCost, ite_eq_right (not_lt.2 (hq y)), add_zero]

theorem prep_below_inefficient [LinearOrder X] [OrderBot X] {c π q m : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) (hq : ∀ x, q x ≤ 1 / 2) {x : X}
    (hx : Minimizes (prepCost c q m h) x) : x = ⊥ ∧ ¬ EfficientCare c π h x := by
  rw [prep_below hq] at hx
  exact ⟨(none_minimal hc).1 hx, none_inefficient hc hpays hx⟩

theorem prep_above_cost {c π q : X → ℝ} {h β : ℝ} (hq : ∀ x, 1 / 2 < q x) :
    prepCost c q (fun x => π x + β) h = fun x => socialCost c π h x + β * h := by
  funext y
  simp only [prepCost, ite_eq_left (hq y), socialCost]
  ring

theorem prep_above_care {c π q : X → ℝ} {h β : ℝ} (hq : ∀ x, 1 / 2 < q x) {x : X} :
    Minimizes (prepCost c q (fun x => π x + β) h) x ↔ EfficientCare c π h x := by
  rw [prep_above_cost hq]
  show Minimizes (fun y => socialCost c π h y + β * h) x ↔ Minimizes (socialCost c π h) x
  exact minimizes_add_const

theorem prep_above_activity {u : ℝ → ℝ} {S : Set ℝ} {a βh sE sP : ℝ} (hβ : 0 < βh) (hsE : sE ∈ S) (hsP : sP ∈ S)
    (hE : ∀ s ∈ S, u s - s * a ≤ u sE - sE * a) (hP : ∀ s ∈ S, u s - s * (a + βh) ≤ u sP - sP * (a + βh)) :
    sP ≤ sE :=
  activity_excess (by linarith) hsE hsP hE hP

def ocC : Bool → ℝ := fun x => if x then 2 else 0

noncomputable def ocπ : Bool → ℝ := fun x => if x then 1 / 4 else 1 / 2

noncomputable def ocm : Bool → ℝ := fun x => ocπ x + 1 / 4

noncomputable def ocq : Bool → ℝ := fun x => ocπ x / ocm x

theorem prep_overcare :
    EfficientCare ocC ocπ 4 false ∧ ¬ EfficientCare ocC ocπ 4 true ∧
      Minimizes (prepCost ocC ocq ocm 4) true ∧ ¬ Minimizes (prepCost ocC ocq ocm 4) false ∧
      Minimizes (propCost ocC ocq ocm 4) false := by
  have hcal : ∀ x, ocm x * ocq x = ocπ x := fun x => by cases x <;> norm_num [ocm, ocq, ocπ]
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun hm => ?_, (proportional_efficient hcal).2 fun y => ?_⟩
  · cases y <;> norm_num [socialCost, ocC, ocπ]
  · have := he false
    norm_num [socialCost, ocC, ocπ] at this
  · cases y <;> norm_num [prepCost, ocC, ocq, ocm, ocπ]
  · have := hm true
    norm_num [prepCost, ocC, ocq, ocm, ocπ] at this
  · cases y <;> norm_num [socialCost, ocC, ocπ]

def rsCost (σ : ℝ) (c π : X → ℝ) (h : ℝ) (x : X) : ℝ := σ * c x + σ * (π x * h)

def msCost (σ : ℝ) (c π : X → ℝ) (h rest : ℝ) (x : X) : ℝ := σ * c x + σ * (σ * (π x * h) + rest)

theorem riskShare_efficient {σ : ℝ} {c π : X → ℝ} {h : ℝ} (hσ : 0 < σ) {x : X} :
    Minimizes (rsCost σ c π h) x ↔ EfficientCare c π h x := by
  have e : rsCost σ c π h = fun y => σ * socialCost c π h y := by
    funext y
    simp only [rsCost, socialCost]
    ring
  rw [e]
  exact minimizes_mul_const hσ

theorem marketShare_dilutes {σ : ℝ} {c π : X → ℝ} {h rest : ℝ} (hσ : 0 < σ) {x : X} :
    Minimizes (msCost σ c π h rest) x ↔ Minimizes (fun y => c y + π y * (σ * h)) x := by
  have e : msCost σ c π h rest = fun y => σ * (c y + π y * (σ * h)) + σ * rest := by
    funext y
    simp only [msCost]
    ring
  rw [e]
  exact minimizes_add_const.trans (minimizes_mul_const hσ)

theorem marketShare_more_risk {σ : ℝ} {c π : X → ℝ} {h rest : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hh : 0 < h)
    {x xs : X} (hx : Minimizes (msCost σ c π h rest) x) (hs : EfficientCare c π h xs) : π xs ≤ π x :=
  risk_antitone_harm (by nlinarith) ((marketShare_dilutes hσ).1 hx) hs

theorem marketShare_alike {ι : Type*} {J : Finset ι} {σ : ι → ℝ} (hsum : ∑ j ∈ J, σ j = 1) (i : ι) (r : ℝ) :
    σ i * ∑ j ∈ J, σ j * r = σ i * r := by
  rw [← Finset.sum_mul, hsum, one_mul]

theorem marketShare_total {ι : Type*} {J : Finset ι} {σ : ι → ℝ} (hsum : ∑ j ∈ J, σ j = 1) (H : ℝ) :
    ∑ i ∈ J, σ i * H = H := by
  rw [← Finset.sum_mul, hsum, one_mul]

theorem lossOfChance {p₀ p₁ H : ℝ} (hH : 0 < H) (h0 : 0 < p₀ - p₁) (h1 : p₀ - p₁ < 1) :
    (p₀ - p₁) * H < H ∧ 0 < (p₀ - p₁) * H :=
  ⟨by nlinarith, mul_pos h0 hH⟩

variable {W : World} {C : Contract W} {G : Finset W.Being} {base : W.Being → ℝ}

theorem prepBelow_not_justified [LinearOrder X] [OrderBot X] {c π q m : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) (hq : ∀ x, q x ≤ 1 / 2) {lN lS : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lN s i a = r s - prepCost c q m h (care a))
    (hR : Lex.Torts.Reciprocal C G lN base fun s => socialCost c π h (care (C.act lN s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Lex.Torts.Insured C G lS base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) (hG : G.Nonempty) (hlS : lS ∈ C.feasible) :
    C.Superior lS lN ∧ ¬ C.Justified lN :=
  Lex.Torts.noLiability_not_justified hc hpays hi hcare (fun s a => by rw [hpay, prep_below hq]) hR hxs hI hout
    hG hlS

end Causation

section Several

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def jsA (ca : α → ℝ) (π : α → β → ℝ) (h θ : ℝ) (as : α) (bs : β) (a : α) (b : β) : ℝ :=
  ca a + if a < as then (if b < bs then θ else 1) * (π a b * h) else 0

def jsB (cb : β → ℝ) (π : α → β → ℝ) (h θ : ℝ) (as : α) (bs : β) (a : α) (b : β) : ℝ :=
  cb b + if b < bs then (if a < as then 1 - θ else 1) * (π a b * h) else 0

theorem joint_nash {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ} (hca : Monotone ca) (hcb : Monotone cb)
    (hπh : ∀ a b, 0 ≤ π a b * h) {as : α} {bs : β} (hE : Efficient2 ca cb π h as bs) (θ : ℝ) :
    Nash (jsA ca π h θ as bs) (jsB cb π h θ as bs) as bs := by
  refine ⟨fun a' => ?_, fun b' => ?_⟩
  · simp only [jsA]
    rw [ite_eq_right (lt_irrefl as), ite_eq_right (lt_irrefl bs)]
    split_ifs with ha
    · have h1 := hE a' bs
      unfold socialCost2 at h1
      linarith [hπh as bs]
    · linarith [hca (not_lt.1 ha)]
  · simp only [jsB]
    rw [ite_eq_right (lt_irrefl bs), ite_eq_right (lt_irrefl as)]
    split_ifs with hb
    · have h1 := hE as b'
      unfold socialCost2 at h1
      linarith [hπh as bs]
    · linarith [hcb (not_lt.1 hb)]

theorem joint_protects (θ h A B : ℝ) : min (θ * h) A + min ((1 - θ) * h) B ≤ min h (A + B) := by
  have e : θ * h + (1 - θ) * h = h := by ring
  refine le_min ?_ ?_
  · linarith [min_le_left (θ * h) A, min_le_left ((1 - θ) * h) B]
  · linarith [min_le_right (θ * h) A, min_le_right ((1 - θ) * h) B]

theorem joint_protects_strict {h : ℝ} (hh : 0 < h) :
    min (1 / 2 * h) 0 + min ((1 - 1 / 2) * h) h = h / 2 ∧ min h (0 + h) = h := by
  constructor
  · rw [min_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  · rw [zero_add, min_self]

theorem several_eq_joint_of_solvent {θ h A B : ℝ} (hA : θ * h ≤ A) (hB : (1 - θ) * h ≤ B) :
    min (θ * h) A + min ((1 - θ) * h) B = h ∧ min h (A + B) = h := by
  have e : θ * h + (1 - θ) * h = h := by ring
  refine ⟨by rw [min_eq_left hA, min_eq_left hB, e], min_eq_left (by linarith)⟩

theorem contribution_insures {φ : ℝ → ℝ} (hφ : Chooser φ) {θ w h : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * φ (w - h) + (1 - θ) * φ w ≤ φ (w - θ * h) := by
  have := Chooser.jensen2 hφ (a := w - h) (b := w) hθ0 hθ1
  rwa [show θ * (w - h) + (1 - θ) * w = w - θ * h by ring] at this

end Several

section Vicarious

variable {X : Type*}

theorem vicarious_restores {c π : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs x : X}
    (hxA : Minimizes (cappedCost c π h A) xA) (hs : EfficientCare c π h xs) :
    π xs ≤ π xA ∧ (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x) :=
  ⟨judgmentProof_more_risk hA hxA hs, Iff.rfl⟩

theorem vicarious_compensates {h A : ℝ} (hA : A < h) : min h A < h :=
  lt_of_le_of_lt (min_le_right h A) hA

theorem selection_efficient {ι : Type*} {w ρ : ι → ℝ} {h : ℝ} {i : ι} :
    Minimizes (fun j => w j + ρ j * h) i ↔ EfficientCare w ρ h i := Iff.rfl

def selW : Bool → ℝ := fun i => if i then 1 else 0

noncomputable def selρ : Bool → ℝ := fun i => if i then 0 else 1 / 2

theorem selection_example :
    Minimizes selW false ∧ ¬ EfficientCare selW selρ 4 false ∧ EfficientCare selW selρ 4 true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_⟩
  · cases y <;> norm_num [selW]
  · have := he true
    norm_num [socialCost, selW, selρ] at this
  · cases y <;> norm_num [socialCost, selW, selρ]

variable {W : World} {C : Contract W} {G : Finset W.Being} {base : W.Being → ℝ}

theorem agentOnly_not_justified [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hc : StrictMono c) (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {lJ lM : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lJ s i a = r s - cappedCost c π h 0 (care a))
    (hR : Lex.Torts.Reciprocal C G lJ base fun s => socialCost c π h (care (C.act lJ s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Lex.Torts.Insured C G lM base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lJ s b) (hG : G.Nonempty) (hlM : lM ∈ C.feasible) :
    C.Superior lM lJ ∧ ¬ C.Justified lJ :=
  Lex.Torts.assetless_not_justified h0 hc hpays hi hcare hpay hR hxs hI hout hG hlM

end Vicarious

section Damages

variable {X : Type*}

theorem multiplier_restores {c π : X → ℝ} {h p : ℝ} (hp : 0 < p) {x : X} :
    Minimizes (fun y => c y + π y * (p * (h / p))) x ↔ EfficientCare c π h x := by
  have e : p * (h / p) = h := by
    calc p * (h / p) = h * (p / p) := by ring
      _ = h := by rw [div_self hp.ne', mul_one]
  rw [e]
  exact Iff.rfl

theorem escape_more_risk {c π : X → ℝ} {h p : ℝ} (hp1 : p < 1) (hh : 0 < h) {x xs : X}
    (hx : Minimizes (fun y => c y + π y * (p * h)) x) (hs : EfficientCare c π h xs) : π xs ≤ π x :=
  risk_antitone_harm (by nlinarith) hx hs

theorem overmultiplier_less_risk {c π : X → ℝ} {h p D : ℝ} (hD : h < p * D) {x xs : X}
    (hx : Minimizes (fun y => c y + π y * (p * D)) x) (hs : EfficientCare c π h xs) : π x ≤ π xs :=
  risk_antitone_harm hD hs hx

def dmC : Bool → ℝ := fun x => if x then 1 else 0

noncomputable def dmπ : Bool → ℝ := fun x => if x then 0 else 1 / 2

theorem multiplier_example :
    EfficientCare dmC dmπ 10 true ∧ ¬ EfficientCare dmC dmπ 10 false ∧
      Minimizes (fun y => dmC y + dmπ y * (1 / 10 * 10)) false ∧
      Minimizes (fun y => dmC y + dmπ y * (1 / 10 * (10 / (1 / 10)))) true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun y => ?_⟩
  · cases y <;> norm_num [socialCost, dmC, dmπ]
  · have := he true
    norm_num [socialCost, dmC, dmπ] at this
  · cases y <;> norm_num [dmC, dmπ]
  · cases y <;> norm_num [dmC, dmπ]

theorem fair_cover_best {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p y₁ y₀ I : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ (y₁ + I - p * I) + (1 - p) * φ (y₀ - p * I) ≤ φ (p * y₁ + (1 - p) * y₀) := by
  have key := hφ.2 (Set.mem_univ (y₁ + I - p * I)) (Set.mem_univ (y₀ - p * I)) hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (y₁ + I - p * I) + (1 - p) * (y₀ - p * I) = p * y₁ + (1 - p) * y₀ := by ring
  rw [e] at key
  exact key

theorem fair_cover_full (φ : ℝ → ℝ) (p y₁ y₀ : ℝ) :
    p * φ (y₁ + (y₀ - y₁) - p * (y₀ - y₁)) + (1 - p) * φ (y₀ - p * (y₀ - y₁)) = φ (p * y₁ + (1 - p) * y₀) := by
  have e1 : y₁ + (y₀ - y₁) - p * (y₀ - y₁) = p * y₁ + (1 - p) * y₀ := by ring
  have e2 : y₀ - p * (y₀ - y₁) = p * y₁ + (1 - p) * y₀ := by ring
  rw [e1, e2]
  ring

theorem offset_full {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p w h L I : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ (w - h - L + I - p * I) + (1 - p) * φ (w - p * I) ≤
      p * φ (w - h - L + (h + L) - p * (h + L)) + (1 - p) * φ (w - p * (h + L)) := by
  have h1 := fair_cover_best (y₁ := w - h - L) (y₀ := w) (I := I) hφ hp0 hp1
  have h2 := fair_cover_full φ p (w - h - L) w
  have e : w - (w - h - L) = h + L := by ring
  rw [e] at h2
  linarith

theorem irreplaceable_pecuniary {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p w h L I : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) ≤
      p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h) := by
  have h1 := fair_cover_best (y₁ := w - h) (y₀ := w) (I := I) hφ hp0 hp1
  have h2 := fair_cover_full φ p (w - h) w
  have e : w - (w - h) = h := by ring
  rw [e] at h2
  nlinarith

theorem irreplaceable_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) {p w h L I : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hI : I ≠ h) :
    p * (φ (w - h + I - p * I) - L) + (1 - p) * φ (w - p * I) <
      p * (φ (w - h + h - p * h) - L) + (1 - p) * φ (w - p * h) := by
  have hne : w - h + I - p * I ≠ w - p * I := fun e => hI (by linarith)
  have key := hφ.2 (Set.mem_univ (w - h + I - p * I)) (Set.mem_univ (w - p * I)) hne hp0 (sub_pos.2 hp1)
    (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (w - h + I - p * I) + (1 - p) * (w - p * I) = w - p * h := by ring
  rw [e] at key
  have e3 : w - h + h - p * h = w - p * h := by ring
  rw [e3]
  nlinarith

theorem death_deterrence {c π : X → ℝ} {d V : ℝ} (hdV : d < V) {xd xV : X}
    (hxd : Minimizes (fun y => c y + π y * d) xd) (hxV : EfficientCare c π V xV) : π xV ≤ π xd :=
  risk_antitone_harm hdV hxd hxV

def weightedObj (ωi ωv : ℝ) (c π : X → ℝ) (L D : ℝ) (x : X) : ℝ :=
  ωi * (-c x - π x * D) + ωv * (-(π x * L) + π x * D)

theorem makeWhole_weightFree (ωi ωv : ℝ) (c π : X → ℝ) (L : ℝ) (x : X) :
    weightedObj ωi ωv c π L L x = -(ωi * socialCost c π L x) := by
  simp only [weightedObj, socialCost]
  ring

theorem makeWhole_efficient {ωi ωv : ℝ} (hωi : 0 < ωi) {c π : X → ℝ} {L : ℝ} {x : X} :
    (∀ y, weightedObj ωi ωv c π L L y ≤ weightedObj ωi ωv c π L L x) ↔ EfficientCare c π L x := by
  simp only [makeWhole_weightFree]
  constructor
  · intro h y
    by_contra hlt
    have hlt := not_le.1 hlt
    have := mul_lt_mul_of_pos_left hlt hωi
    linarith [h y]
  · intro h y
    have := mul_le_mul_of_nonneg_left (h y) hωi.le
    linarith

theorem diluted_more_risk {c π : X → ℝ} {L k : ℝ} (hk : 1 < k) (hL : 0 < L) {x xs : X}
    (hx : Minimizes (fun y => c y + π y * (L / k)) x) (hs : EfficientCare c π L xs) : π xs ≤ π x :=
  risk_antitone_harm (div_lt_self hL hk) hx hs

noncomputable def cpC : Bool → ℝ := fun x => if x then 6 / 5 else 0

noncomputable def cpπ : Bool → ℝ := fun x => if x then 0 else 1 / 2

theorem dilution_split :
    Minimizes (fun y => cpC y + cpπ y * 3) true ∧ Minimizes (fun y => cpC y + cpπ y * (3 / 2)) false ∧
      weightedObj 1 (1 / 2) cpC cpπ 3 3 true < weightedObj 1 (1 / 2) cpC cpπ 3 (3 / 2) false ∧
      -(cpπ false * 3) + cpπ false * (3 / 2) < -(cpπ true * 3) + cpπ true * 3 ∧ cpπ true < cpπ false := by
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_, ?_⟩
  · cases y <;> norm_num [cpC, cpπ]
  · cases y <;> norm_num [cpC, cpπ]
  · norm_num [weightedObj, cpC, cpπ]
  · norm_num [cpπ]
  · norm_num [cpπ]

variable {W : World} {C : Contract W}

theorem makeWhole_delta {l l' : C.Law} {i : W.Being}
    (hout : ∀ s b, b ≠ i → C.welfare l s b = C.welfare l' s b) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' =
      C.chance i * ∑ s ∈ C.states, C.prob s * (φ (C.welfare l s i) - φ (C.welfare l' s i)) :=
  Contract.eventually_value_sub_single hout φ

theorem makeWhole_superior {l l' : C.Law} {i : W.Being}
    (hout : ∀ s b, b ≠ i → C.welfare l s b = C.welfare l' s b)
    (hle : ∀ s, C.welfare l' s i ≤ C.welfare l s i) (hlt : ∃ s, C.welfare l' s i < C.welfare l s i) :
    C.Superior l l' :=
  Contract.superior_of_paretoBetter (Contract.paretoBetter_of_one (fun s b hb => (hout s b hb).ge) hle hlt)

end Damages

section Products

variable {X : Type*}

theorem manufacturing [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {x xN : X} (hxN : Minimizes c xN) {πb : ℝ}
    (hπb : πb * h < π x * h) :
    (Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x) ∧ (xN = ⊥ ∧ ¬ EfficientCare c π h xN) ∧
      (c x + πb * h ≤ c x + πb * h ∧ c x + πb * h < c x + π x * h) :=
  ⟨Iff.rfl, ⟨(none_minimal hc).1 hxN, none_inefficient hc hpays hxN⟩, le_rfl, by linarith⟩

theorem design_defect_iff {c π : X → ℝ} {h : ℝ} {d : X} :
    HandNegligent c π h d ↔ ¬ EfficientCare c π h d :=
  hand_iff

noncomputable def noStatement {Z : Type*} : Z → Unit → ℝ := fun _ _ => 1

theorem stochastic_noStatement {Z : Type*} : Speech.Stochastic (noStatement (Z := Z)) :=
  ⟨fun _ _ => zero_le_one, fun _ => by simp [noStatement]⟩

theorem disclosure_value {Θ Z A : Type*} [Fintype Θ] [Fintype Z] [Fintype A] [Nonempty A] (π : Θ → ℝ)
    (u : A → Θ → ℝ) (P : Θ → Z → ℝ) :
    Speech.value π u (Speech.garble P noStatement) ≤ Speech.value π u P :=
  Speech.blackwell stochastic_noStatement

theorem devRisk_no_deterrence {c π : X → ℝ} {π0 h : ℝ} (hπ : ∀ x, π x = π0) {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ Minimizes c x := by
  simp only [hπ]
  exact minimizes_add_const

variable {W : World} {C : Contract W}

structure OnlyInsures (C : Contract W) (lD lS : C.Law) : Prop where
  no_better : ∀ s b, C.welfare lS s b ≤ C.welfare lD s b
  loading : ∃ s b, C.welfare lS s b < C.welfare lD s b

theorem devRisk_defence {lD lS : C.Law} (h : OnlyInsures C lD lS) (hD : lD ∈ C.feasible) :
    C.Superior lD lS ∧ ¬ C.Justified lS :=
  ⟨Contract.superior_of_paretoBetter ⟨h.no_better, h.loading⟩,
    Contract.not_justified_of_better hD h.no_better h.loading⟩

end Products

section Defamation

theorem truth_defence {gT gL ℓ : ℝ} (hbad : gT < ℓ) (hgood : 0 < gT + gL) :
    0 < 0 - (gT - ℓ) ∧ 0 - (gT + gL) < 0 :=
  ⟨by linarith, by linarith⟩

theorem strict_chills {s V c π h : ℝ} (hval : c + π * h ≤ V) (hchill : s * V < c + π * h) (hneg : c ≤ s * V) :
    0 ≤ V - (c + π * h) ∧ s * V - (c + π * h) < 0 ∧ 0 ≤ s * V - c :=
  ⟨by linarith, by linarith, by linarith⟩

theorem negligence_overpublishes {s V c π h : ℝ} (hharm : V < c + π * h) (hneg : c ≤ s * V) :
    V - (c + π * h) < 0 ∧ 0 ≤ s * V - c :=
  ⟨by linarith, by linarith⟩

end Defamation

namespace M

open Lex.Worlds

open Worlds.Sym3 (mk badMinority_mk value_mk justified_of_superior superior_mk)

def dr1σ (l : Bool) (b : Fin 3) : ℝ := if l then 1 else if b = 0 then 2 else 1

theorem dr1σ_nonneg (l : Bool) (b : Fin 3) : 0 ≤ dr1σ l b := by
  unfold dr1σ
  split_ifs <;> norm_num

noncomputable abbrev dr1 : Contract (humans 3) := mk dr1σ dr1σ_nonneg

theorem dr1_defence :
    BadMinority dr1 ∧ OnlyInsures dr1 true false ∧ dr1.Superior true false ∧ dr1.Justified true ∧
      ¬ dr1.Justified false := by
  have hO : OnlyInsures dr1 true false := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · show -dr1σ false b ≤ -dr1σ true b
      fin_cases b <;> norm_num [dr1σ]
    · show -dr1σ false 0 < -dr1σ true 0
      norm_num [dr1σ]
  obtain ⟨hs, hn⟩ := devRisk_defence hO (Set.mem_univ _)
  exact ⟨badMinority_mk _ _, hO, hs, justified_of_superior hs, hn⟩

def dr2σ (l : Bool) (b : Fin 3) : ℝ := if l then (if b = 1 then 4 else 0) else if b = 0 then 1 else 0

theorem dr2σ_nonneg (l : Bool) (b : Fin 3) : 0 ≤ dr2σ l b := by
  unfold dr2σ
  split_ifs <;> norm_num

noncomputable abbrev dr2 : Contract (humans 3) := mk dr2σ dr2σ_nonneg

theorem dr2_needed :
    BadMinority dr2 ∧ ¬ OnlyInsures dr2 true false ∧ dr2.Superior false true ∧ dr2.Justified false ∧
      ¬ dr2.Justified true := by
  have hs : dr2.Superior false true := by
    refine superior_mk (fun φ hφ => ?_) ?_
    · have := hφ.1 (show (-4 : ℝ) ≤ -1 by norm_num)
      norm_num [dr2σ]
      linarith
    · norm_num [dr2σ]
  refine ⟨badMinority_mk _ _, fun hO => ?_, hs, justified_of_superior hs,
    Contract.not_justified_of_superior (Set.mem_univ _) hs⟩
  have := hO.no_better 0 1
  change -dr2σ false 1 ≤ -dr2σ true 1 at this
  norm_num [dr2σ] at this

noncomputable def mwσ (l : Bool) (b : Fin 3) : ℝ := if b = 0 then (if l then 1 else 3 / 2) else 0

theorem mwσ_nonneg (l : Bool) (b : Fin 3) : 0 ≤ mwσ l b := by
  unfold mwσ
  split_ifs <;> norm_num

noncomputable abbrev mw : Contract (humans 3) := mk mwσ mwσ_nonneg

theorem mw_superior :
    BadMinority mw ∧ (∀ s b, b ≠ 0 → mw.welfare true s b = mw.welfare false s b) ∧ mw.Superior true false ∧
      mw.Justified true := by
  have hout : ∀ s b, b ≠ 0 → mw.welfare true s b = mw.welfare false s b := fun s b hb => by
    show -mwσ true b = -mwσ false b
    simp [mwσ, hb]
  have hs : mw.Superior true false := makeWhole_superior hout
    (fun s => by show -mwσ false 0 ≤ -mwσ true 0; norm_num [mwσ])
    ⟨0, by show -mwσ false 0 < -mwσ true 0; norm_num [mwσ]⟩
  exact ⟨badMinority_mk _ _, hout, hs, justified_of_superior hs⟩

@[deprecated (since := "2026-12-11")] alias mk := Worlds.Sym3.mk
@[deprecated (since := "2026-12-11")] alias badMinority_mk := Worlds.Sym3.badMinority_mk
@[deprecated (since := "2026-12-11")] alias value_mk := Worlds.Sym3.value_mk
@[deprecated (since := "2026-12-11")] alias justified_of_superior := Worlds.Sym3.justified_of_superior
@[deprecated (since := "2026-12-11")] alias superior_mk := Worlds.Sym3.superior_mk

end M

@[deprecated (since := "2026-12-11")] alias minimizes_add_const := Torts.minimizes_add_const
@[deprecated (since := "2026-12-11")] alias minimizes_mul_const := Torts.minimizes_mul_const
@[deprecated (since := "2026-12-11")] alias risk_antitone_harm := Torts.risk_antitone_harm

end Lex.TortsII
