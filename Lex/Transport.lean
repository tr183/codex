import Lex.ContractsII
import Lex.CommercialFinance
import Lex.Obligations
import Lex.Cyberspace
import Lex.SharesGain

open Finset Filter

namespace Lex.Transport

open Contract (superior_of_paretoBetter not_justified_of_superior not_superior_of_le not_superior_of_floor
  not_superior_of_lt Transfers)

section Goods

variable {X : Type*}

theorem cap_underdeters {c q : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Lex.Minimizes (Corporations.cappedCost c q h A) xA)
    (hs : Corporations.EfficientCare c q h xs) : q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hA hxA hs

theorem declaredValue_efficient {c q : X → ℝ} {Ll Lh A : ℝ} (hl : Ll ≤ A) {x y : X} :
    (Lex.Minimizes (Corporations.cappedCost c q Ll A) x ↔ Corporations.EfficientCare c q Ll x) ∧
    (Lex.Minimizes (fun z => c z + q z * Lh) y ↔ Corporations.EfficientCare c q Lh y) :=
  ⟨Corporations.minimumCapital_iff hl, Corporations.mandatoryInsurance_iff⟩

theorem declare_preferred {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w L q A : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Insurance.eu u w L q A (q * A) ≤ Insurance.eu u w L q L (q * L) := by
  rw [Insurance.eu_full]
  exact Insurance.eu_fair_le hu hq0 hq1

variable {W : World} {C : Contract W}

theorem unlimitedCargo_not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law}
    {κ c c' : C.State → ℝ} (h : Contract.JointCost C x y lU lD κ c c') (hxy : x ≠ y)
    (hS : Contract.SharesGain C {x, y} lU lD) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lU :=
  h.not_justified_of_sharesGain hxy hS hlt

theorem unlimitedCargo_not_justified [DecidableEq W.Being] {x y : W.Being} {lU lD : C.Law} {κ c c' : C.State → ℝ}
    (h : Contract.JointCost C x y lU lD κ c c') (hxy : x ≠ y) (hT : Transfers C {x, y}) (hf : lD ∈ C.feasible)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lU :=
  unlimitedCargo_not_justified_of_sharesGain h hxy (hT.sharesGain hf fun s => by
    rw [Contract.total, Contract.total, Finset.sum_pair hxy, Finset.sum_pair hxy, h.pair, h.pair']; linarith [hle s]) hlt

theorem nauticalFault_not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law}
    {κ c c' : C.State → ℝ} (h : Contract.JointCost C x y lE lL κ c c') (hxy : x ≠ y)
    (hS : Contract.SharesGain C {x, y} lE lL) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lE :=
  h.not_justified_of_sharesGain hxy hS hlt

theorem nauticalFault_not_justified [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law} {κ c c' : C.State → ℝ}
    (h : Contract.JointCost C x y lE lL κ c c') (hxy : x ≠ y) (hT : Transfers C {x, y}) (hf : lL ∈ C.feasible)
    (hle : ∀ s, c' s ≤ c s) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lE :=
  nauticalFault_not_justified_of_sharesGain h hxy (hT.sharesGain hf fun s => by
    rw [Contract.total, Contract.total, Finset.sum_pair hxy, Finset.sum_pair hxy, h.pair, h.pair']; linarith [hle s]) hlt

end Goods

section Passengers

variable {X : Type*}

theorem delayCompensation_efficient {c d : X → ℝ} {L : ℝ} {x : X} :
    Lex.Minimizes (fun y => c y + d y * L) x ↔ Corporations.EfficientCare c d L x :=
  Corporations.mandatoryInsurance_iff

theorem uncontrollable_no_deterrence {c d : X → ℝ} {K d0 : ℝ} (hd : ∀ y, d y = d0) {x : X} :
    Lex.Minimizes (fun y => c y + d y * K) x ↔ Lex.Minimizes c x := by
  constructor
  · intro h y
    have := h y
    simp only [hd] at this
    linarith
  · intro h y
    simp only [hd]
    linarith [h y]

def punctualCost : Bool → ℝ := fun x => if x then 2 else 0

noncomputable def delayChance : Bool → ℝ := fun x => if x then 0 else 1 / 2

theorem overcompensation_example :
    Corporations.EfficientCare punctualCost delayChance 3 false ∧
      Lex.Minimizes (fun y => punctualCost y + delayChance y * 6) true ∧
      Corporations.socialCost punctualCost delayChance 3 false <
        Corporations.socialCost punctualCost delayChance 3 true := by
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · cases y <;> norm_num [Corporations.socialCost, punctualCost, delayChance]
  · cases y <;> norm_num [punctualCost, delayChance]
  · norm_num [Corporations.socialCost, punctualCost, delayChance]

variable {W : World} {C : Contract W}

theorem passengerCap_not_justified {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : Corporations.EfficientCare c q h xs) (hne : ¬ Corporations.EfficientCare c q h xA) {lC lU : C.Law}
    {G : Finset W.Being} {base : W.Being → ℝ}
    (hR : Corporations.Reciprocal C G lC base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lU base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b = C.welfare lC s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lU ∈ C.feasible) : C.Superior lU lC ∧ ¬ C.Justified lC :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end Passengers

section GeneralAverage

noncomputable def gaShare {ι : Type*} (v : ι → ℝ) (S : Finset ι) (L : ℝ) (j : ι) : ℝ :=
  v j / (∑ i ∈ S, v i) * L

theorem gaShare_sum {ι : Type*} {v : ι → ℝ} {S : Finset ι} (hV : ∑ i ∈ S, v i ≠ 0) (L : ℝ) :
    ∑ j ∈ S, gaShare v S L j = L := by
  unfold gaShare
  rw [← Finset.sum_mul, ← Finset.sum_div, div_self hV, one_mul]

theorem ga_aligned {ι : Type*} {v : ι → ℝ} {S : Finset ι} {j : ι} (hθ : 0 < v j / ∑ i ∈ S, v i) {L L' : ℝ} :
    gaShare v S L j ≤ gaShare v S L' j ↔ L ≤ L' := by
  unfold gaShare
  exact ⟨fun h => le_of_mul_le_mul_left h hθ, fun h => mul_le_mul_of_nonneg_left h hθ.le⟩

def noGABurden (own : Bool) (L : ℝ) : ℝ := if own then L else 0

theorem noGA_misaligned :
    noGABurden false 5 < noGABurden true 2 ∧ (2 : ℝ) < 5 ∧ (1 / 2 : ℝ) * 2 < 1 / 2 * 5 := by
  norm_num [noGABurden]

theorem ga_share_preferred {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w L θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) * u w + θ * u (w - L) ≤ u (w - θ * L) := by
  have key := hu.2 (Set.mem_univ w) (Set.mem_univ (w - L)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul] at key
  rw [show (1 - θ) * w + θ * (w - L) = w - θ * L by ring] at key
  exact key

variable {W : World} {C : Contract W}

theorem generalAverage_superior {G : Finset W.Being} {lN lGA : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (hga : ∀ s, ∀ b ∈ G, C.welfare lGA s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lGA s b)
    (hloss : ∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) : C.Superior lGA lN :=
  Contract.superior_of_equalize hch hga hmean hout hloss

theorem noGA_not_justified {G : Finset W.Being} {lN lGA : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (hga : ∀ s, ∀ b ∈ G, C.welfare lGA s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lGA s b)
    (hloss : ∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) (hf : lGA ∈ C.feasible) : ¬ C.Justified lN :=
  not_justified_of_superior hf (generalAverage_superior hch hga hmean hout hloss)

end GeneralAverage

section Limitation

variable {X : Type*}

theorem limitationFund_underdeters {c q : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Lex.Minimizes (Corporations.cappedCost c q h A) xA)
    (hs : Corporations.EfficientCare c q h xs) : q xs ≤ q xA :=
  Corporations.judgmentProof_more_risk hA hxA hs

variable {W : World} {C : Contract W}

theorem globalLimitation_not_justified {c q : X → ℝ} {h : ℝ} {xA xs : X}
    (hs : Corporations.EfficientCare c q h xs) (hne : ¬ Corporations.EfficientCare c q h xA) {lG lI : C.Law}
    {G : Finset W.Being} {base : W.Being → ℝ}
    (hR : Corporations.Reciprocal C G lG base (Corporations.socialCost c q h xA))
    (hI : Corporations.Insured C G lI base (Corporations.socialCost c q h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b = C.welfare lG s b) {b0 : W.Being} (hb0 : b0 ∈ G)
    (hst : C.states.Nonempty) (hf : lI ∈ C.feasible) : C.Superior lI lG ∧ ¬ C.Justified lG :=
  Corporations.tortShield_not_justified hs hne hR hI hout hb0 hst hf

end Limitation

section Liens

theorem salvageLien_no_loss {V S D : ℝ} (hS : S ≤ V) (hD : 0 ≤ D) : min 0 D ≤ min (V - S) D := by
  rw [min_eq_left hD]
  exact le_min (by linarith) hD

theorem junior_salvor_unpaid {V S D : ℝ} (hVD : V ≤ D) (hS : 0 ≤ S) : min S (max (V - D) 0) = 0 := by
  rw [max_eq_right (by linarith)]
  exact min_eq_right hS

theorem junior_salvor_declines {π c V S D : ℝ} (hVD : V ≤ D) (hS : 0 ≤ S) (hc : 0 < c) :
    ¬ Obligations.Attempts π (min S (max (V - D) 0)) c := by
  rw [junior_salvor_unpaid hVD hS]
  unfold Obligations.Attempts
  rw [mul_zero]
  exact not_le.2 hc

variable {W : World} {C : Contract W}

theorem secretMaritimeLien_not_justified {lS lR : C.Law} {d : W.Being} {κ : C.State → ℝ}
    (h : Contract.Saving C lS lR d κ) (hf : lR ∈ C.feasible) : ¬ C.Justified lS :=
  CommercialFinance.secretLien_not_justified h hf

theorem noPreservationPriority_not_justified {lN lP : C.Law} {d : W.Being} {κ : C.State → ℝ}
    (h : Contract.Saving C lN lP d κ) (hf : lP ∈ C.feasible) : ¬ C.Justified lN :=
  CommercialFinance.noPM_not_justified h hf

end Liens

section Collision

theorem collision_due_care_nash {e pnd pdd L β : ℝ} (hβ1 : β ≤ 1) (hL : 0 ≤ L) (hp : 0 ≤ pdd)
    (heff : e ≤ (pnd - pdd) * L) : e + pdd * (β * L) ≤ pnd * L := by
  have h1 : β * L ≤ L := by nlinarith
  have h2 : pdd * (β * L) ≤ pdd * L := mul_le_mul_of_nonneg_left h1 hp
  nlinarith

end Collision

section Salvage

theorem propertyOnly_underinduces {π c Hp He : ℝ} (hlow : π * Hp < c) (heff : c ≤ π * (Hp + He)) :
    ¬ Obligations.Attempts π Hp c ∧ Obligations.Attempts π (Hp + He) c :=
  ⟨not_le.2 hlow, heff⟩

theorem envReward_both_gain {π R c Hp He : ℝ} (hπ : 0 ≤ π) (hatt : Obligations.Attempts π R c)
    (hR : R ≤ Hp + He) : 0 ≤ π * R - c ∧ 0 ≤ π * (Hp + He - R) :=
  Obligations.reward_both_gain hπ hatt hR

variable {W : World} {C : Contract W}

theorem envSalvage_not_justified {r v : W.Being} {lN lR : C.Law} (h : Obligations.RewardedRescue C r v lN lR)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hf

end Salvage

section Flags

variable {W : World} {C : Contract W}

theorem flagRace_rejected {J : Type*} [Fintype J] [DecidableEq J] {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0)
    (hJ : 2 ≤ Fintype.card J) {p : J → ℝ} (hp : Subsidiarity.LocalEquilibrium σ p) {lown lmin : C.Law}
    (hown : ∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b))
    (hmin : ∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b))
    (hf : lmin ∈ C.feasible) (s₀ : C.State) (b₀ : W.Being) : ¬ C.Justified lown :=
  Cyberspace.standards_race_rejected hσ hJ hp hown hmin hf s₀ b₀

end Flags

namespace Models

open Worlds.Kinds

inductive LP

  | cap

  | insured

noncomputable def wP : LP → Fin 3 → B → ℝ
  | .cap, s, b => if s = b then -5 else 10
  | .insured, _, _ => 9

noncomputable abbrev cP : Contract worldK := mk LP Set.univ wP

theorem passengerCap_consistent :
    Corporations.Reciprocal cP Finset.univ LP.cap (fun _ => 10)
        (Corporations.socialCost Corporations.exCare Corporations.exProb 10 false) ∧
      Corporations.Insured cP Finset.univ LP.insured (fun _ => 10)
        (Corporations.socialCost Corporations.exCare Corporations.exProb 10 true) ∧
      ¬ cP.Justified LP.cap ∧ cP.Justified LP.insured ∧ BadMinority cP := by
  have hR : Corporations.Reciprocal cP Finset.univ LP.cap (fun _ => 10)
      (Corporations.socialCost Corporations.exCare Corporations.exProb 10 false) := by
    refine ⟨fun b _ => ?_⟩
    show ∑ s : Fin 3, (1 : ℝ) * wP .cap s b =
      ∑ s : Fin 3, (1 : ℝ) * (10 - Corporations.socialCost Corporations.exCare Corporations.exProb 10 false)
    fin_cases b <;>
      norm_num [Fin.sum_univ_three, wP, Corporations.socialCost, Corporations.exCare, Corporations.exProb]
  have hI : Corporations.Insured cP Finset.univ LP.insured (fun _ => 10)
      (Corporations.socialCost Corporations.exCare Corporations.exProb 10 true) := by
    refine ⟨fun s b _ => ?_⟩
    show wP .insured s b = 10 - Corporations.socialCost Corporations.exCare Corporations.exProb 10 true
    norm_num [wP, Corporations.socialCost, Corporations.exCare, Corporations.exProb]
  have hex := Corporations.judgmentProof_example
  have h := passengerCap_not_justified (C := cP) hex.1 hex.2.1 hR hI
    (fun _ b hb => absurd (Finset.mem_univ b) hb) (Finset.mem_univ 0) ⟨0, Finset.mem_univ 0⟩ (Set.mem_univ _)
  refine ⟨hR, hI, h.2, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mk_badMinority⟩
  cases l' with
  | cap =>
    exact not_superior_of_floor (t := 9) (fun _ _ => le_rfl) ⟨0, 0, by show wP .cap 0 0 < 9; norm_num [wP]⟩
  | insured => exact Contract.superior_irrefl _

inductive LP0

  | cap

  | insured

noncomputable def wP0 : LP0 → Fin 3 → B → ℝ
  | _, _, _ => 9

noncomputable abbrev cP0 : Contract worldK := mk LP0 Set.univ wP0

theorem passengerCap_needed : cP0.Justified LP0.cap ∧ BadMinority cP0 :=
  ⟨⟨Set.mem_univ _, fun _ _ => not_superior_of_le fun _ _ => le_rfl⟩, mk_badMinority⟩

inductive LG

  | noGA

  | ga

  | costly

noncomputable def wG : LG → Fin 3 → B → ℝ
  | .noGA, s, b => if s = b then 7 else 10
  | .ga, _, _ => 9
  | .costly, _, _ => 8

noncomputable abbrev cG : Contract worldK := mk LG Set.univ wG

theorem generalAverage_consistent :
    cG.Superior LG.ga LG.noGA ∧ ¬ cG.Justified LG.noGA ∧ BadMinority cG := by
  have hs : cG.Superior LG.ga LG.noGA := by
    refine generalAverage_superior (G := Finset.univ) (m := fun _ => 9) (w0 := 1) (fun _ _ => rfl)
      (fun s b _ => rfl) (fun s => ?_) (fun s b hb => absurd (Finset.mem_univ b) hb)
      ⟨0, 0, Finset.mem_univ 0, by show wG .noGA 0 0 < 9; norm_num [wG]⟩
    show ∑ b : B, wG .noGA s b ≤ (Finset.univ : Finset B).card * 9
    fin_cases s <;> norm_num [Fin.sum_univ_three, wG]
  exact ⟨hs, not_justified_of_superior (Set.mem_univ _) hs, mk_badMinority⟩

theorem costlyAdjustment :
    ¬ cG.Superior LG.costly LG.noGA ∧ ¬ cG.Superior LG.noGA LG.costly ∧ BadMinority cG := by
  refine ⟨not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_),
    not_superior_of_floor (t := 8) (fun _ _ => le_rfl) ⟨0, 0, by show wG .noGA 0 0 < 8; norm_num [wG]⟩,
    mk_badMinority⟩
  rw [mk_value, mk_value]
  norm_num [Fin.sum_univ_three, wG]

end Models

end Lex.Transport
