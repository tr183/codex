import Lex.Lineages
import Lex.Standing
import Lex.Policing
import Lex.International
import Lex.Subsidiarity
import Lex.Property
import Lex.IP
import Lex.Bottlenecks
import Lex.TaxBases
import Lex.GeneralTheorems
import Lex.SharesGain

open Finset Filter

namespace Lex.Cyberspace

structure Geography (W : World) where
  Site : Type
  Polity : Type
  hw : W.Being → Set Site
  terr : Polity → Set Site
  placeOf : Site → Place
  refines : ∀ b, ∀ x ∈ hw b, placeOf x = W.place b

namespace Geography

variable {W : World} (G : Geography W)

def Enforceable (j : G.Polity) (b : W.Being) : Prop := ∃ x ∈ G.hw b, x ∈ G.terr j

structure Partition (pol : G.Site → G.Polity) : Prop where
  terr_iff : ∀ x j, x ∈ G.terr j ↔ pol x = j

variable {G}

theorem site_on_earth {b : W.Being} (h0 : W.gen b = 0) {x : G.Site} (hx : x ∈ G.hw b) : G.placeOf x = .earth :=
  (G.refines b x hx).trans (W.earth_now b h0)

theorem enforceable_pol {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being} {x : G.Site}
    (hx : x ∈ G.hw b) : G.Enforceable (pol x) b :=
  ⟨x, hx, (hP.terr_iff x (pol x)).2 rfl⟩

theorem enforceable_iff {pol : G.Site → G.Polity} (hP : G.Partition pol) {j : G.Polity} {b : W.Being} :
    G.Enforceable j b ↔ ∃ x ∈ G.hw b, pol x = j :=
  ⟨fun ⟨x, hx, hj⟩ => ⟨x, hx, (hP.terr_iff x j).1 hj⟩, fun ⟨x, hx, hj⟩ => ⟨x, hx, (hP.terr_iff x j).2 hj⟩⟩

theorem enforceable_single_iff {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being} {x : G.Site}
    (hb : G.hw b = {x}) {j : G.Polity} : G.Enforceable j b ↔ j = pol x := by
  rw [enforceable_iff hP, hb]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
  · rintro rfl
    exact ⟨x, Set.mem_singleton x, rfl⟩

theorem effects_unenforceable {pol : G.Site → G.Polity} (hP : G.Partition pol) {k : W.Being} {j : G.Polity}
    (hj : ∀ x ∈ G.hw k, pol x ≠ j) : ¬ G.Enforceable j k := fun h => by
  obtain ⟨x, hx, e⟩ := (enforceable_iff hP).1 h
  exact hj x hx e

theorem club_cannot_enforce {pol : G.Site → G.Polity} (hP : G.Partition pol) {j : G.Polity} (hj : ∀ x, pol x ≠ j)
    (b : W.Being) : ¬ G.Enforceable j b :=
  effects_unenforceable hP fun x _ => hj x

end Geography

section Reach

variable {W : World}

structure Reach (C : Contract W) (G : Geography W) (lvl : G.Polity → C.Level) : Prop where
  scope_iff : ∀ j b, (G.terr j).Nonempty → (b ∈ C.scope (lvl j) ↔ G.Enforceable j b)

variable {C : Contract W} {G : Geography W} {lvl : G.Polity → C.Level}

theorem reached_by_hardware (hR : Reach C G lvl) {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being}
    {x : G.Site} (hx : x ∈ G.hw b) : b ∈ C.scope (lvl (pol x)) :=
  (hR.scope_iff (pol x) b ⟨x, (hP.terr_iff x (pol x)).2 rfl⟩).2 (Geography.enforceable_pol hP hx)

theorem reach_iff_hardware (hR : Reach C G lvl) {pol : G.Site → G.Polity} (hP : G.Partition pol) {j : G.Polity}
    (hj : (G.terr j).Nonempty) {b : W.Being} : b ∈ C.scope (lvl j) ↔ ∃ x ∈ G.hw b, pol x = j :=
  (hR.scope_iff j b hj).trans (Geography.enforceable_iff hP)

theorem court_for_every_being (hR : Reach C G lvl) {pol : G.Site → G.Polity} (hP : G.Partition pol) {b : W.Being}
    (hb : (G.hw b).Nonempty) : ∃ j, b ∈ C.scope (lvl j) :=
  let ⟨_, hx⟩ := hb
  ⟨_, reached_by_hardware hR hP hx⟩

end Reach

section Concurrent

def conflictSanction (f₁ f₂ : ℝ) : Fin 3 → ℝ := ![f₂, f₁, f₁ + f₂]

def singleSanction (f : ℝ) : Fin 3 → ℝ := ![0, f, f]

theorem conflict_always_sanctioned {f₁ f₂ : ℝ} (h₁ : 0 < f₁) (h₂ : 0 < f₂) (a : Fin 3) :
    0 < min f₁ f₂ ∧ min f₁ f₂ ≤ conflictSanction f₁ f₂ a := by
  refine ⟨lt_min h₁ h₂, ?_⟩
  fin_cases a
  · exact min_le_right _ _
  · exact min_le_left _ _
  · show min f₁ f₂ ≤ f₁ + f₂
    linarith [min_le_left f₁ f₂]

theorem conflict_margin (f₁ f₂ : ℝ) :
    conflictSanction f₁ f₂ 1 - conflictSanction f₁ f₂ 0 = f₁ - f₂ ∧ singleSanction f₁ 1 - singleSanction f₁ 0 = f₁ := by
  constructor <;> simp [conflictSanction, singleSanction]

theorem reregistration_escapes {ι : Type*} {D : Set ι} {f : ι → ℝ} {d d₀ : ι} (hmin : ∀ j ∈ D, f d ≤ f j)
    {j : ι} (hj : j ∈ D) (hlax : f j < f d₀) : f d < f d₀ :=
  lt_of_le_of_lt (hmin j hj) hlax

end Concurrent

section Escape

variable {W : World} {C : Contract W}

structure Escape (C : Contract W) (G : Geography W) (lU lH : C.Law) (jU jH : G.Polity) (k t : W.Being) : Prop where
  harm : Contract.HarmInBadHands C lU lH k t
  unreached : ¬ G.Enforceable jU k
  reached : G.Enforceable jH k

theorem Escape.superior {G : Geography W} {lU lH : C.Law} {jU jH : G.Polity} {k t : W.Being}
    (h : Escape C G lU lH jU jH k t) : C.Superior lH lU :=
  h.harm.superior

theorem Escape.not_justified {G : Geography W} {lU lH : C.Law} {jU jH : G.Polity} {k t : W.Being}
    (h : Escape C G lU lH jU jH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  h.harm.not_justified hf

theorem Escape.of_single {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) : Escape C G lU lH jU (pol x) k t :=
  ⟨harm, fun h => hj ((Geography.enforceable_single_iff hP hk).1 h), (Geography.enforceable_single_iff hP hk).2 rfl⟩

theorem hardware_rule {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  (Escape.of_single hP hk hj harm).not_justified hf

theorem unreached_rule_rejected {G : Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol) {k t : W.Being}
    {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  (⟨harm, Geography.effects_unenforceable hP hjU, Geography.enforceable_pol hP hx⟩ :
    Escape C G lU lH jU (pol x) k t).not_justified hf

theorem fixed_domicile_rejected (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C L.competent l (L.lift l b x) b) :
    ¬ C.ExAnteFreedomStrict L.competent L.lift l ∧ ¬ C.WeighedFreedomStrict L.competent L.lift l ∧
      l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  ⟨Lineages.not_exAnteStrict hx hf hp, Lineages.not_weighedStrict hx hf hp,
    Lineages.not_mem_paternalismRules L hx hf hp⟩

end Escape

section Clubs

theorem club_fee_bound {vA vB τA τB e : ℝ} (hstay : vB - τB - e ≤ vA - τA) (hv : vA = vB) : τA ≤ τB + e := by
  linarith

theorem tiebout_sum {β Gd : Type*} (S : Finset β) (u : β → Gd → ℝ) (choice : β → Gd)
    (hbest : ∀ b g, u b g ≤ u b (choice b)) (g : Gd) : ∑ b ∈ S, u b g ≤ ∑ b ∈ S, u b (choice b) :=
  Finset.sum_le_sum fun b _ => hbest b g

variable {W : World} {C : Contract W}

theorem clubs_beat_uniform {J Gd : Type*} {home : W.Being → J} {best : J → Gd} {u : C.State → W.Being → Gd → ℝ}
    {g : Gd} {lclub lcen : C.Law} (hf : lclub ∈ C.feasible)
    (hclub : ∀ s b, C.welfare lclub s b = u s b (best (home b))) (hcen : ∀ s b, C.welfare lcen s b = u s b g)
    (hpeak : ∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) {b₁ b₂ : W.Being}
    (hdiff : best (home b₁) ≠ best (home b₂)) (s₀ : C.State) : ¬ C.Justified lcen :=
  Subsidiarity.oates_not_justified hf hclub hcen hpeak hdiff s₀

theorem club_tasks_members {j : C.Level} {M : Set W.Being} (hscope : C.scope j = M) {t : C.Task}
    (ha : C.able j t) : C.affected t ⊆ M :=
  hscope ▸ C.able_scope j t ha

theorem club_no_own_standing {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : Contract.ExactRule C (Standing.withEntity C κ ν) ↔ ∀ b, κ * ν b = 0 :=
  Standing.withEntity_exact_iff (C := C) hκ hν hy

theorem club_council_weight {cG cy κe : ℝ} (hG : 0 < cG) (hy : 0 < cy) (hκ : 0 ≤ κe) :
    (¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧
      ¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy)) ↔ κe = cG :=
  Standing.representative_exact_iff hG hy hκ

theorem club_exit (L : Liberties C) {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hs : bySurrender l b x) (hi : irreversible l b x) :
    l ∉ Contract.PaternalismRules C L bySurrender irreversible :=
  Lineages.ownership_by_agreement_breaks_rule L hx hs hi

end Clubs

section Race

theorem undercut_pays {R σ s s' : ℝ} {h : ℝ → ℝ} (hlt : σ * (h s' - h s) < R / 2) :
    R / 2 - σ * h s < R - σ * h s' := by
  linarith

theorem no_stable_above {R σ s s₀ : ℝ} {h : ℝ → ℝ} (hh : Antitone h) (hσ : 0 ≤ σ)
    (hcheap : σ * (h s₀ - h s) < R / 2) {s' : ℝ} (h1 : s₀ ≤ s') :
    R / 2 - σ * h s < R - σ * h s' := by
  have : σ * h s' ≤ σ * h s₀ := mul_le_mul_of_nonneg_left (hh h1) hσ
  linarith

variable {W : World} {C : Contract W}

theorem standards_race_rejected {J : Type*} [Fintype J] [DecidableEq J] {home : W.Being → J} {σ : ℝ} (hσ : σ ≠ 0)
    (hJ : 2 ≤ Fintype.card J) {p : J → ℝ} (hp : Subsidiarity.LocalEquilibrium σ p) {lown lmin : C.Law}
    (hown : ∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b))
    (hmin : ∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b))
    (hf : lmin ∈ C.feasible) (s₀ : C.State) (b₀ : W.Being) : ¬ C.Justified lown :=
  Contract.not_justified_of_superior hf
    (Contract.superior_of_paretoBetter (Subsidiarity.spill_paretoBetter hσ hJ hp hown hmin s₀ b₀))

theorem hosting_race_rejected {J : Type*} [Fintype J] [Nonempty J] {home : W.Being → J} {a κ β ν tC : ℝ}
    {lrace lco : C.Law}
    (hrace : ∀ s b, C.welfare lrace s b = Tax.Wj a κ β ν (fun _ => Tax.tNash J κ β ν) (home b))
    (hco : ∀ s b, C.welfare lco s b = Tax.Wj a κ β ν (fun _ => tC) (home b)) (hfeas : lco ∈ C.feasible)
    (hκ : 0 < κ) (hν : 1 < ν) (htC : Tax.tNash J κ β ν < tC) (s₀ : C.State) (b₀ : W.Being) :
    ¬ C.Justified lrace :=
  Tax.race_not_justified hrace hco hfeas hκ hν htC s₀ b₀

theorem hosting_mobility {J : Type*} [Fintype J] {κ β ν ε : ℝ} (hκ : 0 ≤ κ) (hν : 1 < ν)
    (hn : 2 ≤ Fintype.card J) (hε : 0 < ε) (hβ : κ * (ν - 1) / (ν * Tax.mfrac J * ε) < β) :
    Tax.tNash J κ β ν < ε :=
  Tax.race_to_bottom hκ hν hn hε hβ

end Race

section Courts

theorem online_admissible_iff {eO eA L kO kA : ℝ} : eO * L + kO ≤ eA * L + kA ↔ (eO - eA) * L ≤ kA - kO := by
  constructor <;> intro h <;> linarith

variable {W : World} {C : Contract W}

theorem oral_not_superior {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hlt : (E - E') * R.stake case < R.burden) : ¬ C.Superior l' l :=
  R.not_superior_rates h hlt

theorem online_admissible {l l' : C.Law} (R : Courts.Reform C l l') {case : W.Being → ℝ} {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b)
    (hE : E ≤ E') (hc : ∀ b ∈ R.parties, 0 ≤ case b) (hb : 0 < R.burden) : ¬ C.Superior l' l := by
  have hst : 0 ≤ R.stake case :=
    Finset.sum_nonneg fun b hb' => mul_nonneg (mul_nonneg (C.chance_pos b).le (R.L_nonneg b hb')) (hc b hb')
  refine R.not_superior_rates h ?_
  have : (E - E') * R.stake case ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hst
  linarith

end Courts

section Property

variable {W : World} {C : Contract W}

theorem rival_open_access_rejected {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ}
    {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ} (hC : Property.Commons C G lo lq A c Xs d e κ)
    (hq : lq ∈ C.feasible) : ¬ C.Justified lo :=
  Property.openAccess_not_justified hC hq

theorem nonrival_exclusion_rejected_of_sharesGain {ι : Type*} [Nonempty C.State] {G : Finset W.Being}
    {lx lo : C.Law} {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hS : Contract.SharesGain C G lx lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ s, Contract.total C G lo s = κ s + ∑ i ∈ U, θ i) (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  hS.not_justified_of_total hout hx ho (Property.exclusion_loss_strict hθ hloss)

theorem nonrival_exclusion_rejected {ι : Type*} [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hR : Contract.Redistributable C G lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ s, Contract.total C G lo s = κ s + ∑ i ∈ U, θ i) (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  nonrival_exclusion_rejected_of_sharesGain
    (hR.sharesGain fun s => by rw [hx s, ho s]; linarith [Property.exclusion_loss_strict hθ hloss]) hout hx ho hθ
    hloss

theorem weights_finite_term {w : IP.Work} (hπ : 0 < w.prof) (hd : 0 < w.dwl) (hlt : w.cost - w.own < w.prof)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) : w.surplus 1 < w.surplus w.least :=
  IP.Work.perpetual_rejected hπ hd hlt hv

theorem compute_rival {ι : Type*} [DecidableEq ι] {U : Finset ι} {u u' : ι → ℝ} {K δ : ℝ} {i : ι} (hi : i ∈ U)
    (hfull : ∑ j ∈ U, u j = K) (hcap : ∑ j ∈ U, u' j ≤ K) (hmore : u' i = u i + δ) :
    ∑ j ∈ U.erase i, u' j ≤ ∑ j ∈ U.erase i, u j - δ := by
  rw [← Finset.add_sum_erase U u hi] at hfull
  rw [← Finset.add_sum_erase U u' hi] at hcap
  linarith

theorem compute_cap_binds {K : Type*} [DecidableEq K] {ctrl : W.Being ⊕ W.Entity → K}
    {H : Finset (W.Being ⊕ W.Entity)} {l : C.Law} {s : C.State} {κ : ℝ}
    (hcap : ∀ c, Contract.ctrlPower C ctrl H l s .computational c ≤ κ) :
    ∀ h ∈ H, C.power l s .computational h ≤ κ :=
  Contract.cap_of_ctrlCap hcap

end Property

section Hosting

noncomputable def endLoss (D μ m n : ℝ) : ℝ := if m ≤ n then μ else D

theorem least_notice {D μ m : ℝ} (hμD : μ < D) (n : ℝ) : endLoss D μ m n = μ ↔ m ≤ n := by
  unfold endLoss
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e hμD.ne', fun h' => absurd h' h⟩

theorem notice_needs_portability {D μ m N : ℝ} (hm : N < m) {n : ℝ} (hn : n ≤ N) : endLoss D μ m n = D := by
  unfold endLoss
  split_ifs with h
  · exact absurd h (not_le.2 (by linarith))
  · rfl

variable {W : World} {C : Contract W}

theorem host_damage_rejected {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop}
    (h : PersonalRights.RunsOn C lP lB k b dmg) (hB : lB ∈ C.feasible) : ¬ C.Justified lP :=
  PersonalRights.substrate_damage_rejected h hB

end Hosting

section Security

variable {X : Type*}

theorem insecure_without_liability [LinearOrder X] [OrderBot X] {c π : X → ℝ} {H : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, Torts.socialCost c π H y < Torts.socialCost c π H ⊥) {x : X} (hx : Lex.Minimizes c x) :
    ¬ Torts.EfficientCare c π H x :=
  Torts.none_inefficient hc hpays hx

theorem negligence_secures [LinearOrder X] {c π : X → ℝ} {H : ℝ} (hc : Monotone c) (hπ : Antitone π) (h0 : 0 ≤ H)
    (hπ0 : ∀ x, 0 ≤ π x) {xs : X} (hs : Torts.EfficientCare c π H xs) :
    Lex.Minimizes (Torts.negCost c π H xs) xs ∧
      ∀ x, Lex.Minimizes (Torts.negCost c π H xs) x → Torts.EfficientCare c π H x :=
  Torts.negligence_efficient hc hπ h0 hπ0 hs

theorem untraceable_underdeters {c π : X → ℝ} {H τ : ℝ} (hτ : τ < 1) (hH : 0 < H) {xA xs : X}
    (hxA : Lex.Minimizes (Torts.cappedCost c π H (τ * H)) xA) (hs : Torts.EfficientCare c π H xs) :
    π xs ≤ π xA :=
  Torts.judgmentProof_more_risk (by nlinarith) hxA hs

variable {W : World} {C : Contract W}

theorem standard_beats_liability_of_sharesGain {X : Type*} [Nonempty C.State] {c π : X → ℝ} {H : ℝ} {xA xs : X}
    {G : Finset W.Being} {lL lS : C.Law} {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hS : Contract.SharesGain C G lL lS) (hs : Torts.EfficientCare c π H xs)
    (hne : ¬ Torts.EfficientCare c π H xA) : ¬ C.Justified lL := by
  refine h.not_justified_of_sharesGain hS ?_
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact lt_of_le_of_lt (hs y) (not_le.1 hy)

theorem standard_beats_liability [Nonempty C.State] {c π : X → ℝ} {H : ℝ} {xA xs : X} {G : Finset W.Being}
    {lL lS : C.Law} {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hT : Contract.Transfers C G) (hf : lS ∈ C.feasible) (hs : Torts.EfficientCare c π H xs)
    (hne : ¬ Torts.EfficientCare c π H xA) : ¬ C.Justified lL :=
  standard_beats_liability_of_sharesGain h
    (hT.sharesGain hf fun s => by rw [h.total_l s, h.total_l' s]; linarith [hs xA]) hs hne

end Security

section Disclosure

noncomputable def exposure (ρ a P d : ℝ) : ℝ := ρ * d + a * max (P - d) 0

theorem exposure_at_patch (ρ a P : ℝ) : exposure ρ a P P = ρ * P := by
  unfold exposure
  rw [sub_self, max_self, mul_zero, add_zero]

theorem exposure_publish_now {ρ a P : ℝ} (hP : 0 ≤ P) : exposure ρ a P 0 = a * P := by
  unfold exposure
  rw [sub_zero, max_eq_left hP, mul_zero, zero_add]

theorem cvd_optimal {ρ a P d : ℝ} (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) : exposure ρ a P P ≤ exposure ρ a P d := by
  rw [exposure_at_patch]
  unfold exposure
  rcases le_total d P with h | h
  · rw [max_eq_left (sub_nonneg.2 h)]
    nlinarith [mul_le_mul_of_nonneg_right hρa (sub_nonneg.2 h)]
  · rw [max_eq_right (sub_nonpos.2 h)]
    nlinarith [mul_nonneg hρ (sub_nonneg.2 h)]

theorem cvd_strict {ρ a P d : ℝ} (hρ : 0 < ρ) (hρa : ρ < a) (hd : d ≠ P) : exposure ρ a P P < exposure ρ a P d := by
  rw [exposure_at_patch]
  unfold exposure
  rcases lt_or_gt_of_ne hd with h | h
  · rw [max_eq_left (sub_nonneg.2 h.le)]
    nlinarith [mul_pos (sub_pos.2 hρa) (sub_pos.2 h)]
  · rw [max_eq_right (sub_nonpos.2 h.le)]
    nlinarith [mul_pos hρ (sub_pos.2 h)]

theorem never_publish_worse {ρ P N : ℝ} (hρ : 0 < ρ) (hN : P < N) : ρ * P < ρ * N :=
  mul_lt_mul_of_pos_left hN hρ

theorem research_lowers_exposure {ρ a P N : ℝ} (hρ : 0 < ρ) (hN : P < N) : exposure ρ a P P < ρ * N := by
  rw [exposure_at_patch]
  exact never_publish_worse hρ hN

variable {W : World} {C : Contract W}

structure Disclosure (C : Contract W) (law : ℕ → C.Law) (U : Finset W.Being) (u H ρ a : ℝ) (P : ℕ) : Prop where
  user : ∀ d s b, b ∈ U → C.welfare (law d) s b = u - H * exposure ρ a P d
  other : ∀ d s b, b ∉ U → C.welfare (law d) s b = C.welfare (law P) s b

theorem Disclosure.le {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Disclosure C law U u H ρ a P) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) (d : ℕ) (s : C.State)
    (b : W.Being) : C.welfare (law d) s b ≤ C.welfare (law P) s b := by
  by_cases hb : b ∈ U
  · rw [h.user d s b hb, h.user P s b hb]
    have := mul_le_mul_of_nonneg_left (cvd_optimal (P := (P : ℝ)) (d := (d : ℝ)) hρ hρa) hH
    linarith
  · rw [h.other d s b hb]

theorem Disclosure.prefers {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Disclosure C law U u H ρ a P) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hρa : ρ ≤ a) (d : ℕ) :
    C.Prefers (law P) (law d) :=
  Contract.prefers_of_le (h.le hH hρ hρa d)

theorem Disclosure.not_justified [Nonempty C.State] {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P : ℕ}
    (h : Disclosure C law U u H ρ a P) (hH : 0 < H) (hρ : 0 < ρ) (hρa : ρ < a) (hU : U.Nonempty) {d : ℕ}
    (hd : d ≠ P) (hf : law P ∈ C.feasible) : C.Superior (law P) (law d) ∧ ¬ C.Justified (law d) := by
  have hpb : C.ParetoBetter (law P) (law d) := by
    refine ⟨h.le hH.le hρ.le hρa.le d, ?_⟩
    obtain ⟨b, hb⟩ := hU
    obtain ⟨s⟩ := ‹Nonempty C.State›
    refine ⟨s, b, ?_⟩
    rw [h.user d s b hb, h.user P s b hb]
    have := mul_lt_mul_of_pos_left
      (cvd_strict (P := (P : ℝ)) (d := (d : ℝ)) hρ hρa (by exact_mod_cast hd)) hH
    linarith
  exact ⟨Contract.superior_of_paretoBetter hpb, fun hj => hj.efficient ⟨law P, hf, hpb⟩⟩

end Disclosure

section Taxes

theorem origin_moves_hardware {p c₁ c₂ t₁ t₂ : ℝ} (hgap : c₂ - c₁ < p * (t₁ - t₂)) :
    p * t₂ + c₂ < p * t₁ + c₁ := by
  linarith

theorem destination_buyer_compares {pA pB t : ℝ} (ht : 0 < 1 + t) : pA * (1 + t) ≤ pB * (1 + t) ↔ pA ≤ pB :=
  TaxBases.destination_neutral ht

theorem turnover_shuts {R K t : ℝ} (hprof : K < R) (hmargin : R - K < t * R) :
    0 < R - K ∧ R - K - t * R < 0 :=
  ⟨by linarith, by linarith⟩

theorem turnover_shuts_some {t R : ℝ} (ht : 0 < t) (hR : 0 < R) : ∃ K, K < R ∧ R - K - t * R < 0 :=
  ⟨R - t * R / 2, by nlinarith, by nlinarith⟩

theorem profit_tax_keeps {R K τ : ℝ} (hprof : K < R) (hτ : τ < 1) : 0 < (1 - τ) * (R - K) :=
  mul_pos (by linarith) (by linarith)

theorem dst_cascades (v₁ v₂ t : ℝ) :
    (v₁ * (1 + t) + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂) + t * v₁ * (1 + t) ∧
      ((v₁ + v₂) * (1 + t) - (v₁ + v₂) = t * (v₁ + v₂)) :=
  TaxBases.turnover_cascades v₁ v₂ t

variable {W : World} {C : Contract W}

theorem dst_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law}
    {κ : C.State → ℝ} {σ : ℝ} (h : Contract.SocialCost C G lD lP κ σ 0) (hS : Contract.SharesGain C G lD lP)
    (hσ : 0 < σ) : ¬ C.Justified lD :=
  h.not_justified_of_sharesGain hS hσ

theorem dst_not_justified [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law} {κ : C.State → ℝ} {σ : ℝ}
    (h : Contract.SocialCost C G lD lP κ σ 0) (hT : Contract.Transfers C G) (hf : lP ∈ C.feasible) (hσ : 0 < σ) :
    ¬ C.Justified lD :=
  dst_not_justified_of_sharesGain h (hT.sharesGain hf fun s => by rw [h.total_l s, h.total_l' s]; linarith) hσ

end Taxes

section Data

variable {W : World} {C : Contract W}

structure Localization (C : Contract W) (lL lA : C.Law) (S F : Finset W.Being) (vS vF kL hL kA hA : ℝ) : Prop where
  subj_home : ∀ s b, b ∈ S → C.welfare lL s b = vS - hL
  subj_abroad : ∀ s b, b ∈ S → C.welfare lA s b = vS - hA
  firm_home : ∀ s b, b ∈ F → C.welfare lL s b = vF - kL
  firm_abroad : ∀ s b, b ∈ F → C.welfare lA s b = vF - kA
  out : ∀ s b, b ∉ S → b ∉ F → C.welfare lL s b = C.welfare lA s b

theorem Localization.not_justified [Nonempty C.State] {lL lA : C.Law} {S F : Finset W.Being}
    {vS vF kL hL kA hA : ℝ} (h : Localization C lL lA S F vS vF kL hL kA hA) (hh : hA ≤ hL) (hk : kA < kL)
    (hF : ∃ b ∈ F, b ∉ S) (hf : lA ∈ C.feasible) : ¬ C.Justified lL := by
  obtain ⟨b₀, hb₀, -⟩ := hF
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  refine General.not_justified_of_group hf (fun s b hbF => ?_) (fun s b hbF => ?_) ⟨s₀, b₀, hb₀, ?_⟩
  · rw [h.firm_home s b hbF, h.firm_abroad s b hbF]
    linarith
  · by_cases hS : b ∈ S
    · rw [h.subj_home s b hS, h.subj_abroad s b hS]
      linarith
    · rw [h.out s b hS hbF]
  · rw [h.firm_home s₀ b₀ hb₀, h.firm_abroad s₀ b₀ hb₀]
    linarith

theorem own_data_move (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x)
    (hf : L.lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l :=
  International.restriction_rejected L hx hf hothers hself hgain

end Data

section Moving

variable {W : World} {C : Contract W}

theorem move_restriction_rejected (L : Liberties C) {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free l b x) (hf : L.lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (L.lift l b x) s c)
    (hself : ∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b)
    (hgain : ∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) :
    ¬ C.ExAnteFreedom L.competent L.lift l :=
  own_data_move L hx hf hothers hself hgain

open Classical in

theorem move_passes_strict_iff (compt : C.State → W.Being → Prop) {l l' : C.Law} {b : W.Being}
    (hsov : ∀ s, C.welfare l s b ≤ C.welfare l' s b) {T : ℕ} (hT : W.gen b ≤ T) :
    Contract.valueP C T id (Contract.judged C compt l l' b) < C.value T id l ↔
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) <
        ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) :=
  International.migration_passes_strict_iff compt hsov hT

theorem copies_one_standing (b : W.Being) (P : Finset Place)
    (hP : ∀ c, W.lineage c = W.lineage b → W.place c ∈ P) :
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b) :=
  Lineages.distributed_copies (C := C) b P hP

theorem spread_escapes {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) : (∑ _j : Fin n, κ) = n * κ ∧ κ < n * κ := by
  refine ⟨by simp, ?_⟩
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end Moving

section Bottlenecks

theorem single_root_worse {h : ℝ → ℝ} (hT : StrictMonoOn (fun x => h x / x) (Set.Ioc 0 1)) {k' : ℕ} (hk : 1 < k')
    {p : ℝ} (hp : 0 < p) : (k' : ℝ) * (p * h (1 / k')) < p * h 1 := by
  have h1 := Bottlenecks.split_operators hT one_pos hk hp
  rw [Nat.cast_one, one_mul, div_one] at h1
  exact h1

theorem concurrence_slip {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) : p ^ (m + 1) < p ^ m := by
  have := pow_pos hp0 m
  rw [pow_succ]
  nlinarith

variable {W : World} {C : Contract W}

theorem root_verifier (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ :=
  Bottlenecks.verifier_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw

end Bottlenecks

section Cooperation

variable {W : World} {C : Contract W}

theorem cooperation_level {t : C.Task} {j : C.Level} (ha : C.able j t) {k v : W.Being} (hk : k ∈ C.affected t)
    (hv : v ∈ C.affected t) : k ∈ C.scope j ∧ v ∈ C.scope j :=
  ⟨C.able_scope j t ha hk, C.able_scope j t ha hv⟩

theorem host_underenforces {D : Set ℝ} {c : ℝ → ℝ} {β β' x y : ℝ} (hβ : β < β') (hx : x ∈ D) (hy : y ∈ D)
    (hxmax : ∀ z ∈ D, β * z - c z ≤ β * x - c x) (hymax : ∀ z ∈ D, β' * z - c z ≤ β' * y - c y) : x ≤ y :=
  International.le_of_argmax hβ hx hy hxmax hymax

theorem unreached_undeterred {g f : ℝ} (hg : 0 < g) : 0 * f < g := by
  rw [zero_mul]
  exact hg

theorem cooperation_deters_iff {g f r : ℝ} (hr : 0 < r) : g ≤ r * f ↔ g / r ≤ f := by
  rw [div_le_iff₀ hr, mul_comm]

end Cooperation

section Countermeasures

theorem least_countermeasure {π g k : ℝ} (hπ : 0 < π) :
    International.attackGain π g k ≤ 0 ↔ (1 - π) * g / π ≤ k := by
  unfold International.attackGain
  exact Lex.countermeasure_conduct hπ

variable {W : World} {C : Contract W}

structure Countermeasure (C : Contract W) (law : ℝ → C.Law) (U : Finset W.Being) (kmin ε w₀ : ℝ) : Prop where
  innocent : ∀ k s b, kmin ≤ k → b ∈ U → C.welfare (law k) s b = w₀ - ε * k
  other : ∀ k s b, kmin ≤ k → b ∉ U → C.welfare (law k) s b = C.welfare (law kmin) s b

theorem Countermeasure.excess_not_justified [Nonempty C.State] {law : ℝ → C.Law} {U : Finset W.Being}
    {kmin ε w₀ : ℝ} (h : Countermeasure C law U kmin ε w₀) (hε : 0 < ε) (hU : U.Nonempty) {k : ℝ} (hk : kmin < k)
    (hf : law kmin ∈ C.feasible) : ¬ C.Justified (law k) := by
  obtain ⟨b₀, hb₀⟩ := hU
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact General.not_justified_of_group_const (fun s b hb => h.innocent k s b hk.le hb)
    (fun s b hb => h.innocent kmin s b le_rfl hb) (by nlinarith) (fun s b hb => (h.other k s b hk.le hb).le) hb₀
    s₀ hf

theorem coercive_cyber_act_needs_concurrence {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.Justified l) (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  Policing.search_needs_concurrence h P ha

end Countermeasures

section Searches

variable {W : World} {C : Contract W}

theorem hardware_search_needs_warrant {holder : C.Office → W.Being} {K : Control C} {l : C.Law}
    (h : C.Justified l) (P : Checks.CheckPremiseC C holder K) {a : C.Act} (ha : C.coercive a) :
    ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a :=
  coercive_cyber_act_needs_concurrence h P ha

theorem host_consent_no_warrant {holder : C.Office → W.Being} {lP lW : C.Law} (R : Checks.Remedy C holder lP lW)
    (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) : ¬ C.Superior lW lP :=
  Checks.dependent_warrant_not_superior R h

end Searches

section Standing

variable {W : World} {C : Contract W}

theorem standing_by_kind {b b' : W.Being} (hb : W.kind b ≠ .animal) (hb' : W.kind b' ≠ .animal) :
    C.standing (W.lineage b) = C.standing (W.lineage b') :=
  C.persons_equal b b' hb hb'

theorem cyber_copy_chance {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) :
    C.chance b = C.chance h / copies b :=
  Contract.copy_chance (C := C) hb hh hs

end Standing

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)
open Worlds.Two3 (mkJ mkJ_badMinority TLaw tw mkT mkT_transfers)

def kdC : Fin 3 → Kind := ![.ai, .human, .merged]

theorem hnaC : ∀ b, kdC b ≠ .animal := by
  intro b
  fin_cases b <;> simp [kdC]

theorem cyber_person : (Worlds.pers 3 kdC hnaC).substrate 0 = .cyber := rfl

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

abbrev geoM : Geography Lineages.M.world where
  Site := Bool
  Polity := Bool
  hw _ := {true}
  terr j := {j}
  placeOf _ := .earth
  refines _ _ _ := rfl

theorem escape_consistent :
    Escape (Lineages.M.harmM 3 0) geoM false true false true 3 0 ∧ Lineages.M.substM 3 = .cyber ∧
      (Lineages.M.harmM 3 0).Justified true ∧ ¬ (Lineages.M.harmM 3 0).Justified false ∧
      BadMinority (Lineages.M.harmM 3 0) := by
  have hE : Escape (Lineages.M.harmM 3 0) geoM false true false true 3 0 := by
    refine ⟨Lineages.M.harm_consistent 3 0, ?_, ⟨true, Set.mem_singleton true, Set.mem_singleton true⟩⟩
    rintro ⟨x, hx, hxj⟩
    have e1 : x = true := hx
    have e2 : x = false := hxj
    rw [e1] at e2
    exact Bool.noConfusion e2
  exact ⟨hE, rfl, Lineages.M.harm_justified 3 0, hE.not_justified (Set.mem_univ _),
    Lineages.M.badMinority _ _ _ _⟩

theorem escape_needed :
    Lineages.M.nullM.Justified false ∧
      ∀ (jU jH : Bool) (k t : Lineages.M.B), ¬ Escape Lineages.M.nullM geoM false true jU jH k t :=
  ⟨Lineages.M.harm_needed.1, fun _ _ k t h => Lineages.M.harm_needed.2 k t h.harm⟩

abbrev geoJ : Geography (Worlds.pers 3 kd hna) where
  Site := Fin 3
  Polity := Bool
  hw b := {b}
  terr j := if j then {0, 1} else {2}
  placeOf _ := .earth
  refines _ _ _ := rfl

def polJ (x : Fin 3) : Bool := if x = 2 then false else true

theorem partitionJ : (geoJ kd hna).Partition polJ := by
  refine ⟨fun x j => ?_⟩
  cases j <;> fin_cases x <;> simp [geoJ, polJ]

theorem reach_consistent (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    Reach (mkJ kd hna w) (geoJ kd hna) id ∧ BadMinority (mkJ kd hna w) ∧
      (2 : Fin 3) ∈ (mkJ kd hna w).scope false ∧ (2 : Fin 3) ∉ (mkJ kd hna w).scope true ∧
      ¬ (geoJ kd hna).Enforceable true 2 := by
  refine ⟨⟨fun j b _ => ?_⟩, mkJ_badMinority kd hna w, ?_, ?_, ?_⟩
  · show b ∈ (if j then ({0, 1} : Set (Fin 3)) else {2}) ↔
      ∃ x ∈ ({b} : Set (Fin 3)), x ∈ (if j then ({0, 1} : Set (Fin 3)) else {2})
    constructor
    · intro h
      exact ⟨b, Set.mem_singleton b, h⟩
    · rintro ⟨x, hx, h⟩
      rw [Set.mem_singleton_iff.1 hx] at h
      exact h
  · show (2 : Fin 3) ∈ (if false then ({0, 1} : Set (Fin 3)) else {2})
    simp
  · show (2 : Fin 3) ∉ (if true then ({0, 1} : Set (Fin 3)) else {2})
    simp
  · rw [Geography.enforceable_single_iff (partitionJ kd hna) (rfl : (geoJ kd hna).hw 2 = {2})]
    simp [polJ]

abbrev geoJ' : Geography (Worlds.pers 3 kd hna) where
  Site := Fin 3
  Polity := Bool
  hw b := if b = 2 then {0} else {b}
  terr j := if j then {0, 1} else {2}
  placeOf _ := .earth
  refines _ _ _ := rfl

theorem reach_needed (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) :
    (geoJ' kd hna).Enforceable true 2 ∧ (2 : Fin 3) ∉ (mkJ kd hna w).scope true ∧
      ¬ Reach (mkJ kd hna w) (geoJ' kd hna) id := by
  have hE : (geoJ' kd hna).Enforceable true 2 := ⟨0, by simp [geoJ'], by simp [geoJ']⟩
  have hn : (2 : Fin 3) ∉ (mkJ kd hna w).scope true := by
    show (2 : Fin 3) ∉ (if true then ({0, 1} : Set (Fin 3)) else {2})
    simp
  exact ⟨hE, hn, fun hR => hn ((hR.scope_iff true 2 ⟨0, by simp [geoJ']⟩).2 hE)⟩

noncomputable def wN (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = false ∧ s.1 = 1 ∧ b = 0 then -1 else 0

theorem tenancy_consistent :
    Contract.Tenancy (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)) false true 1 0 ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)).Justified true ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)).Justified false ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hT : Contract.Tenancy (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN (fun _ _ _ => ()) (fun _ _ => True))
      false true 1 0 := by
    refine ⟨show (1 : Fin 3) ≠ 0 by decide, fun s => ?_, ⟨((1 : Fin 3), ()), ?_⟩, fun s => ?_,
      fun s c hc0 _ => ?_⟩
    · show wN false s 0 ≤ wN true s 0
      rcases s with ⟨i, u⟩
      fin_cases i <;> simp [wN]
    · show wN false ((1 : Fin 3), ()) 0 < wN true ((1 : Fin 3), ()) 0
      norm_num [wN]
    · show wN false s 1 ≤ wN true s 1
      simp [wN]
    · show wN false s c ≤ wN true s c
      simp [wN, hc0]
  exact ⟨hT, (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm (Contract.superior_of_paretoBetter
    hT.paretoBetter)), hT.not_justified (Set.mem_univ _), mk3_badMinority _ _ _⟩

noncomputable def wN0 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = true ∧ b = 1 then -1 else if l = false ∧ s.1 = 1 ∧ b = 0 then -1 else 0

theorem tenancy_needed :
    (∀ s, (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare false s 0 ≤
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare true s 0) ∧
    (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare true
      ((0 : Fin 3), ()) 1 <
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).welfare false
      ((0 : Fin 3), ()) 1 ∧
    (mk3 (kd := kd) (hna := hna) Unit Bool Unit wN0 (fun _ _ _ => ()) (fun _ _ => True)).Justified false := by
  refine ⟨fun s => ?_, ?_, ?_⟩
  · show wN0 false s 0 ≤ wN0 true s 0
    rcases s with ⟨i, u⟩
    fin_cases i <;> simp [wN0]
  · show wN0 true ((0 : Fin 3), ()) 1 < wN0 false ((0 : Fin 3), ()) 1
    norm_num [wN0]
  · refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    simp [wN0, Fintype.sum_prod_type]

noncomputable def wV (d : ℕ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := -exposure 1 2 ((1 : ℕ) : ℝ) d

theorem disclosure_consistent :
    Disclosure (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)) id Finset.univ
        0 1 1 2 1 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)).Justified 1 ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)).Justified 0 ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hD : Disclosure (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)) id
      Finset.univ 0 1 1 2 1 := by
    refine ⟨fun d s b _ => ?_, fun d s b hb => absurd (Finset.mem_univ b) hb⟩
    show wV d s b = 0 - 1 * exposure 1 2 ((1 : ℕ) : ℝ) d
    unfold wV
    ring
  have : Nonempty (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV (fun _ _ _ => ()) (fun _ _ => True)).State :=
    ⟨((0 : Fin 3), ())⟩
  refine ⟨hD, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩,
    (hD.not_justified (d := 0) one_pos one_pos (by norm_num) ⟨0, Finset.mem_univ _⟩ (by decide)
      (Set.mem_univ _)).2,
    mk3_badMinority _ _ _⟩
  show wV l' s b ≤ wV 1 s b
  unfold wV
  have := cvd_optimal (ρ := 1) (a := 2) (P := ((1 : ℕ) : ℝ)) (d := (l' : ℝ)) (by norm_num) (by norm_num)
  push_cast at this ⊢
  linarith

noncomputable def wV0 (d : ℕ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := -exposure 1 1 ((1 : ℕ) : ℝ) d

theorem disclosure_needed :
    Disclosure (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV0 (fun _ _ _ => ()) (fun _ _ => True)) id Finset.univ
        0 1 1 1 1 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℕ Unit wV0 (fun _ _ _ => ()) (fun _ _ => True)).Justified 0 := by
  refine ⟨⟨fun d s b _ => ?_, fun d s b hb => absurd (Finset.mem_univ b) hb⟩,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩⟩
  · show wV0 d s b = 0 - 1 * exposure 1 1 ((1 : ℕ) : ℝ) d
    unfold wV0
    ring
  · show wV0 l' s b ≤ wV0 0 s b
    unfold wV0
    have h1 := cvd_optimal (ρ := 1) (a := 1) (P := ((1 : ℕ) : ℝ)) (d := (l' : ℝ)) (by norm_num) le_rfl
    have h2 : exposure 1 1 ((1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = exposure 1 1 ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) := by
      rw [exposure_at_patch, Nat.cast_zero, exposure_publish_now (by norm_num)]
    linarith

noncomputable def wD (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-1, 0, 0] else ![-1, -2, 0]

theorem localization_consistent :
    Localization (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)) false true
        {0} {1} 0 0 2 1 0 1 ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)).Justified true ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)).Justified false ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hL : Localization (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True))
      false true {0} {1} 0 0 2 1 0 1 := by
    refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b h0 h1 => ?_⟩
    · rw [Finset.mem_singleton.1 hb]; show wD false s 0 = 0 - 1; norm_num [wD]
    · rw [Finset.mem_singleton.1 hb]; show wD true s 0 = 0 - 1; norm_num [wD]
    · rw [Finset.mem_singleton.1 hb]; show wD false s 1 = 0 - 2; norm_num [wD]
    · rw [Finset.mem_singleton.1 hb]; show wD true s 1 = 0 - 0; norm_num [wD]
    · have hb : b = 2 := by
        fin_cases b
        · exact absurd (Finset.mem_singleton_self _) h0
        · exact absurd (Finset.mem_singleton_self _) h1
        · rfl
      rw [hb]
      show wD false s 2 = wD true s 2
      simp [wD]
  have : Nonempty (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD (fun _ _ _ => ()) (fun _ _ => True)).State :=
    ⟨((0 : Fin 3), ())⟩
  have hn := hL.not_justified (by norm_num) (by norm_num) ⟨1, Finset.mem_singleton_self _, show (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) by decide⟩
    (Set.mem_univ _)
  refine ⟨hL, (mk3_justified_iff _ _ _ true).2 fun hs => ?_, hn, mk3_badMinority _ _ _⟩
  refine Contract.not_superior_of_le (fun s b => ?_) hs
  show wD false s b ≤ wD true s b
  fin_cases b <;> simp [wD]

noncomputable def wD0 (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![-5, 0, 0] else ![0, -2, 0]

theorem localization_needed :
    Localization (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD0 (fun _ _ _ => ()) (fun _ _ => True)) false true
        {0} {1} 0 0 2 0 0 5 ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wD0 (fun _ _ _ => ()) (fun _ _ => True)).Justified false := by
  refine ⟨⟨fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b h0 h1 => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 hb]; show wD0 false s 0 = 0 - 0; norm_num [wD0]
  · rw [Finset.mem_singleton.1 hb]; show wD0 true s 0 = 0 - 5; norm_num [wD0]
  · rw [Finset.mem_singleton.1 hb]; show wD0 false s 1 = 0 - 2; norm_num [wD0]
  · rw [Finset.mem_singleton.1 hb]; show wD0 true s 1 = 0 - 0; norm_num [wD0]
  · have hb : b = 2 := by
      fin_cases b
      · exact absurd (Finset.mem_singleton_self _) h0
      · exact absurd (Finset.mem_singleton_self _) h1
      · rfl
    rw [hb]
    show wD0 false s 2 = wD0 true s 2
    simp [wD0]
  · refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wD0]

noncomputable def wK (k : ℝ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if 1 ≤ k then -k else -100

theorem countermeasure_consistent :
    Countermeasure (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)) id
        Finset.univ 1 1 0 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)).Justified 1 ∧
      ¬ (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)).Justified 2 ∧
      BadMinority (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)) := by
  have hK : Countermeasure (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)) id
      Finset.univ 1 1 0 := by
    refine ⟨fun k s b hk _ => ?_, fun k s b _ hb => absurd (Finset.mem_univ b) hb⟩
    show wK k s b = 0 - 1 * k
    simp [wK, hk]
  have : Nonempty (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK (fun _ _ _ => ()) (fun _ _ => True)).State :=
    ⟨((0 : Fin 3), ())⟩
  refine ⟨hK, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩,
    hK.excess_not_justified one_pos ⟨0, Finset.mem_univ _⟩ (by norm_num) (Set.mem_univ _),
    mk3_badMinority _ _ _⟩
  show wK l' s b ≤ wK 1 s b
  have h1 : wK 1 s b = -1 := by simp [wK]
  rw [h1]
  unfold wK
  split_ifs with h
  · linarith
  · norm_num

noncomputable def wK0 (k : ℝ) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if 1 ≤ k then 0 else -100

theorem countermeasure_needed :
    Countermeasure (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK0 (fun _ _ _ => ()) (fun _ _ => True)) id
        Finset.univ 1 0 0 ∧
      (mk3 (kd := kd) (hna := hna) Unit ℝ Unit wK0 (fun _ _ _ => ()) (fun _ _ => True)).Justified 2 := by
  refine ⟨⟨fun k s b hk _ => ?_, fun k s b _ hb => absurd (Finset.mem_univ b) hb⟩,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩⟩
  · show wK0 k s b = 0 - 0 * k
    simp [wK0, hk]
  · show wK0 l' s b ≤ wK0 2 s b
    unfold wK0
    split_ifs <;> norm_num at *

noncomputable def baseS (l : Bool) (_ : Fin 3 × Unit) (_ : Fin 3) : ℝ := if l then 1 else 0

theorem surplus_consistent :
    Contract.SocialCost (mkT kd hna baseS) Finset.univ (false, 0) (true, 0) (fun _ => 3) 3 0 ∧
      Contract.Transfers (mkT kd hna baseS) Finset.univ ∧ ¬ (mkT kd hna baseS).Justified (false, 0) ∧
      BadMinority (mkT kd hna baseS) := by
  have hS : Contract.SocialCost (mkT kd hna baseS) Finset.univ (false, 0) (true, 0) (fun _ => 3) 3 0 := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩
    · show ∑ b ∈ Finset.univ, tw baseS (false, 0) s b = 3 - 3
      simp [tw, baseS]
    · show ∑ b ∈ Finset.univ, tw baseS (true, 0) s b = 3 - 0
      simp [tw, baseS]
  have : Nonempty (mkT kd hna baseS).State := ⟨((0 : Fin 3), ())⟩
  exact ⟨hS, mkT_transfers kd hna baseS, hS.not_justified (mkT_transfers kd hna baseS) (Set.mem_univ _)
    (by norm_num), mk3_badMinority _ _ _⟩

noncomputable def wTN (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![4, 0, 0] else ![1, 1, 1]

theorem surplus_needs_transfers :
    Contract.SocialCost (mk3 (kd := kd) (hna := hna) Unit Bool Unit wTN (fun _ _ _ => ()) (fun _ _ => True)) Finset.univ
        false true (fun _ => 0) (-3) (-4) ∧
      (mk3 (kd := kd) (hna := hna) Unit Bool Unit wTN (fun _ _ _ => ()) (fun _ _ => True)).Justified false := by
  refine ⟨⟨fun s => ?_, fun s => ?_, fun s b hb => absurd (Finset.mem_univ b) hb⟩, ?_⟩
  · show ∑ b ∈ Finset.univ, wTN false s b = 0 - -3
    simp [wTN, Fin.sum_univ_three]
    norm_num
  · show ∑ b ∈ Finset.univ, wTN true s b = 0 - -4
    simp [wTN, Fin.sum_univ_three]
  · refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt (chooser_min 1)
      (Filter.Eventually.of_forall fun T => ?_))
    rw [mk3_value, mk3_value]
    norm_num [wTN, min_def]

@[deprecated (since := "2026-12-11")] alias mkJ := Worlds.Two3.mkJ
@[deprecated (since := "2026-12-11")] alias mkJ_badMinority := Worlds.Two3.mkJ_badMinority
@[deprecated (since := "2026-12-11")] alias TLaw := Worlds.Two3.TLaw
@[deprecated (since := "2026-12-11")] alias tw := Worlds.Two3.tw
@[deprecated (since := "2026-12-11")] alias mkT := Worlds.Two3.mkT
@[deprecated (since := "2026-12-11")] alias mkT_transfers := Worlds.Two3.mkT_transfers

end Models

@[deprecated (since := "2026-12-11")] alias Surplus := Contract.SocialCost
@[deprecated (since := "2026-12-11")] alias Surplus.not_justified := Contract.SocialCost.not_justified
@[deprecated (since := "2026-12-11")] alias Tenancy := Contract.Tenancy
@[deprecated (since := "2026-12-11")] alias Tenancy.paretoBetter := Contract.Tenancy.paretoBetter
@[deprecated (since := "2026-12-11")] alias Tenancy.not_justified := Contract.Tenancy.not_justified

end Lex.Cyberspace
