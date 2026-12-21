import Lex.JointWitnessV

open Finset Filter

namespace Lex.JointWitnessVI

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

section Coin

open Classical

variable {W : World}

structure SameProv (C : Contract W) (P : C.Law → C.Law → Prop) : Prop where
  refl : ∀ x, P x x
  inForce : ∀ x y m, P x y → C.inForce x m → C.inForce y m
  without : ∀ x y m, P x y → P (C.without x m) (C.without y m)

theorem sum_coin {C : Contract W} (g : C.State × Fin 2 → ℝ) :
    ∑ st ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)), g st = ∑ s ∈ C.states, (g (s, 0) + g (s, 1)) := by
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun s _ => Fin.sum_univ_two _

noncomputable def coin (C : Contract W) (P : C.Law → C.Law → Prop) (hP : SameProv C P) : Contract W where
  Law := {f : Fin 2 → C.Law // P (f 0) (f 1)}
  feasible := {f | ∀ n, f.1 n ∈ C.feasible}
  State := C.State × Fin 2
  states := C.states ×ˢ Finset.univ
  mem_states st := Finset.mem_product.2 ⟨C.mem_states _, Finset.mem_univ _⟩
  prob st := C.prob st.1 / 2
  prob_pos st := by have := C.prob_pos st.1; positivity
  bad st := C.bad st.1
  bad_actor st := C.bad_actor st.1
  some_bad st := C.some_bad st.1
  some_good st := C.some_good st.1
  bad_possible b hb := by
    obtain ⟨⟨s, h1⟩, ⟨s', h2⟩⟩ := C.bad_possible b hb
    exact ⟨⟨(s, 0), h1⟩, ⟨(s', 0), h2⟩⟩
  chance := C.chance
  chance_pos := C.chance_pos
  standing := C.standing
  standing_split := C.standing_split
  copies_equal := C.copies_equal
  persons_equal := C.persons_equal
  animal_lower := C.animal_lower
  welfare f st b := C.welfare (f.1 st.2) st.1 b
  suffering f st b := C.suffering (f.1 st.2) st.1 b
  share f st b := C.share (f.1 st.2) st.1 b
  good := C.good
  env f st := C.env (f.1 st.2) st.1
  use f st := C.use (f.1 st.2) st.1
  regen := C.regen
  suffering_nonneg f st b := C.suffering_nonneg _ _ _
  suffering_sentient f st b h := C.suffering_sentient _ _ _ h
  consents f st b := C.consents (f.1 st.2) st.1 b
  consents_party f st b h := C.consents_party _ _ _ h
  welfare_eq f st b := C.welfare_eq _ _ _
  good_mono_share := C.good_mono_share
  good_mono_env := C.good_mono_env
  use_nonneg f st := C.use_nonneg _ _
  env_nonneg f st := C.env_nonneg _ _
  env_step f st := C.env_step _ _
  regen_mono := C.regen_mono
  share_nonneg f st := C.share_nonneg _ _
  budget f st := C.budget _ _
  Action := C.Action
  act f st := C.act (f.1 st.2) st.1
  payoffIf f st := C.payoffIf (f.1 st.2) st.1
  malice f st := C.malice (f.1 st.2) st.1
  malice_nonneg f st := C.malice_nonneg _ _
  malice_good f st b h := C.malice_good _ _ _ h
  payoff_act f st := C.payoff_act _ _
  selfish st := C.selfish st.1
  self_interest f st b ha hs := C.self_interest _ _ _ ha hs
  mostly_selfish b hb := by
    have h := C.mostly_selfish b hb
    rw [Finset.sum_filter] at h ⊢
    rw [sum_coin, sum_coin]
    calc ∑ s ∈ C.states, (C.prob (s, (0 : Fin 2)).1 / 2 + C.prob (s, (1 : Fin 2)).1 / 2)
        = ∑ s ∈ C.states, C.prob s := Finset.sum_congr rfl fun s _ => by dsimp only; ring
      _ < 2 * ∑ s ∈ C.states, (if C.selfish s b then C.prob s else 0) := h
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun s _ => by dsimp only; split_ifs <;> ring
  holds f := C.holds (f.1 0)
  free f := C.free (f.1 0)
  Measure := C.Measure
  inForce f := C.inForce (f.1 0)
  without f m := ⟨fun n => C.without (f.1 n) m, hP.without _ _ _ f.2⟩
  without_feasible f m hf hm := fun n => C.without_feasible _ _ (hf n) (by
      fin_cases n
      · exact hm
      · exact hP.inForce _ _ _ f.2 hm)
  Office := C.Office
  Act := C.Act
  coercive := C.coercive
  checks f := C.checks (f.1 0)
  needs f := C.needs (f.1 0)
  power f st := C.power (f.1 st.2) st.1
  power_nonneg f st := C.power_nonneg _ _
  power_total f st := C.power_total _ _
  Level := C.Level
  Task := C.Task
  smaller := C.smaller
  scope := C.scope
  affected := C.affected
  able := C.able
  assigned f := C.assigned (f.1 0)
  smaller_scope := C.smaller_scope
  smaller_irrefl := C.smaller_irrefl
  able_scope := C.able_scope

variable {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}

def cst (x : C.Law) : (coin C P hP).Law := ⟨fun _ => x, hP.refl x⟩

@[simp] theorem cst_apply (x : C.Law) (n : Fin 2) : (cst (hP := hP) x).1 n = x := rfl

theorem feasible_cst (hP : SameProv C P) {x : C.Law} (h : x ∈ C.feasible) : cst (hP := hP) x ∈ (coin C P hP).feasible :=
  fun _ => h

theorem sum_states (g : C.State → ℝ) :
    ∑ st ∈ (coin C P hP).states, (coin C P hP).prob st * g st.1 = ∑ s ∈ C.states, C.prob s * g s := by
  show ∑ st ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)), C.prob st.1 / 2 * g st.1 = _
  rw [sum_coin]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem mass_coin : Contract.mass (coin C P hP) = Contract.mass C := by
  have := sum_states (hP := hP) (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  exact this

theorem pBad_coin (b : W.Being) : (coin C P hP).pBad b = C.pBad b := by
  unfold Contract.pBad
  have := sum_states (hP := hP) (fun s => if C.bad s b then (1 : ℝ) else 0)
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

theorem badMinority_coin (h : BadMinority C) : BadMinority (coin C P hP) :=
  ⟨fun b hb => by
    have := h.lt_half b hb
    rw [pBad_coin]
    have e := mass_coin (hP := hP)
    unfold Contract.mass at e
    rw [e]; exact this⟩

theorem value_coin (T : ℕ) (φ : ℝ → ℝ) (f : (coin C P hP).Law) :
    (coin C P hP).value T φ f = (C.value T φ (f.1 0) + C.value T φ (f.1 1)) / 2 := by
  show ∑ st ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)), ∑ b ∈ W.upto T,
    C.prob st.1 / 2 * C.chance b * φ (C.welfare (f.1 st.2) st.1 b) = _
  rw [sum_coin]
  unfold Contract.value
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem value_cst (T : ℕ) (φ : ℝ → ℝ) (x : C.Law) : (coin C P hP).value T φ (cst x) = C.value T φ x := by
  rw [value_coin]; simp only [cst_apply]; ring

theorem prefers_cst_iff {x y : C.Law} : (coin C P hP).Prefers (cst x) (cst y) ↔ C.Prefers x y := by
  unfold Contract.Prefers; simp only [value_cst]

theorem superior_cst_iff {x y : C.Law} : (coin C P hP).Superior (cst x) (cst y) ↔ C.Superior x y := by
  unfold Contract.Superior; rw [prefers_cst_iff]; simp only [value_cst]

theorem superior_of_coord {f g : (coin C P hP).Law} (h0 : C.Superior (g.1 0) (f.1 0)) (h1 : C.Prefers (g.1 1) (f.1 1)) :
    (coin C P hP).Superior g f := by
  obtain ⟨hp0, φ, hφ, hs⟩ := h0
  refine ⟨(hp0.and h1).mono fun T hT ψ hψ => ?_, φ, hφ, (hs.and (h1.apply φ hφ)).mono fun T hT => ?_⟩
  · rw [value_coin, value_coin]; linarith [hT.1 ψ hψ, hT.2 ψ hψ]
  · rw [value_coin, value_coin]; linarith [hT.1, hT.2]

theorem prefers_of_coord {f g : (coin C P hP).Law} (h0 : C.Prefers (g.1 0) (f.1 0)) (h1 : C.Prefers (g.1 1) (f.1 1)) :
    (coin C P hP).Prefers g f :=
  (h0.and h1).mono fun T hT ψ hψ => by rw [value_coin, value_coin]; linarith [hT.1 ψ hψ, hT.2 ψ hψ]

theorem superior_coord {f g : (coin C P hP).Law} (h : ∀ n, C.Superior (g.1 n) (f.1 n)) : (coin C P hP).Superior g f :=
  superior_of_coord (h 0) (h 1).1

theorem not_justified_cst {x : C.Law} (h : ¬ C.Justified x) : ¬ (coin C P hP).Justified (cst x) := fun hj =>
  h ⟨hj.1 0, fun y hy hs => hj.2 (cst y) (feasible_cst hP hy) (superior_cst_iff.2 hs)⟩

theorem paretoBetter_cst {x y : C.Law} (h : C.ParetoBetter x y) : (coin C P hP).ParetoBetter (cst x) (cst y) :=
  ⟨fun st b => h.1 st.1 b, let ⟨s, b, h'⟩ := h.2; ⟨(s, 0), b, h'⟩⟩

def liftP (w : C.State → W.Being → ℝ) : (coin C P hP).State → W.Being → ℝ := fun st b => w st.1 b

theorem valueP_lift (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    Contract.valueP (coin C P hP) T φ (liftP w) = Contract.valueP C T φ w := by
  show ∑ st ∈ C.states ×ˢ (Finset.univ : Finset (Fin 2)), ∑ b ∈ W.upto T,
    C.prob st.1 / 2 * C.chance b * φ (w st.1 b) = _
  rw [sum_coin]
  unfold Contract.valueP
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem prefersP_lift_iff {w w' : C.State → W.Being → ℝ} :
    Contract.PrefersP (coin C P hP) (liftP w) (liftP w') ↔ Contract.PrefersP C w w' := by
  unfold Contract.PrefersP; simp only [valueP_lift]

theorem superiorP_lift_iff {w w' : C.State → W.Being → ℝ} :
    Contract.SuperiorP (coin C P hP) (liftP w) (liftP w') ↔ Contract.SuperiorP C w w' := by
  unfold Contract.SuperiorP; rw [prefersP_lift_iff]; simp only [valueP_lift]

end Coin

section Transfer

open Classical

variable {W : World} {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}

local notation "X" => coin C P hP

theorem spares_cst {l l' : C.Law} {d : C.State → W.Being → ℝ} (h : Contract.Spares C l l' d) :
    Contract.Spares X (cst l) (cst l') (fun st b => d st.1 b) :=
  ⟨fun st b => h.less st.1 b, fun st b => h.nonneg st.1 b, let ⟨s, b, h'⟩ := h.somewhere; ⟨(s, 0), b, h'⟩⟩

theorem total_cst (G : Finset W.Being) (l : C.Law) (st : (X).State) :
    Contract.total X G (cst l) st = Contract.total C G l st.1 := rfl

theorem socialCost_cst {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {x y : ℝ}
    (h : Contract.SocialCost C G l l' κ x y) : Contract.SocialCost X G (cst l) (cst l') (fun st => κ st.1) x y :=
  ⟨fun st => h.total_l st.1, fun st => h.total_l' st.1, fun st b hb => h.out st.1 b hb⟩

theorem waste_cst {G : Finset W.Being} {l l' : C.Law} (h : Contract.Waste C G l l') :
    Contract.Waste X G (cst l) (cst l') :=
  ⟨fun st b hb => h.out st.1 b hb, fun st => h.le st.1, let ⟨s, h'⟩ := h.lt; ⟨(s, 0), h'⟩⟩

theorem tenancy_cst {lA lN : C.Law} {host b : W.Being} (h : Contract.Tenancy C lA lN host b) :
    Contract.Tenancy X (cst lA) (cst lN) host b :=
  ⟨h.ne, fun st => h.hosted_le st.1, let ⟨s, h'⟩ := h.hosted_lt; ⟨(s, 0), h'⟩, fun st => h.host_le st.1,
    fun st c h1 h2 => h.others_le st.1 c h1 h2⟩

theorem continues_cst (h : Contract.Continues C) : Contract.Continues X := h

theorem badTogether_cst {a d : W.Being} (h : Contract.BadTogether C a d) : Contract.BadTogether X a d :=
  fun st => h st.1

theorem unharmed_cst {l l' : C.Law} {b : W.Being} (h : Contract.Unharmed C l l' b) :
    Contract.Unharmed X (cst l) (cst l') b := fun st c hc => h st.1 c hc

theorem alloc_cst {G : Finset W.Being} {l : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
    {v : C.State → ι → ℝ} {go : C.State → ι → Prop} (h : Contract.Alloc C G l I base v go) :
    Contract.Alloc X G (cst l) I (fun st => base st.1) (fun st => v st.1) (fun st => go st.1) :=
  ⟨fun st => h.total_eq st.1⟩

theorem regressive_cst {G : Finset W.Being} {lA lB : C.Law} {m : ℝ} (h : Contract.RegressiveTransfer C G lA lB m) :
    Contract.RegressiveTransfer X G (cst lA) (cst lB) m :=
  ⟨fun st b => h.regressive st.1 b, fun st b hb => h.outside st.1 b hb, fun st => h.zeroSum st.1,
    let ⟨s, b, h'⟩ := h.loses; ⟨(s, 0), b, h'⟩⟩

theorem captured_cst {e : W.Being} {lN lT : C.Law} {nv gv cv : W.Being → ℝ} (h : Contract.Captured C e lN lT nv gv cv) :
    Contract.Captured X e (cst lN) (cst lT) nv gv cv :=
  ⟨fun st b => h.none st.1 b, fun st b hb => h.honest st.1 b hb, fun st b hb => h.captured st.1 b hb⟩

theorem saving_cst {l l' : C.Law} {d : W.Being} {κ : C.State → ℝ} (h : Contract.Saving C l l' d κ) :
    Contract.Saving X (cst l) (cst l') d (fun st => κ st.1) :=
  ⟨fun st => h.gain st.1, fun st b hb => h.others st.1 b hb, fun st => h.nonneg st.1,
    let ⟨s, h'⟩ := h.pos; ⟨(s, 0), h'⟩⟩

theorem costlier_cst {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} (h : Contract.Costlier C G l l' κ) :
    Contract.Costlier X G (cst l) (cst l') (fun st => κ st.1) :=
  ⟨fun st b hb => h.out st.1 b hb, fun st => h.cost st.1, fun st => h.nonneg st.1,
    let ⟨s, h'⟩ := h.pos; ⟨(s, 0), h'⟩⟩

theorem burns_cst {G : Finset W.Being} {lX lE : C.Law} {L : C.State → ℝ} (h : Contract.Burns C G lX lE L) :
    Contract.Burns X G (cst lX) (cst lE) (fun st => L st.1) :=
  ⟨fun st b hb => h.out st.1 b hb, fun st => h.total_eq st.1, fun st => h.cost_nonneg st.1,
    let ⟨s, h'⟩ := h.cost_pos; ⟨(s, 0), h'⟩⟩

theorem operatesAs_cst {l l' : C.Law} (h : Contract.OperatesAs C l l') : Contract.OperatesAs X (cst l) (cst l') :=
  fun st b => h st.1 b

theorem animalConcern_cst {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : HumansOnly.AnimalConcern C lP lN cost concern) :
    HumansOnly.AnimalConcern X (cst lP) (cst lN) (fun st b => cost st.1 b) (fun st b => concern st.1 b) :=
  ⟨fun st b => h.welfare_eq st.1 b⟩

theorem exitCap_cst {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ}
    (h : Contract.ExitCap C lN lE R e base loss) :
    Contract.ExitCap X (cst lN) (cst lE) R e (fun st b => base st.1 b) (fun st b => loss st.1 b) :=
  ⟨fun st r hr => h.stay st.1 r hr, fun st r hr => h.leave st.1 r hr, fun st b hb => h.out st.1 b hb⟩

theorem futureHarm_cst {c v : W.Being} {lA lE : C.Law} (h : Profession.FutureHarm C c v lA lE) :
    Profession.FutureHarm X c v (cst lA) (cst lE) :=
  ⟨fun st => h.client st.1, fun st => h.victim st.1, fun st b h1 h2 => h.rest st.1 b h1 h2,
    let ⟨s, h1, h2⟩ := h.prevents; ⟨(s, 0), h1, h2⟩⟩

theorem ownerLiability_cst {cl : W.Being} {lB lO : C.Law} (h : Profession.OwnerLiability C cl lB lO) :
    Profession.OwnerLiability X cl (cst lB) (cst lO) :=
  ⟨fun st => h.client st.1, fun st b hb => h.rest st.1 b hb, let ⟨s, b, h'⟩ := h.gain; ⟨(s, 0), b, h'⟩⟩

theorem burdens_cst {l l' : C.Law} (h : Remedies.Burdens C l l') : Remedies.Burdens X (cst l) (cst l') :=
  ⟨fun st b => h.no_better st.1 b, let ⟨s, b, h'⟩ := h.some_worse; ⟨(s, 0), b, h'⟩⟩

theorem guardianCheck_cst {k t : W.Being} {lU lC : C.Law} (h : Contract.GuardianCheck C k t lU lC) :
    Contract.GuardianCheck X k t (cst lU) (cst lC) :=
  ⟨fun st => h.ward_le st.1, fun st hb => h.ward_lt st.1 hb, fun st c hc => h.others st.1 c hc⟩

theorem harms_cst {k t : W.Being} {l l' : C.Law} (h : Contract.Harms C k t l l') :
    Contract.Harms X k t (cst l) (cst l') :=
  ⟨fun st => h.le st.1, fun st hb => h.lt_of_bad st.1 hb, fun st c hc => h.others st.1 c hc⟩

theorem abuse_cst {x y : W.Being} {cx cy : ℝ} {lN lP : C.Law} (h : Contract.Abuse C x y cx cy lN lP) :
    Contract.Abuse X x y cx cy (cst lN) (cst lP) :=
  ⟨fun st hb => h.abuser st.1 hb, fun st hb => h.victim st.1 hb, fun st b hb h1 h2 => h.others st.1 b hb h1 h2,
    fun st b hb => h.good st.1 b hb⟩

theorem wrongedOnly_cst {y : W.Being} {L : ℝ} {err : C.State → Prop} [DecidablePred err] {l l' : C.Law}
    (h : Contract.WrongedOnly C y L err l l') :
    Contract.WrongedOnly (C := X) y L (fun st => err st.1) (cst l) (cst l') :=
  ⟨fun st => h.wronged st.1, fun st b hb => h.rest st.1 b hb⟩

theorem regulation_cst {G : Finset W.Being} {lf lr : C.Law} {base : W.Being → ℝ} {m : ℝ} {y : C.State → ℝ}
    (h : Contract.Regulation C G lf lr base m y) : Contract.Regulation X G (cst lf) (cst lr) base m (fun st => y st.1) :=
  ⟨fun st b hb => h.market st.1 b hb, fun st b hb => h.regulated st.1 b hb, fun st b hb => h.outside st.1 b hb⟩

theorem sumP_cst (l : C.Law) (b : W.Being) :
    ∑ st ∈ (X).states, (X).prob st * (X).welfare (cst l) st b = ∑ s ∈ C.states, C.prob s * C.welfare l s b :=
  sum_states (fun s => C.welfare l s b)

theorem sureLoss_cst {lD lP : C.Law} {w V c : W.Being → ℝ} (h : International.SureLoss C lD lP w V c) :
    International.SureLoss X (cst lD) (cst lP) w V c :=
  ⟨fun st b => h.drafted st.1 b, h.V_nonneg, fun st b => h.paid st.1 b, h.cost_le, fun b => by
    rw [sumP_cst]
    have := sum_states (hP := hP) (fun _ => w b - c b)
    rw [this]; exact h.fair b⟩

theorem fair_cst {G : Finset W.Being} {lU lF : C.Law} {v : W.Being → ℝ} (h : Contract.Fair C G lU lF v) :
    Contract.Fair X G (cst lU) (cst lF) v :=
  ⟨fun st b hb => h.sure st.1 b hb, fun b hb => by rw [sumP_cst, mass_coin]; exact h.mean b hb,
    fun st b hb => h.others st.1 b hb⟩

theorem byCapacity_cst {cap : W.Being → ℝ} {w : ℝ → ℝ} (h : ByCapacity C cap w) : ByCapacity X cap w :=
  ⟨h.mono, h.standing_eq⟩

def instCoin (I : Institutions C) (hlift : ∀ x y b z, P x y → P (I.lift x b z) (I.lift y b z))
    (hmove : ∀ x y t j, P x y → P (I.move x t j) (I.move y t j))
    (hfeas : ∀ x y b z, P x y → x ∈ C.feasible → y ∈ C.feasible → I.lift x b z ∈ C.feasible →
      I.lift y b z ∈ C.feasible) : Institutions X where
  lift f b z := ⟨fun n => I.lift (f.1 n) b z, hlift _ _ _ _ f.2⟩
  isLift := ⟨fun f b z => I.isLift.frees (f.1 0) b z, fun f b z c y h => I.isLift.keeps (f.1 0) b z c y h⟩
  exact f b z hx hf := by
    have e := I.exact (f.1 0) b z hx (hf 0)
    exact ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, e.inForce_eq⟩
  feasible_of_exact f b z hf hx l' hl' e := by
    have h0 : I.lift (f.1 0) b z ∈ C.feasible := I.feasible_of_exact (f.1 0) b z (hf 0) hx (l'.1 0) (hl' 0)
      ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, e.inForce_eq⟩
    intro n
    fin_cases n
    · exact h0
    · exact hfeas _ _ _ _ f.2 (hf 0) (hf 1) h0
  competent st b := I.competent st.1 b
  holder := I.holder
  holder_actor := I.holder_actor
  move f t j := ⟨fun n => I.move (f.1 n) t j, hmove _ _ _ _ f.2⟩
  move_assigned f t j := I.move_assigned (f.1 0) t j
  can := I.can
  seat := I.seat
  Ann := I.Ann
  ann f := I.ann (f.1 0)
  owner := I.owner
  owner_member := I.owner_member

theorem controlTogether_coin {I : Institutions C} {hl hm hfs} (h : Corporations.ControlTogether C I.toControl) :
    Corporations.ControlTogether X (instCoin (hP := hP) I hl hm hfs).toControl := fun st b b' hs => h st.1 b b' hs

noncomputable def fundCoin (F : Fund C) : Fund X where
  victims := F.victims
  payers := F.payers
  base f st b := F.base (f.1 st.2) st.1 b
  fromFines f st := F.fromFines (f.1 st.2) st.1
  levy f st b := F.levy (f.1 st.2) st.1 b
  payout f st b := F.payout (f.1 st.2) st.1 b
  fromFines_nonneg f st := F.fromFines_nonneg _ _
  levy_nonneg f st b := F.levy_nonneg _ _ _
  payout_nonneg f st b := F.payout_nonneg _ _ _
  levy_out f st b hb := F.levy_out _ _ _ hb
  payout_out f st b hb := F.payout_out _ _ _ hb
  balance f st := F.balance _ _
  welfare_eq f st b := F.welfare_eq _ _ _

def ncCoin {z : ℝ} (N : Population.NeverCreated C z) : Population.NeverCreated X z where
  created f b := N.created (f.1 0) b ∨ N.created (f.1 1) b
  absent f st b h := N.absent (f.1 st.2) st.1 b (by
    rcases st with ⟨s, n⟩
    fin_cases n
    · exact fun h' => h (Or.inl h')
    · exact fun h' => h (Or.inr h'))

noncomputable def recountCoin {W₂ : World} {C₂ : Contract W₂} {P₂ : C₂.Law → C₂.Law → Prop} {hP₂ : SameProv C₂ P₂}
    (R : Population.Recount C C₂) (hR : ∀ x y, P₂ (R.law x) (R.law y) ↔ P x y) :
    Population.Recount X (coin C₂ P₂ hP₂) where
  law := (Equiv.piCongrRight fun _ => R.law).subtypeEquiv fun f => (hR (f 0) (f 1)).symm
  feasible_iff f := by
    show (∀ n, R.law (f.1 n) ∈ C₂.feasible) ↔ _
    simp only [R.feasible_iff]; rfl
  state := Equiv.prodCongr R.state (Equiv.refl _)
  prob_eq st := by show C₂.prob (R.state st.1) / 2 = C.prob st.1 / 2; rw [R.prob_eq]
  lin := R.lin
  standing_eq := R.standing_eq
  horizon := R.horizon
  gen₁ := R.gen₁
  gen₂ := R.gen₂
  u f st L := R.u (f.1 st.2) st.1 L
  uniform₁ f st b := R.uniform₁ _ _ _
  uniform₂ f st b := R.uniform₂ _ _ _

theorem withinReach_cst {s : C.State} {b : W.Being} {x : ℝ} (h : Contract.WithinReach C s b x) (n : Fin 2) :
    Contract.WithinReach X (s, n) b x :=
  ⟨let ⟨l, hl, h'⟩ := h.1; ⟨cst l, feasible_cst hP hl, h'⟩, let ⟨l, hl, h'⟩ := h.2; ⟨cst l, feasible_cst hP hl, h'⟩⟩

theorem withinReach_coord {st : (X).State} {b : W.Being} {x : ℝ} (h : Contract.WithinReach X st b x) :
    Contract.WithinReach C st.1 b x :=
  ⟨let ⟨f, hf, h'⟩ := h.1; ⟨f.1 st.2, hf _, h'⟩, let ⟨f, hf, h'⟩ := h.2; ⟨f.1 st.2, hf _, h'⟩⟩

theorem noFree_coin {G : Finset W.Being} (h : JointWitness.NoFreeTransfers C G) : JointWitness.NoFreeTransfers X G := by
  obtain ⟨l', hl', τ, hbal, hreach, hno⟩ := h
  refine ⟨cst l', feasible_cst hP hl', fun st b => τ st.1 b, fun st => hbal st.1,
    fun st b hb => withinReach_cst (hreach st.1 b hb) st.2, ?_⟩
  rintro ⟨f, hf, hw⟩
  exact hno ⟨f.1 0, hf 0, fun s b => hw (s, 0) b⟩

theorem transfers_of_coin {G : Finset W.Being} (h : Contract.Transfers X G) : Contract.Transfers C G := by
  intro l' hl' τ hτ
  obtain ⟨f, hf, hw⟩ := h (cst l') (feasible_cst hP hl') (fun st b => τ st.1 b) (fun st => hτ st.1)
  exact ⟨f.1 0, hf 0, fun s b => hw (s, 0) b⟩

theorem withTransfers_cst {G : Finset W.Being} {l'' l' : C.Law} {τ : C.State → W.Being → ℝ}
    (h : Contract.WithTransfers C G l'' l' τ) : Contract.WithTransfers X G (cst l'') (cst l') (fun st b => τ st.1 b) :=
  fun st b => h st.1 b

theorem paid_cst (G : Finset W.Being) (τ : C.State → W.Being → ℝ) (st : (X).State) :
    Contract.paid X G (fun st b => τ st.1 b) st = Contract.paid C G τ st.1 := rfl

theorem received_cst (G : Finset W.Being) (τ : C.State → W.Being → ℝ) (st : (X).State) :
    Contract.received X G (fun st b => τ st.1 b) st = Contract.received C G τ st.1 := rfl

theorem not_protectsEnvForGood_cst {l : C.Law} (h : ¬ C.ProtectsEnvForGood l) : ¬ (X).ProtectsEnvForGood (cst l) := by
  intro hX
  apply h
  rintro ⟨δ, hδ, hall⟩
  exact hX ⟨δ, hδ, fun st => hall st.1⟩

theorem oneEarthGen_coin (h : Environment.OneEarthGen C) : Environment.OneEarthGen X :=
  ⟨h.on_earth, h.gen_surjective, h.weight_eq, let ⟨s⟩ := h.nonempty; ⟨(s, 0)⟩⟩

theorem presentEnv_coin {e0 : ℝ} (h : PresentEnv C e0) : PresentEnv X e0 := ⟨fun f st => h.present _ _⟩

theorem mattersEnough_coin {ê t a c ρ : ℝ} (h : Environment.MattersEnough C ê t a c ρ) :
    Environment.MattersEnough X ê t a c ρ :=
  ⟨⟨h.tangents.a_nonneg, h.tangents.good_le, h.tangents.regen_le⟩, h.margin⟩

theorem floor_cst {t : ℝ} {l : C.Law} (h : C.Floor t l) : (X).Floor t (cst l) := fun st b => h st.1 b

theorem justified_ofContract_cst {h : W.Being} (hh : W.kind h = .human) {l : (X).Law} (hj : (X).Justified l) :
    (OpenVeil.ofContract X hh).Justified l :=
  (OpenVeil.justified_ofContract X hh l).2 hj

set_option maxHeartbeats 1000000 in

theorem mem_paternalism_of_cst {I : Institutions C} {hl hm hfs} {x : C.Law}
    (h : cst x ∈ Contract.PaternalismRules X (instCoin (hP := hP) I hl hm hfs).toLiberties (fun _ _ _ => False)
      (fun _ _ _ => False)) :
    x ∈ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) := by
  refine ⟨fun b y hnf hfeas hpref => h.1 b y hnf (fun _ => hfeas) ?_, fun _ _ _ hb => hb.elim⟩
  have e1 : Contract.judged X (instCoin (hP := hP) I hl hm hfs).competent (cst x)
      ((instCoin (hP := hP) I hl hm hfs).lift (cst x) b y) b =
      liftP (hP := hP) (Contract.judged C I.competent x (I.lift x b y) b) := by
    funext st c
    rfl
  have e2 : (X).welfare (cst x) = liftP (hP := hP) (C.welfare x) := rfl
  rw [e1, e2]
  exact prefersP_lift_iff.2 hpref

end Transfer

section APG

open Classical APCommonFactor HybridRisk APBridgeII

variable {W : World} {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}

local notation "X" => coin C P hP

theorem kG_coin (hsep : APGRows.Sep C) {b : W.Being} {st st' : (X).State} (h : kG X b st' = kG X b st) :
    st'.1 = st.1 := by
  refine hsep _ _ fun a => ?_
  have := congrFun h a
  simp only [kG, decide_eq_decide] at this
  exact this

theorem not_sep_coin (s : C.State) : ¬ APGRows.Sep X := fun h => by
  have := h (s, 0) (s, 1) fun a => Iff.rfl
  exact absurd (congrArg Prod.snd this) (by simp)

theorem posF_mono {D : Contract W} {K : Type*} {cap : W.Being → Prop} {κ : W.Being → D.State → K} {φ : ℝ → ℝ}
    (hφ : Chooser φ) {w w' : D.State → W.Being → ℝ} {b : W.Being} (h : ∀ s, w' s b ≤ w s b) :
    posF D cap κ φ w' b ≤ posF D cap κ φ w b := by
  unfold posF
  split_ifs
  · exact Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (cmean_le h s)) (D.prob_pos s).le
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s)) (D.prob_pos s).le

theorem not_superiorFL_of_le {D : Contract W} {K : Type*} {cap : W.Being → Prop} {κ : W.Being → D.State → K}
    {l l' : D.Law} (h : ∀ s b, D.welfare l' s b ≤ D.welfare l s b) : ¬ SuperiorFL D cap κ l' l := by
  rintro ⟨-, φ, hφ, hlt⟩
  obtain ⟨T, hT⟩ := hlt.exists
  refine absurd hT (not_lt.2 ?_)
  unfold valueF
  exact Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (posF_mono hφ fun s => h s b) (D.chance_pos b).le

theorem not_superiorFL_of_floor (hsep : APGRows.Sep C) (cap : W.Being → Prop) {l l' : (X).Law} {t : ℝ}
    (hfl : ∀ st b, t ≤ (X).welfare l st b) (hlow : ∃ s b, ∀ n, (X).welfare l' (s, n) b < t) :
    ¬ SuperiorFL X cap (kG X) l' l := by
  rintro ⟨hpref, -⟩
  obtain ⟨s₀, b₀, hb₀⟩ := hlow
  obtain ⟨T, hT⟩ := ((hpref).and (Filter.eventually_ge_atTop (W.gen b₀))).exists
  have key := hT.1 (fun x => min x t) (chooser_min t)
  refine absurd key (not_le.2 ?_)
  have hconst : ∀ st b, t ≤ cmean X (kG X) ((X).welfare l) st b := fun st b => by
    have e : cmean X (kG X) (fun _ _ => t) st b = t := cmean_of_const_on fun _ _ => rfl
    rw [← e]; exact cmean_le (fun s => hfl s b) st
  have hstar : ∀ b, posF X cap (kG X) (fun x => min x t) ((X).welfare l) b =
      ∑ st ∈ (X).states, (X).prob st * t := fun b => by
    unfold posF
    split_ifs
    · exact Finset.sum_congr rfl fun st _ => congrArg ((X).prob st * ·) (min_eq_right (hconst st b))
    · exact Finset.sum_congr rfl fun st _ => congrArg ((X).prob st * ·) (min_eq_right (hfl st b))
  have hle : ∀ b, posF X cap (kG X) (fun x => min x t) ((X).welfare l') b ≤
      ∑ st ∈ (X).states, (X).prob st * t := fun b => by
    unfold posF
    split_ifs
    · exact Finset.sum_le_sum fun st _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((X).prob_pos st).le
    · exact Finset.sum_le_sum fun st _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((X).prob_pos st).le

  set st₀ : (X).State := (s₀, 0) with hst₀
  have hc : cmean X (kG X) ((X).welfare l') st₀ b₀ < t := by
    set m := max ((X).welfare l' (s₀, 0) b₀) ((X).welfare l' (s₀, 1) b₀) with hm
    have hmt : m < t := max_lt (hb₀ 0) (hb₀ 1)
    let v : (X).State → W.Being → ℝ := fun st b => if st.1 = s₀ then m else (X).welfare l' st b
    have hv : ∀ st, (X).welfare l' st b₀ ≤ v st b₀ := fun st => by
      show _ ≤ if st.1 = s₀ then m else _
      split_ifs with h
      · obtain ⟨s, n⟩ := st
        simp only at h
        subst h
        fin_cases n
        · exact le_max_left _ _
        · exact le_max_right _ _
      · exact le_rfl
    have hv0 : cmean X (kG X) v st₀ b₀ = m := by
      refine (cmean_of_const_on (κ := kG X) (w := v) (b := b₀) (s := st₀) fun st' h => ?_).trans ?_
      · have := kG_coin hsep h
        show (if st'.1 = s₀ then m else _) = (if st₀.1 = s₀ then m else _)
        rw [if_pos this, if_pos rfl]
      · show (if st₀.1 = s₀ then m else _) = m
        rw [if_pos rfl]
    have := cmean_le (κ := kG X) hv st₀
    linarith
  have hstrict : posF X cap (kG X) (fun x => min x t) ((X).welfare l') b₀ <
      ∑ st ∈ (X).states, (X).prob st * t := by
    unfold posF
    split_ifs
    · refine Finset.sum_lt_sum (fun st _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((X).prob_pos st).le)
        ⟨st₀, (X).mem_states _, mul_lt_mul_of_pos_left ?_ ((X).prob_pos _)⟩
      exact (min_le_left _ _).trans_lt hc
    · refine Finset.sum_lt_sum (fun st _ => mul_le_mul_of_nonneg_left (min_le_right _ _) ((X).prob_pos st).le)
        ⟨st₀, (X).mem_states _, mul_lt_mul_of_pos_left ?_ ((X).prob_pos _)⟩
      exact (min_le_left _ _).trans_lt (hb₀ 0)
  unfold valueF
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (by rw [hstar]; exact hle b) ((X).chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT.2, mul_lt_mul_of_pos_left (by rw [hstar]; exact hstrict) ((X).chance_pos b₀)⟩

end APG

section Model

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open JointWitness (JL wJ)
open HumansOnly (AnimalConcern)
open APCommonFactor (ConductOnly kG JustifiedF)
open JointAllII (InD envMax lFree envS_le_envMax welS_le_envMax ReachK reachK_self LawT baseT mapT baseT_mapT
  welT sufT envT useT welT_le_envMax sufT_nonneg useT_nonneg envT_nonneg envT_step DSet welS_D_eq KeepsD keepsD_of
  keepsD_right keepsD_measure keepsD_check keepsD_level keepsD_liberty welT_mapT DB inD_linS welS_le_star_D eq_of_DB
  sum_gen pAdd linS_ind)

variable {lam : ℝ}

def PB (x y : LawT) : Prop := baseT x = baseT y

theorem sameProvL (lam : ℝ) (F : Frame) : SameProv (contractL lam F) PB where
  refl _ := rfl
  inForce x y m h hm := by
    show (baseT y).measure = true
    rw [← (h : baseT x = baseT y)]; exact hm
  without x y m h := by
    show baseT (mapT _ x) = baseT (mapT _ y)
    rw [baseT_mapT, baseT_mapT, (h : baseT x = baseT y)]

noncomputable abbrev CX (lam : ℝ) : Contract socWorldM := coin (CLM lam) PB (sameProvL lam F₃)

noncomputable abbrev CX' (lam : ℝ) : Contract recWorld := coin (CL' lam) PB (sameProvL lam F₂)

noncomputable abbrev cX (lam : ℝ) (x : LawT) : (CX lam).Law := cst (hP := sameProvL lam F₃) x

theorem welX (f : (CX lam).Law) (st : (CX lam).State) (b : ℕ × Fin 3) :
    (CX lam).welfare f st b = (CL lam).welfare (f.1 st.2) st.1 b := rfl

theorem baseX (f : (CX lam).Law) (n : Fin 2) : baseT (f.1 n) = baseT (f.1 0) := by
  fin_cases n
  · rfl
  · exact (f.2 : baseT (f.1 0) = baseT (f.1 1)).symm

theorem feasX {f : (CX lam).Law} (hf : f ∈ (CX lam).feasible) (n : Fin 2) : FeasL lam (f.1 n) := hf n

theorem welX_out {b : ℕ × Fin 3} (hb : ¬ DB b) (f : (CX lam).Law) (st : (CX lam).State) :
    (CX lam).welfare f st b = C₁.welfare (baseT (f.1 0)) st.1 b := by
  rw [welX, welfare_out hb, baseX]

theorem star_feasX : cX lam (.inl lStar) ∈ (CX lam).feasible := feasible_cst _ star_feasibleT

theorem floor_starX : (CX lam).Floor 2 (cX lam (.inl lStar)) := floor_cst (floor_starT (lam := lam))

theorem dom_star (f : (CX lam).Law) (hf : f ∈ (CX lam).feasible) :
    (∀ st b, (CX lam).welfare f st b ≤ (CX lam).welfare (cX lam (.inl lStar)) st b) ∨
      ∃ b, ∀ n : Fin 2, (CX lam).welfare f ((0 : Fin 3), n) b < 2 := by
  by_cases hc : (baseT (f.1 0)).check = true
  · by_cases ha : (baseT (f.1 0)).animal = 0
    · refine Or.inr ⟨(0, 0), fun n => (welX_out (by simp [DB]) f _).trans_lt ?_⟩
      show welS (baseT (f.1 0)) 0 (linS (0, 0)) < 2
      simpa [linS] using below_of_noProtection ha 0
    · refine Or.inl fun st b => ?_
      by_cases hDB : DB b
      · exact le_star_D (feasX hf st.2) st.1 hDB
      · refine (welX_out hDB f st).trans_le ?_
        exact le_star hc ha st.1 (linS b)
  · refine Or.inr ⟨(1, 0), fun n => (welX_out (by simp [DB]) f _).trans_lt ?_⟩
    show welS (baseT (f.1 0)) 0 (linS (1, 0)) < 2
    simpa [linS] using below_of_noCheck (Bool.eq_false_iff.2 hc)

theorem justifiedX : (CX lam).Justified (cX lam (.inl lStar)) := by
  refine ⟨star_feasX, fun f hf => ?_⟩
  rcases dom_star f hf with h | ⟨b, h⟩
  · exact Contract.not_superior_of_le h
  · exact Contract.not_superior_of_floor floor_starX ⟨((0 : Fin 3), 0), b, h 0⟩

open APCommonFactor in

theorem justifiedFX (cap : socWorldM.Being → Prop) :
    JustifiedF (CX lam) cap (kG (CX lam)) (cX lam (.inl lStar)) := by
  refine ⟨star_feasX, fun f hf => ?_⟩
  rcases dom_star f hf with h | ⟨b, h⟩
  · exact not_superiorFL_of_le h
  · exact not_superiorFL_of_floor (hP := sameProvL lam F₃) sepM cap floor_starX ⟨0, b, h⟩

theorem wastefulDB (hlam : 1 ≤ lam) {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) {x : LawT} (hx : FeasL lam x)
    {τ : Fin 3 → ℕ × Fin 3 → ℝ} (hτ : ∀ s, lam * Contract.received (CL lam) G τ s ≤ Contract.paid (CL lam) G τ s)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach (CL lam) s b ((CL lam).welfare x s b + τ s b)) :
    ∃ y, FeasL lam y ∧ baseT y = baseT x ∧ Contract.WithTransfers (CL lam) G y x τ := by
  have hfeas := feasL_pAdd hlam hG hx (τ := τ) (fun s => by rw [sum_phiL]; linarith [hτ s]) hreach
  refine ⟨.inr (baseT x, pAdd x G τ), hfeas, rfl, fun s b => ?_⟩
  by_cases hb : DB b
  · obtain ⟨n, i⟩ := b
    obtain ⟨hi, h2, h9⟩ := hb
    simp only at hi h2 h9
    subst hi
    show welT (.inr (baseT x, pAdd x G τ)) s (linS (n, 0)) = welT x s (linS (n, 0)) + _
    rw [linS_ind, welT_inr_D hfeas s n ⟨rfl, h2, h9⟩]
    unfold pAdd
    by_cases hg : (n, (0 : Fin 3)) ∈ G <;> simp [hg]
  · have hg : b ∉ G := fun h => hb (hG b h)
    rw [if_neg hg, add_zero, welfare_out hb, welfare_out hb]
    rfl

theorem wastefulX (hlam : 1 ≤ lam) {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) :
    Contract.WastefulTransfers (CX lam) G lam := by
  intro f hf τ hτ hreach
  have key : ∀ n : Fin 2, ∃ y, FeasL lam y ∧ baseT y = baseT (f.1 n) ∧
      Contract.WithTransfers (CL lam) G y (f.1 n) (fun s b => τ (s, n) b) := fun n =>
    wastefulDB hlam hG (hf n) (fun s => hτ (s, n)) (fun s b hb => withinReach_coord (C := CLM lam) (P := PB) (hP := sameProvL lam F₃) (hreach (s, n) b hb))
  choose y hy using key
  refine ⟨⟨y, ?_⟩, fun n => (hy n).1, fun st b => (hy st.2).2.2 st.1 b⟩
  show baseT (y 0) = baseT (y 1)
  rw [(hy 0).2.1, (hy 1).2.1]
  exact f.2

theorem coinLaw_exists (hlam : 1 ≤ lam) : ∃ y, FeasL lam y ∧ baseT y = baseT (.inl lDeplete) ∧
    Contract.WithTransfers (CL lam) G34 y (.inl lDeplete) (τc lam) := by
  have hl0 : 0 < lam := by linarith
  refine wastefulDB hlam G34_D (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar])
    (fun s => (paid_τc hl0 s).ge) (fun s b hb => ?_)
  obtain ⟨y, hy, hw⟩ := transfer_realisedL (lam := lam) hlam
  have e : (CL lam).welfare y s b = (CL lam).welfare (.inl lDeplete) s b + τc lam s b := by rw [hw s b, if_pos hb]
  exact ⟨⟨y, hy, e.le⟩, ⟨y, hy, e.ge⟩⟩

theorem ni_nontrivialX (hlam : 1 < lam) :
    ∃ f ∈ (CX lam).feasible, ¬ ConductOnly (CX lam) ((CX lam).welfare f) (3, 0) := by
  obtain ⟨y, hy, hb, hw⟩ := coinLaw_exists (lam := lam) hlam.le
  refine ⟨⟨![.inl lDeplete, y], hb.symm⟩, fun n => ?_, fun h => ?_⟩
  · fin_cases n
    · show FeasL lam (.inl lDeplete); simp [FeasL, lDeplete, lStar]
    · exact hy
  · have e := h ((0 : Fin 3), 0) ((0 : Fin 3), 1) fun a => Iff.rfl
    have e2 : (CL lam).welfare y 0 (3, 0) = (CL lam).welfare (.inl lDeplete) 0 (3, 0) + τc lam 0 (3, 0) := by
      rw [hw 0 (3, 0), if_pos (by simp [G34])]
    have e' : (CL lam).welfare (.inl lDeplete) 0 (3, 0) = (CL lam).welfare y 0 (3, 0) := e
    rw [e2] at e'
    exact τc_ne (lam := lam) (by linarith) (by linarith)

theorem ni_X (hlam : 1 < lam) :
    (∀ st a, (CX lam).bad st a ↔ (CLM lam).bad st.1 a) ∧ (∀ st, (CX lam).prob st = (CLM lam).prob st.1 / 2) ∧
    ¬ APGRows.Sep (CX lam) ∧ (∃ f ∈ (CX lam).feasible, ¬ ConductOnly (CX lam) ((CX lam).welfare f) (3, 0)) ∧
    ∀ x b, ConductOnly (CX lam) ((CX lam).welfare (cX lam x)) b := by
  refine ⟨fun _ _ => Iff.rfl, fun _ => rfl, not_sep_coin (0 : Fin 3), ni_nontrivialX hlam, fun x b st st' h => ?_⟩
  have := kG_coin (hP := sameProvL lam F₃) sepM (b := b) (st := st) (st' := st')
    (funext fun a => by simp only [kG, decide_eq_decide]; exact (h a).symm)
  show (CL lam).welfare x st.1 b = (CL lam).welfare x st'.1 b
  rw [this]

theorem pb_mapT (g : LawS → LawS) (x y : LawT) (h : PB x y) : PB (mapT g x) (mapT g y) := by
  show baseT (mapT g x) = baseT (mapT g y)
  rw [baseT_mapT, baseT_mapT, (h : baseT x = baseT y)]

def mapX (g : LawS → LawS) (f : (CX lam).Law) : (CX lam).Law := ⟨fun n => mapT g (f.1 n), pb_mapT g _ _ f.2⟩

noncomputable def instX (lam : ℝ) : Institutions (CX lam) :=
  instCoin (hP := sameProvL lam F₃) (instM lam) (fun x y _ _ h => pb_mapT _ x y h) (fun x y _ _ h => pb_mapT _ x y h)
    fun _ _ _ _ _ _ hy _ => FeasL.mapT (keepsD_liberty true) hy

theorem feasX_cst {x : LawT} (h : FeasL lam x) : cX lam x ∈ (CX lam).feasible := fun _ => h

theorem nonRivalX (r : Unit) : EqualRights.NonRival (CX lam) r := ⟨fun f hf b _ hn => by
  have hn' : ¬ ((baseT (f.1 0)).right = true ∨ linS b ≠ (0, false)) := hn
  have hr : (baseT (f.1 0)).right = false := by
    cases h : (baseT (f.1 0)).right
    · rfl
    · exact absurd (Or.inl h) hn'
  have hb : b = (0, 0) := (linS_eq_ind b 0).1 (by by_contra h; exact hn' (Or.inr h))
  subst hb
  have hrn : ∀ n, (baseT (f.1 n)).right = false := fun n => by rw [baseX]; exact hr
  refine ⟨mapX (fun l => {l with right := true}) f, fun n => FeasL.mapT (keepsD_right true) (hf n),
    fun st c hc => ?_, fun st => ?_, ((0 : Fin 3), 0), ?_⟩
  · show (CL lam).welfare (f.1 st.2) st.1 c ≤ (CL lam).welfare (mapT _ (f.1 st.2)) st.1 c
    rw [welfareT_right (hrn st.2), if_neg hc, add_zero]
  · show (CL lam).welfare (f.1 st.2) st.1 (0, 0) ≤ (CL lam).welfare (mapT _ (f.1 st.2)) st.1 (0, 0)
    rw [welfareT_right (hrn st.2), if_pos rfl]; linarith
  · show (CL lam).welfare (f.1 0) 0 (0, 0) < (CL lam).welfare (mapT _ (f.1 0)) 0 (0, 0)
    rw [welfareT_right (hrn 0), if_pos rfl]; linarith⟩

theorem measuresMatterX : Proportionality.MeasuresMatter (CX lam) :=
  ⟨fun f m hm hidle => (measuresMatterT (lam := lam)).not_idle (f.1 0) m hm fun s b => hidle (s, 0) b⟩

noncomputable def remedyX (f : (CX lam).Law) (hl : (baseT (f.1 0)).check = false) :
    Checks.Remedy (CX lam) (instX lam).holder f (mapX (fun l => {l with check := true}) f) where
  acting := (0 : Fin 2)
  checking := (1 : Fin 2)
  distinct := by show (1 : Fin 2) ≠ 0; decide
  affected := {(1, 0), (1, 1), (1, 2)}
  harm b := if b = (1, 0) then 8 else 0
  cost _ b := if b.1 = 1 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg _ b := by split_ifs <;> norm_num
  harm_out b hb := (remedyT lam (f.1 0) hl).harm_out b hb
  cost_out _ b hb := (remedyT lam (f.1 0) hl).cost_out 0 b hb
  welfare_eq st b := by
    have hn : (baseT (f.1 st.2)).check = false := by rw [baseX]; exact hl
    exact (remM (remedyT lam (f.1 st.2) hn)).welfare_eq st.1 b

theorem preventedX (f : (CX lam).Law) (hl : (baseT (f.1 0)).check = false) (st : (CX lam).State)
    (b : ℕ × Fin 3) : (remedyX f hl).prevented st b = (remedyT lam (f.1 0) hl).prevented st.1 b := by
  have e : ∀ o : Fin 2, (CX lam).bad st ((instX lam).holder o) ↔ (CL lam).bad st.1 ((instT lam).holder o) :=
    fun o => by
      show (CLM lam).bad st.1 ((instM lam).holder o) ↔ _
      simp only [badM_iff, badT_iff, holderT_def, holderM_def, true_and]
  have ea : (remedyX f hl).acting = (remedyT lam (f.1 0) hl).acting := rfl
  have ec : (remedyX f hl).checking = (remedyT lam (f.1 0) hl).checking := rfl
  have eh : (remedyX f hl).harm = (remedyT lam (f.1 0) hl).harm := rfl
  unfold Checks.Remedy.prevented
  rw [ea, ec, eh]
  by_cases ha : (CL lam).bad st.1 ((instT lam).holder (remedyT lam (f.1 0) hl).acting) <;>
    by_cases hc : (CL lam).bad st.1 ((instT lam).holder (remedyT lam (f.1 0) hl).checking) <;> simp [ha, hc, e]

theorem sum2_coin {W : World} {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}
    (A : Finset W.Being) (g : C.State → W.Being → ℝ) :
    ∑ st ∈ (coin C P hP).states, ∑ b ∈ A, (coin C P hP).prob st * (coin C P hP).chance b * g st.1 b =
      ∑ s ∈ C.states, ∑ b ∈ A, C.prob s * C.chance b * g s b := by
  have := sum_states (hP := hP) (fun s => ∑ b ∈ A, C.chance b * g s b)
  simp only [Finset.mul_sum, mul_assoc] at this ⊢
  exact this

theorem worthX (f : (CX lam).Law) (hl : (baseT (f.1 0)).check = false) : (remedyX f hl).Worth := by
  have hg : (remedyX f hl).gain = (remedyT lam (f.1 0) hl).gain := by
    unfold Checks.Remedy.gain
    simp only [preventedX]
    exact sum2_coin (hP := sameProvL lam F₃) _ (fun s b => (remedyT lam (f.1 0) hl).prevented s b)
  have hb : (remedyX f hl).burden = (remedyT lam (f.1 0) hl).burden := by
    unfold Checks.Remedy.burden
    exact sum2_coin (hP := sameProvL lam F₃) _ (fun s b => (remedyT lam (f.1 0) hl).cost s b)
  unfold Checks.Remedy.Worth
  rw [hg, hb]
  exact worthT (f.1 0) hl

theorem progressiveX (f : (CX lam).Law) (hl : (baseT (f.1 0)).check = false) : (remedyX f hl).Progressive := by
  intro st b st' b' hp hc
  have hb' : b'.1 = 1 := by
    by_contra h
    have : (remedyX f hl).cost st' b' = 0 := by simp [remedyX, h]
    linarith
  have hsb : st.1 = 0 ∧ b = (1, 0) := by
    rw [preventedX, preventedT_eq] at hp
    by_contra h
    rw [if_neg h] at hp
    exact lt_irrefl _ hp
  have hP := progressive (baseT (f.1 0)) hl st.1 b st'.1 b'
    (by rw [prevented_eq]; rw [preventedX, preventedT_eq] at hp; exact hp)
    (by show (0 : ℝ) < if b'.1 = 1 then 1 else 0; rw [if_pos hb']; norm_num)
  have nb : ¬ DB b := by rw [hsb.2]; simp [DB]
  have nb' : ¬ DB b' := fun h => by have := h.2.1; omega
  have e1 : (CX lam).welfare f st b = C₁.welfare (baseT (f.1 0)) st.1 b := welX_out nb f st
  have e2 : (CX lam).welfare f st' b' = C₁.welfare (baseT (f.1 0)) st'.1 b' := welX_out nb' f st'
  have e3 : (CX lam).welfare (mapX (fun l => {l with check := true}) f) st' b' =
      C₁.welfare {baseT (f.1 0) with check := true} st'.1 b' := by
    rw [welX_out nb']
    show C₁.welfare (baseT (mapT _ (f.1 0))) _ _ = _
    rw [baseT_mapT]
  have p1 : (remedyX f hl).prevented st b = (remedyS (baseT (f.1 0)) hl).prevented st.1 b := by
    rw [preventedX, preventedT_eq, prevented_eq]
  have p2 : (remedyX f hl).prevented st' b' = (remedyS (baseT (f.1 0)) hl).prevented st'.1 b' := by
    rw [preventedX, preventedT_eq, prevented_eq]
  rw [e1, e2, e3, p1, p2]
  exact hP

theorem checkPremiseX : Checks.CheckPremiseC (CX lam) (instX lam).holder (instX lam).toControl where
  holder_actor _ := trivial
  office f hf o hn := by
    change Fin 2 at o
    fin_cases o
    · have hl : (baseT (f.1 0)).check = false := by
        cases h : (baseT (f.1 0)).check
        · rfl
        · exact absurd ⟨(1 : Fin 2), not_sameT_10 (lam := lam), Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨mapX _ f, fun n => FeasL.mapT (keepsD_check true) (hf n), remedyX f hl, rfl,
        Or.inl ⟨rfl, rfl, by simp [mapX]⟩, worthX f hl, progressiveX f hl⟩
    · exact absurd ⟨(0 : Fin 2), not_sameT_01 (lam := lam), Or.inr ⟨rfl, rfl⟩⟩ hn
  act f hf a _ hn := by
    have hl : (baseT (f.1 0)).check = false := by
      cases h : (baseT (f.1 0)).check
      · rfl
      · refine absurd ⟨(0 : Fin 2), (1 : Fin 2), not_sameT_01 (lam := lam), ?_, ?_⟩ hn
        · show (0 : Fin 2) ∈ (if (baseT (f.1 0)).check = true then (Set.univ : Set (Fin 2)) else {0})
          simp [h]
        · show (1 : Fin 2) ∈ (if (baseT (f.1 0)).check = true then (Set.univ : Set (Fin 2)) else {0})
          simp [h]
    refine ⟨mapX _ f, fun n => FeasL.mapT (keepsD_check true) (hf n), remedyX f hl, ?_, ?_, worthX f hl,
      progressiveX f hl⟩
    · show (0 : Fin 2) ∈ (if (baseT (mapT (fun l => {l with check := true}) (f.1 0))).check = true then
        (Set.univ : Set (Fin 2)) else {0})
      simp
    · show (1 : Fin 2) ∈ (if (baseT (mapT (fun l => {l with check := true}) (f.1 0))).check = true then
        (Set.univ : Set (Fin 2)) else {0})
      simp

theorem assignedX (f : (CX lam).Law) (n : Fin 2) (t : Unit) :
    (CL lam).assigned (f.1 n) t = (CL lam).assigned (f.1 0) t := by
  show (baseT _).level = (baseT _).level
  rw [baseX]

theorem reassignX : Subsidiarity.Reassign (CX lam) (instX lam).move (instX lam).can where
  feasible _ hf _ j _ := fun n => FeasL.mapT (keepsD_level j) (hf n)
  assigned f t j := (reassignT (lam := lam)).assigned (f.1 0) t j
  self f t st b := by
    show (CL lam).welfare ((instT lam).move (f.1 st.2) t ((CL lam).assigned (f.1 0) t)) st.1 b =
      (CL lam).welfare (f.1 st.2) st.1 b
    rw [← assignedX f st.2 t]
    exact (reassignT (lam := lam)).self (f.1 st.2) t st.1 b
  twice f t j k st b := (reassignT (lam := lam)).twice (f.1 st.2) t j k st.1 b

theorem level_superiorX (f : (CX lam).Law) (t : Unit) :
    (CX lam).Superior ((instX lam).move f t (0 : Fin 2)) ((instX lam).move f t (1 : Fin 2)) :=
  superior_coord fun n => by exact Contract.superior_of_paretoBetter (level_paretoBetterT (lam := lam) (f.1 n) t)

theorem capableX_all (j : Fin 2) (t : Unit) : Contract.Capable (CX lam) (instX lam).move (instX lam).can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun f _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (j := j) (k := k) hjk
  exact Contract.prefers_of_le (fun st c => (level_paretoBetterT (lam := lam) (f.1 st.2) t).1 st.1 c)

theorem premisesX : Derived.PremisesV3 (CX lam) (instX lam) (cX lam (.inl lStar)) where
  equal_rights := ⟨fun r => Or.inl (nonRivalX r)⟩
  measures_matter := measuresMatterX
  checks := checkPremiseX
  reassign := reassignX
  devolution := ⟨fun f _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (j := j) (k := k) hjk
    exact (level_superiorX f t).2⟩
  unable := ⟨fun _ _ t hn => absurd (capableX_all _ t) hn⟩
  triage := Joint.triageAt_of_no_suffering (C := CX lam) fun st b => sufferingT_star (lam := lam) st.1 b
  sovereign := ⟨fun f b _ st _ _ _ _ => le_libertyT (lam := lam) (f.1 st.2) st.1 b⟩
  one_earth := oneEarthGen_coin (C := CLM lam) ⟨(oneEarthGenT (lam := lam)).1, (oneEarthGenT (lam := lam)).2,
    (oneEarthGenT (lam := lam)).3, (oneEarthGenT (lam := lam)).4⟩
  environment := ⟨2, 2, 0, 1, 0, presentEnv_coin (C := CLM lam) ⟨(presentEnvT (lam := lam)).1⟩,
    mattersEnough_coin (C := CLM lam) ⟨⟨(mattersEnoughT (lam := lam)).tangents.a_nonneg,
      (mattersEnoughT (lam := lam)).tangents.good_le, (mattersEnoughT (lam := lam)).tangents.regen_le⟩,
      (mattersEnoughT (lam := lam)).margin⟩, cX lam (.inl lStar), star_feasX, floor_starX⟩

def permitsX (f : (CX lam).Law) : Prop := permitsT (f.1 0)
def killsX (f : (CX lam).Law) : Prop := killsT (f.1 0)
def bansUseX (f : (CX lam).Law) : Prop := bansUseT (f.1 0)

noncomputable abbrev rulesX (lam : ℝ) : List (Set (CX lam).Law) :=
  (CX lam).TRulesV5 (instX lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsX killsX

theorem starX_free : ∀ b y, (CX lam).free (cX lam (.inl lStar)) b y := fun _ _ => Or.inl rfl

theorem star_meets_rulesX : ∀ R ∈ rulesX lam, cX lam (.inl lStar) ∈ R := by
  intro R hR
  simp only [rulesX, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free (instX lam).toLiberties starX_free
  · show ¬ permitsT (.inl lStar)
    simp [permitsT, baseT, lStar]
  · show ¬ killsT (.inl lStar)
    simp [killsT, baseT, lStar]

theorem star_mem_orderLX : cX lam (.inl lStar) ∈ (CX lam).OrderL (instX lam) 2 (rulesX lam) := by
  have hP := Derived.justified_principlesV3 (instX lam) justifiedX premisesX
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justifiedX star_meets_rulesX)
    (Derived.justified_veiledV3 (instX lam) justifiedX premisesX) (Contract.weighedFreedomStrict_of_free starX_free)
    hP.checks_and_balances hP.equal_rights floor_starX

theorem orderLX_binds {f : (CX lam).Law} (hl : f ∈ (CX lam).OrderL (instX lam) 2 (rulesX lam)) :
    f ∈ (CX lam).PaternalismRules (instX lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
      ¬ permitsX f ∧ ¬ killsX f := by
  have h := Contract.orderL_mem_rules hl ⟨cX lam (.inl lStar), star_feasX, star_meets_rulesX⟩
  exact ⟨h _ (by simp [rulesX, Contract.TRulesV5]), h (Contract.TortureRule (CX lam) permitsX)
    (by simp [rulesX, Contract.TRulesV5]), h (Contract.SacrificeRule (CX lam) killsX) (by simp [rulesX, Contract.TRulesV5])⟩

noncomputable def furtherX (lam : ℝ) : Set (CX lam).Law :=
  (CX lam).TortureRule permitsX ∩ (CX lam).SacrificeRule killsX

theorem star_mem_furtherX : cX lam (.inl lStar) ∈
    (CX lam).PaternalismRules (instX lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩ (furtherX lam) :=
  ⟨Contract.mem_paternalismRules_of_free (instX lam).toLiberties starX_free,
    by show ¬ permitsT (.inl lStar); simp [permitsT, baseT, lStar],
    by show ¬ killsT (.inl lStar); simp [killsT, baseT, lStar]⟩

theorem star_mem_orderRX :
    cX lam (.inl lStar) ∈ (CX lam).OrderR (instX lam) 2 (fun _ _ _ => False) (fun _ _ _ => False) (furtherX lam) := by
  have hP := Derived.justified_principlesV3 (instX lam) justifiedX premisesX
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justifiedX star_mem_furtherX,
      fun h => absurd ⟨cX lam (.inl lStar), star_mem_furtherX, star_feasX⟩ h⟩
    (Derived.justified_veiledV3 (instX lam) justifiedX premisesX) (Contract.weighedFreedomStrict_of_free starX_free)
    hP.checks_and_balances hP.equal_rights floor_starX

theorem orderR_meetsX {f : (CX lam).Law}
    (hl : f ∈ (CX lam).OrderR (instX lam) 2 (fun _ _ _ => False) (fun _ _ _ => False) (furtherX lam)) :
    f ∈ furtherX lam :=
  Contract.orderR_no_derogation hl ⟨cX lam (.inl lStar), star_mem_furtherX, star_feasX⟩

theorem justifiedX_liberty {f : (CX lam).Law} (hj : (CX lam).Justified f) : (baseT (f.1 0)).liberty = true := by
  by_contra h
  have hf : (baseT (f.1 0)).liberty = false := by simpa using h
  refine hj.2 (mapX (fun l => {l with liberty := true}) f) (fun n => FeasL.mapT (keepsD_liberty true) (hj.1 n))
    (Contract.superior_of_paretoBetter ⟨fun st b => le_libertyT (lam := lam) (f.1 st.2) st.1 b, ((0 : Fin 3), 0),
      (0, 0), ?_⟩)
  show (CL lam).welfare (f.1 0) 0 (0, 0) < (CL lam).welfare (mapT (fun l => {l with liberty := true}) (f.1 0)) 0 (0, 0)
  have h2 : welS {baseT (f.1 0) with liberty := true} 0 (linS (0, 0)) =
      welS (baseT (f.1 0)) 0 (linS (0, 0)) + if ((0, 0) : ℕ × Fin 3) = (0, 0) then 1 else 0 :=
    welfare_liberty hf 0 (0, 0)
  rw [welfare_mapT (keepsD_liberty true)]
  show _ < _ + (welS {baseT (f.1 0) with liberty := true} 0 (linS (0, 0)) - welS (baseT (f.1 0)) 0 (linS (0, 0)))
  rw [h2]
  norm_num

theorem justifiedX_measure {f : (CX lam).Law} (hj : (CX lam).Justified f) : (baseT (f.1 0)).measure = true := by
  by_contra h
  have hf : (baseT (f.1 0)).measure = false := by simpa using h
  have hfn : ∀ n, (baseT (f.1 n)).measure = false := fun n => by rw [baseX]; exact hf
  have hd : ∀ x : LawT, (baseT x).measure = false → ∀ s c,
      (CL lam).welfare (mapT (fun l => {l with measure := true}) x) s c =
      (CL lam).welfare x s c + if c = (0, 0) then 1 else 0 := fun x hx s c => by
    have h2 : welS {baseT x with measure := true} s (linS c) =
        welS (baseT x) s (linS c) + if c = (0, 0) then 1 else 0 := JointWitnessV.welfare_measure_true hx s c
    rw [welfare_mapT (keepsD_measure true)]
    show _ + (welS {baseT x with measure := true} s (linS c) - welS (baseT x) s (linS c)) = _
    rw [h2]
    ring
  refine hj.2 (mapX (fun l => {l with measure := true}) f) (fun n => FeasL.mapT (keepsD_measure true) (hj.1 n))
    (Contract.superior_of_paretoBetter ⟨fun st c => ?_, ((0 : Fin 3), 0), (0, 0), ?_⟩)
  · show (CL lam).welfare (f.1 st.2) st.1 c ≤ (CL lam).welfare (mapT (fun l => {l with measure := true}) (f.1 st.2)) st.1 c
    rw [hd _ (hfn st.2)]; split_ifs <;> linarith
  · show (CL lam).welfare (f.1 0) 0 (0, 0) < (CL lam).welfare (mapT (fun l => {l with measure := true}) (f.1 0)) 0 (0, 0)
    rw [hd _ (hfn 0)]; norm_num

theorem order10_X :
    cX lam (.inl lStar) ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX) ∧
    ∀ f ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX),
      f ∈ (CX lam).PaternalismRules (instX lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
        ¬ permitsX f ∧ ¬ killsX f := by
  refine ⟨?_, fun f hf => ?_⟩
  · have hP := Derived.justified_principlesV3 (instX lam) justifiedX premisesX
    exact Contract.mem_orderL_tRules justifiedX (Derived.justified_veiledV3 (instX lam) justifiedX premisesX)
      (Contract.weighedFreedomStrict_of_free starX_free) hP.checks_and_balances hP.equal_rights floor_starX
  · have hj : (CX lam).Justified f :=
      Contract.cascade_justified ((Contract.orderL_tRules (instX lam) 2 permitsX) ▸ hf)
    refine ⟨Contract.mem_paternalismRules_of_free _ fun b y => Or.inl (justifiedX_liberty hj), fun hp => ?_,
      fun hk => ?_⟩
    · exact hj.2 _ (fun n => FeasL.mapT (keepsD_check true) (hj.1 n))
        ((remedyX f hp).superior (progressiveX f hp) (worthX f hp))
    · have := justifiedX_measure hj
      rw [show (baseT (f.1 0)).measure = false from hk] at this
      exact Bool.false_ne_true this

theorem order10_meets_v5X {f : (CX lam).Law} (hf : f ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX)) :
    ∀ R ∈ rulesX lam, f ∈ R := by
  obtain ⟨h1, h2, h3⟩ := order10_X.2 f hf
  intro R hR
  simp only [rulesX, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

noncomputable def fundX (lam : ℝ) : Fund (CX lam) := fundCoin (hP := sameProvL lam F₃) (fundM lam)

noncomputable def ncX (lam : ℝ) : Population.NeverCreated (CX lam) 3 := ncCoin (hP := sameProvL lam F₃) (ncM lam)

noncomputable def recountX (lam : ℝ) : Population.Recount (CX lam) (CX' lam) :=
  recountCoin (hP := sameProvL lam F₃) (hP₂ := sameProvL lam F₂) (recountM lam) fun _ _ => Iff.rfl

theorem transfersX_one : Contract.Transfers (CX lam) {(0, 0)} := fun f hf τ hτ =>
  ⟨f, hf, fun st b => by
    have h0 := hτ st
    rw [Finset.sum_singleton] at h0
    split_ifs with hb
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [h0, add_zero]
    · rw [add_zero]⟩

set_option maxHeartbeats 4000000 in

theorem jointL_CX (hlam : 1 < lam) : JointL socWorldM (CX lam) lam := by
  refine ⟨instX lam, cX lam (.inl lStar), fundX lam, permitsX, killsX, bansUseX, (0, 0), kind_ind 0, fun _ => 1,
    fun x => x / 2, cX lam (.inl lNoRight), cX lam (.inl lNoCheck), fun _ c => if c = (0, 0) then 1 else 0, {(0, 0)},
    fun st => (CLM lam).welfare (.inl lStar) st.1 (0, 0), (1, 0), (0, 0), fun _ => -2, fun _ _ => 1,
    fun _ i => provS lNoRight i, fun b => (CLM lam).welfare (.inl lStar) 0 b,
    fun b => (CLM lam).welfare (.inl lNoCheck) 1 b, fun b => (CLM lam).welfare (.inl lNoCheck) 0 b, recWorld, CX' lam,
    recountX lam, {b | DB b}, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · exact kind_all

  · exact fun _ _ => rfl

  · exact ⟨(0, 1), (0, 2), by decide, by simp [linS], by simp [kindS], copies_merged⟩

  · exact copiesShareGen

  · exact kind_rec

  · exact copies_rec

  · exact fun l' => (recountX lam).justified_iff l'

  · exact justifiedX

  · exact premisesX

  · exact badMinority_coin badMinorityM

  · exact fundT_victims (lam := lam)

  · exact star_mem_orderLX

  · exact ⟨cX lam (.inl lBad), feasX_cst (by simp [FeasL, lBad, lStar]),
      fun h => paternalism_bitesT (lam := lam) (mem_paternalism_of_cst (I := instM lam) h)⟩

  · exact ⟨cX lam (.inl lNoCheck), feasX_cst (by simp [FeasL, lNoCheck, lStar]), rfl⟩

  · exact ⟨cX lam (.inl {lStar with measure := false}), feasX_cst (by simp [FeasL, lStar]), rfl⟩

  · exact fun _ hl' => orderLX_binds hl'

  · exact (OpenVeil.justified_ofContract (CX lam) _ _).2 justifiedX

  · exact byCapacity_cst (C := CLM lam) { byCapacityS with }

  · refine ⟨cX lam (.inl lNoCheck), feasX_cst (by simp [FeasL, lNoCheck, lStar]), fun hc => ?_⟩
    obtain ⟨o', -, h1 | h1⟩ := hc.1 (0 : Fin 2)
    · exact absurd h1.2.2 (by simp [baseT, lNoCheck, lStar])
    · exact absurd h1.2 (by show ¬ ((0 : Fin 2) = 1); decide)

  · exact ⟨cX lam (.inl lDeplete), feasX_cst (by simp [FeasL, lDeplete, lStar]),
      not_protectsEnvForGood_cst (C := CLM lam) (not_forGoodT (lam := lam))⟩

  · exact spares_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lStar)
      (d := fun _ c => if c = (0, 0) then 1 else 0) { spares with }

  · exact not_justified_cst (C := CLM lam) (not_justified_inl noRight_not_justified)

  · exact socialCost_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lStar)
      (κ := fun s => (CLM lam).welfare (.inl lStar) s (0, 0)) { socialCost with }

  · exact waste_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lStar) { waste with }

  · exact tenancy_cst (C := CLM lam) (lA := .inl lNoRight) (lN := .inl lStar) { tenancy with }

  · exact continues_cst (C := CLM lam) continues

  · exact Contract.BadTogether.refl _

  · exact star_mem_orderRX

  · exact fun _ hl' => orderR_meetsX hl'

  · exact unharmed_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lStar) unharmed

  · exact paretoBetter_cst (C := CLM lam) (x := .inl lStar) (y := .inl lNoRight) paretoBetter_one

  · exact alloc_cst (C := CLM lam) (l := .inl lNoRight) (base := fun _ => -2) (v := fun _ _ => 1)
      (go := fun _ i => provS lNoRight i) { alloc_noRight with }

  · exact alloc_cst (C := CLM lam) (l := .inl lStar) (base := fun _ => -2) (v := fun _ _ => 1)
      (go := fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) { alloc_star with }

  · exact ⟨fun _ _ _ => zero_le_one, fun _ _ h => absurd one_pos h⟩

  · exact ⟨((0 : Fin 3), 0), 0, Finset.mem_univ _, Or.inr ⟨one_pos, by simp [provS, lNoRight, lStar], one_pos⟩⟩

  · exact regressive_cst (C := CLM lam) (lA := .inl lNoRight) (lB := .inl lStar) { regressive with }

  · exact captured_cst (C := CLM lam) (lN := .inl lStar) (lT := .inl lNoCheck)
      { captured with
        honest := fun s b h => captured.honest s b (fun h' => h ((badM_ind s 0).2 h'))
        captured := fun s b h => captured.captured s b ((badM_ind s 0).1 h) }

  · exact captured_real

  · exact saving_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lStar) (κ := fun _ => 1) { saving with }

  · exact costlier_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lStar) (κ := fun _ => 1) { costlier with }

  · exact burns_cst (C := CLM lam) (lX := .inl lNoRight) (lE := .inl lStar) (L := fun _ => 1) { burns with }

  · exact transfersX_one

  · exact ⟨cX lam (.inl lNoLiberty), operatesAs_cst (C := CLM lam) (l := .inl lNoRight) (l' := .inl lNoLiberty) operatesAs.1,
      fun h => operatesAs.2 (Sum.inl.inj (congrArg (fun f : (CX lam).Law => f.1 0) h)),
      superior_cst_iff.2 superior_noLiberty⟩

  · exact controlTogether_coin controlTogetherM

  · exact ⟨(0, 0), (3, 0), sameS_real.1, sameS_real.2.1⟩

  · exact ⟨(1, 1), (1, 2), sameS_real.2.2.1, sameS_real.2.2.2⟩

  · exact ⟨ncX lam, cX lam (.inl lDeplete), (9, 0), kind_ind 9,
      fun h => h.elim (ncT_real (lam := lam)).1 (ncT_real (lam := lam)).1, Or.inl (ncT_real (lam := lam)).2,
      fun st => by
        show C₁.welfare lDeplete st.1 (9, 0) < 3
        rw [deplete_child]; norm_num,
      superior_cst_iff.2 nc_rejectsS.1, not_justified_cst (C := CLM lam) (not_justified_inl nc_rejectsS.2)⟩

  · exact ⟨cX lam (.inl lNoProt), _, _,
      animalConcern_cst (C := CLM lam) (lP := .inl lStar) (lN := .inl lNoProt)
        (cost := fun _ b => if b.1 = 2 then 1 else 0) (concern := fun _ _ => 2) { concernS with },
      fun st b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num,
      ⟨((0 : Fin 3), 0), (0, 0), by norm_num⟩, ⟨((0 : Fin 3), 0), (2, 0), by norm_num⟩,
      fun _ => noProt_feasible, superior_cst_iff.2 aw_superior, not_justified_cst (C := CLM lam) (not_justified_inl aw_rejects)⟩

  · exact fun f hf => (hf 0).animal

  · exact ⟨cX lam (.inl lBan), ban_limit.2.1, paretoBetter_cst (C := CLM lam) (x := .inl lStar) (y := .inl lBan) ban_limit.2.2⟩

  · exact ⟨cX lam (.inl lNoExit), {(4, 0)}, 1, _, _,
      exitCap_cst (C := CLM lam) (lN := .inl lNoExit) (lE := .inl lStar) (R := {(4, 0)}) (e := 1)
        (base := fun _ r => C₁.welfare lStar 0 r + 1) (loss := fun s _ => if s = 0 then 3 else 1) { exitCap with },
      one_pos, ⟨((0 : Fin 3), 0), (4, 0), Finset.mem_singleton_self _, by norm_num⟩,
      not_justified_cst (C := CLM lam) (not_justified_inl exit_rejected)⟩

  · exact ⟨(5, 0), (5, 1), cX lam (.inl lNoWarn),
      futureHarm_cst (C := CLM lam) (lA := .inl lNoWarn) (lE := .inl lStar)
        { futureHarm with prevents := let ⟨s, h1, h2⟩ := futureHarm.prevents; ⟨s, (badM_ind s 5).2 h1, h2⟩ },
      not_justified_cst (C := CLM lam) (not_justified_inl futureHarm_rejected)⟩

  · exact ⟨(6, 0), cX lam (.inl lNoOwn), ownerLiability_cst (C := CLM lam) (lB := .inl lNoOwn) (lO := .inl lStar)
      { ownerLiability with }, not_justified_cst (C := CLM lam) (not_justified_inl ownerLiability_rejected)⟩

  · exact ⟨cX lam (.inl lBurden), burdens_cst (C := CLM lam) (l := .inl lStar) (l' := .inl lBurden) { burdens with },
      not_justified_cst (C := CLM lam) (not_justified_inl (burdens.not_justified star_feasible))⟩

  · exact ⟨(8, 0), (8, 1), cX lam (.inl lNoGuard),
      guardianCheck_cst (C := CLM lam) (lU := .inl lNoGuard) (lC := .inl lStar)
        { guardianCheckS with ward_lt := fun s h => guardianCheckS.ward_lt s ((badM_ind s 8).1 h) }, trivial,
      ⟨((0 : Fin 3), 0), fun h => guardian_bite.1 ((badM_ind (lam := lam) 0 8).1 h), guardian_bite.2⟩,
      not_justified_cst (C := CLM lam) (not_justified_inl guardian_rejected)⟩

  · exact ⟨(8, 0), (8, 1), cX lam (.inl lNoGuard),
      harms_cst (C := CLM lam) (l := .inl lNoGuard) (l' := .inl lStar)
        { JointAll.harmsS with lt_of_bad := fun s h => JointAll.harmsS.lt_of_bad s ((badM_ind s 8).1 h) }, trivial,
      not_justified_cst (C := CLM lam) (not_justified_inl guardian_rejected)⟩

  · exact ⟨(8, 0), (8, 1), cX lam (.inl lNoGuard),
      abuse_cst (C := CLM lam) (lN := .inl lNoGuard) (lP := .inl lStar)
        ⟨fun s h => JointAll.abuseS.abuser s ((badM_ind s 8).1 h), fun s h => JointAll.abuseS.victim s ((badM_ind s 8).1 h),
          fun s b h => JointAll.abuseS.others s b ((badM_ind s 8).1 h),
          fun s b h => JointAll.abuseS.good s b (fun h' => h ((badM_ind s 8).2 h'))⟩, by decide⟩

  · exact ⟨(8, 1), fun st => st.1 = 2, inferInstance, cX lam (.inl lNoGuard),
      wrongedOnly_cst (C := CLM lam) (err := fun s => s = 2) (l := .inl lNoGuard) (l' := .inl lStar)
        { JointAll.wrongedS with }, ((2 : Fin 3), 0), rfl⟩

  · exact ⟨_, cX lam (.inl lNoGuard), _, _,
      regulation_cst (C := CLM lam) (lf := .inl lStar) (lr := .inl lNoGuard) (y := fun s => if s = 2 then -2 else 0)
        { JointAll.regulationS with }, ((2 : Fin 3), 0), by norm_num⟩

  · exact ⟨cX lam (.inl lNoGuard), _, _, _,
      sureLoss_cst (C := CLM lam) (lD := .inl lNoGuard) (lP := .inl lStar) { JointAll.sureLossS with },
      ⟨(8, 1), by simp [linS]⟩, not_justified_cst (C := CLM lam) (not_justified_inl guardian_rejected)⟩

  · exact ⟨_, cX lam (.inl lNoGuard), _, fair_cst (C := CLM lam) (lU := .inl lNoGuard) (lF := .inl lStar)
      { JointAll.fairS with }, ((2 : Fin 3), 0), (8, 1), JointAll.ward_loses⟩

  · exact DB_infinite

  · exact fun a ha => by
      obtain ⟨n, i⟩ := a
      obtain ⟨hi, -⟩ := ha
      simp only at hi
      subst hi
      exact kind_ind n

  · exact fun G' hG' => ⟨(wastefulX hlam.le hG').costly, wastefulX hlam.le hG'⟩

  · obtain ⟨l'', hl'', hw⟩ := transfer_realisedL (lam := lam) hlam.le
    exact ⟨G34, cX lam (.inl lDeplete), fun st b => τc lam st.1 b, G34_D, by decide,
      feasX_cst (by simp [FeasL, lDeplete, lStar]), ⟨((0 : Fin 3), 0), (3, 0), τc_ne (by linarith)⟩,
      fun st => paid_τc (by linarith) st.1,
      ⟨cX lam l'', fun _ => hl'', withTransfers_cst (C := CLM lam) (l'' := l'') (l' := .inl lDeplete) hw⟩,
      noFree_coin (C := CLM lam) (noFree_G34 hlam),
      fun hB => JointWitness.clash_free_transfers hB (noFree_coin (C := CLM lam) (noFree_G34 hlam)),
      fun h => not_transfers_G34 (lam := lam) (transfers_of_coin (C := CLM lam) h)⟩

  · exact fun _ hT => transfersT_card (lam := lam) (transfers_of_coin (C := CLM lam) hT)

end Model

section ResidueLift

open Classical

variable {W : World} {C : Contract W} {P : C.Law → C.Law → Prop} {hP : SameProv C P}

local notation "X" => coin C P hP

noncomputable def tortureCoin {lT lB : C.Law} (M : RankedRules.Torture C lT lB) :
    RankedRules.Torture X (cst lT) (cst lB) where
  info f st := M.info (f.1 st.2) st.1
  base st b := M.base st.1 b
  avert st b := M.avert st.1 b
  avert_mono st b := M.avert_mono st.1 b
  pain st b := M.pain st.1 b
  pain_nonneg st b := M.pain_nonneg st.1 b
  pain_some := let ⟨s, b, h⟩ := M.pain_some; ⟨(s, 0), b, h⟩
  welfare_T st b := M.welfare_T st.1 b
  welfare_B st b := M.welfare_B st.1 b

def officeCoin {lP lB : C.Law} (h : ResidueRules.OfficeConsent C lP lB) :
    ResidueRules.OfficeConsent X (cst lP) (cst lB) where
  u st b := h.u st.1 b
  a st b := h.a st.1 b
  u_nonpos st b := h.u_nonpos st.1 b
  a_nonneg st b := h.a_nonneg st.1 b
  welfare_eq st b := h.welfare_eq st.1 b

def ledgerCoin (L : Contract.Ledger C) : Contract.Ledger X where
  out st a b := L.out st.1 a b
  burden f st b := L.burden (f.1 st.2) st.1 b
  receipt f st b := L.receipt (f.1 st.2) st.1 b
  welfare_eq f st b := L.welfare_eq (f.1 st.2) st.1 b

def errorCoin {L : Contract.Ledger C} {lR lI : C.Law} (E : Sanctions.ErrorSanction L lR lI) :
    Sanctions.ErrorSanction (ledgerCoin (hP := hP) L) (cst lR) (cst lI) where
  wrong st b := E.wrong st.1 b
  D := E.D
  served st b := E.served st.1 b
  κ := E.κ
  same_conduct := funext fun st => congrFun E.same_conduct st.1
  same_receipt st b := E.same_receipt st.1 b
  irr_wrong st b h := E.irr_wrong st.1 b h
  rev_wrong st b h := E.rev_wrong st.1 b h
  rest st b h := E.rest st.1 b h
  served_nonneg st b := E.served_nonneg st.1 b
  served_le st b := E.served_le st.1 b
  κ_nonneg := E.κ_nonneg
  κ_le := E.κ_le

def regimeCoin {lT lR : C.Law} (R : TortureSanction.Regime C lT lR) : TortureSanction.Regime X (cst lT) (cst lR) where
  err st b := R.err st.1 b
  abu st b := R.abu st.1 b
  dread st b := R.dread st.1 b
  extra st b := R.extra st.1 b
  heavier st b := R.heavier st.1 b
  err_nonneg st b := R.err_nonneg st.1 b
  abu_nonneg st b := R.abu_nonneg st.1 b
  dread_nonneg st b := R.dread_nonneg st.1 b
  extra_nonneg st b := R.extra_nonneg st.1 b
  heavier_nonneg st b := R.heavier_nonneg st.1 b
  welfare_eq st b := R.welfare_eq st.1 b

theorem awl_cst {lB lP : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : _root_.VeilAnimals.AWL C lB lP cost concern) :
    _root_.VeilAnimals.AWL X (cst lB) (cst lP) (fun st b => cost st.1 b) (fun st b => concern st.1 b) where
  aw := animalConcern_cst h.aw
  aggregate := by
    filter_upwards [h.aggregate] with T hT
    calc _ = _ := sum2_coin (hP := hP) (W.upto T) (fun s b => concern s b - cost s b)
      _ ≤ 0 := hT
  bottom st b st' b' h1 h2 := h.bottom st.1 b st'.1 b' h1 h2
  loser := let ⟨s, hs, b, h'⟩ := h.loser; ⟨(s, 0), Finset.mem_product.2 ⟨hs, Finset.mem_univ _⟩, b, h'⟩

theorem addsSuffering_cst {lX lY : C.Law} {A : Finset W.Being} (h : ResidueMarkets.AddsSuffering C lX lY A) :
    ResidueMarkets.AddsSuffering X (cst lX) (cst lY) A :=
  ⟨fun st b hb => h.1 st.1 b hb, fun st b => h.2.1 st.1 b, let ⟨s, x, h'⟩ := h.2.2; ⟨(s, 0), x, h'⟩⟩

theorem not_veiledProtects_cst {l : C.Law} (h : ¬ Step1Veiled.VeiledProtects C l) :
    ¬ Step1Veiled.VeiledProtects X (cst l) := by
  intro hX
  refine h fun l' hl' hv => hX (cst l') (feasible_cst hP hl') ?_
  have e1 : Step1Veiled.negS X (cst l') = liftP (hP := hP) (Step1Veiled.negS C l') := rfl
  have e2 : Step1Veiled.negS X (cst l) = liftP (hP := hP) (Step1Veiled.negS C l) := rfl
  have h' := (superiorP_lift_iff (hP := hP)).2 hv
  rw [← e1, ← e2] at h'
  exact h'

theorem sum_filter_coin (p : C.State → Prop) [DecidablePred p] :
    ∑ st ∈ @Finset.filter _ (fun st : (X).State => p st.1) (fun st => inferInstanceAs (Decidable (p st.1))) (X).states,
      (X).prob st = ∑ s ∈ C.states.filter p, C.prob s := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have := sum_states (hP := hP) (fun s => if p s then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

theorem expect_cst (φ : ℝ → ℝ) (l : C.Law) (b : W.Being) : (X).expect φ (cst l) b = C.expect φ l b :=
  sum_states (hP := hP) (fun s => φ (C.welfare l s b))

theorem likeStart_cst {G : Finset W.Being} {l : C.Law} {β K : ℝ} {t : W.Being → ℝ}
    (h : PremiseFacts.LikeStart C G l β K t) : PremiseFacts.LikeStart X G (cst l) β K t :=
  ⟨fun b hb => by rw [sumP_cst, mass_coin]; exact h.mean b hb, h.cancel⟩

theorem not_diversified_coin (h : ¬ ∃ (base κ : W.Being → ℝ) (SC : C.Law → ℝ), ResidueCivil.Diversified C base κ SC) :
    ¬ ∃ (base κ : W.Being → ℝ) (SC : (X).Law → ℝ), ResidueCivil.Diversified X base κ SC := by
  rintro ⟨base, κ, SC, hk, hw⟩
  exact h ⟨base, κ, fun x => SC (cst x), hk, fun x s b => hw (cst x) (s, 0) b⟩

theorem boundedShrink_coin {ρ : ℝ} (h : PremiseFactsII.BoundedShrink C ρ) : PremiseFactsII.BoundedShrink X ρ :=
  ⟨h.present, h.one_le, h.bound⟩

end ResidueLift

section ModelResidue

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open JointWitness (JL wJ)
open HumansOnly (AnimalConcern)
open APCommonFactor (ConductOnly kG JustifiedF)
open JointAllII (LawT baseT mapT DB)

variable {lam : ℝ}

noncomputable def tortureX (lam : ℝ) : RankedRules.Torture (CX lam) (cX lam (bJ .tP)) (cX lam (bJ .tB)) :=
  tortureCoin (tortureM lam)
noncomputable def pairX (lam : ℝ) : RulesAbove.PairModel := ⟨_, CX lam, cX lam (bJ .tP), cX lam (bJ .tB)⟩
noncomputable def officeX (lam : ℝ) : ResidueRules.OfficeConsent (CX lam) (cX lam (bJ .ocP)) (cX lam (bJ .ocB)) :=
  officeCoin (officeM lam)
noncomputable def ledgerX (lam : ℝ) : Contract.Ledger (CX lam) := ledgerCoin (ledgerM lam)
noncomputable def sanctionX (lam : ℝ) : Sanctions.ErrorSanction (ledgerX lam) (cX lam (bJ .sR)) (cX lam (bJ .sI)) :=
  errorCoin (sanctionM lam)

theorem ut_X : PremiseUT.UT {pairX lam} :=
  Unverifiable.ut_of_nv fun M hM => by
    rw [Set.mem_singleton_iff] at hM
    subst hM
    exact Or.inl ⟨tortureX lam, fun _ => le_rfl⟩

abbrev ResidueX (lam : ℝ) : Prop :=

    (PremiseUT.UT {pairX lam} ∧ (CX lam).Superior (cX lam (bJ .tB)) (cX lam (bJ .tP))) ∧
    ((∃ st b, 0 < (officeX lam).a st b) ∧ (CX lam).Superior (cX lam (bJ .ocB)) (cX lam (bJ .ocP))) ∧
    (Nonempty (Sanctions.ErrorSanction (ledgerX lam) (cX lam (bJ .sR)) (cX lam (bJ .sI))) ∧
      (CX lam).Superior (cX lam (bJ .sR)) (cX lam (bJ .sI)) ∧ ¬ (CX lam).Justified (cX lam (bJ .sI))) ∧
    ((∀ st b, (∑ t ∈ (CX lam).states, (CX lam).prob t * (CX lam).welfare (cX lam (bJ .dE)) t b) /
        Contract.mass (CX lam) ≤ (CX lam).welfare (cX lam (bJ .dN)) st b) ∧
      (CX lam).Superior (cX lam (bJ .dN)) (cX lam (bJ .dE))) ∧
    (CX lam).Superior (cX lam (bJ .hN)) (cX lam (bJ .hE)) ∧

    (ResidueRules.AWM (CX lam) (· = cX lam (bJ .awT)) ∧ RankedRules.Verdict (CX lam) (cX lam (bJ .awC)) (cX lam (bJ .awT))) ∧

    (ResidueMarkets.AddsSuffering (CX lam) (cX lam (bJ .gP)) (cX lam (bJ .gB)) GB ∧
      ¬ Step1Veiled.VeiledProtects (CX lam) (cX lam (bJ .gP)) ∧
      ResidueMarkets.AddsSuffering (CX lam) (cX lam (bJ .pS)) (cX lam (bJ .pB)) GB ∧
      ¬ Step1Veiled.VeiledProtects (CX lam) (cX lam (bJ .pS)) ∧
      ResidueMarkets.AddsSuffering (CX lam) (cX lam (bJ .cN)) (cX lam (bJ .cR)) GB ∧
      ¬ Step1Veiled.VeiledProtects (CX lam) (cX lam (bJ .cN))) ∧

    ((∀ b ∈ GB, ∀ r : Fin 3,
      ∑ st ∈ (CX lam).states.filter (fun st => JointWitness.role st.1 (ixB b) = r), (CX lam).prob st = 1) ∧
      ∀ i, (CX lam).expect id (cX lam (bJ .grN)) (gb i) < (CX lam).expect id (cX lam (bJ .grM)) (gb i)) ∧

    (CareInsured.INClass (CX lam) {cX lam (bJ .shF), cX lam (bJ .shE)} (GB : Set (ℕ × Fin 3)) w0 (fun _ => 1 / 2)
        (fun f => scL (f.1 0)) ∧
      (CX lam).Superior (cX lam (bJ .shF)) (cX lam (bJ .shE)) ∧
      ¬ ∃ (base κ : ℕ × Fin 3 → ℝ) (SC : (CX lam).Law → ℝ), ResidueCivil.Diversified (CX lam) base κ SC) ∧

    (PremiseFacts.LikeStart (CX lam) GB (cX lam (blk vR)) 3 (1 / 3) tR ∧
      (CX lam).Prefers (cX lam (blk vI)) (cX lam (blk vR))) ∧
    (CX lam).Prefers (cX lam (blk vX)) (cX lam (blk vN)) ∧
    (∀ ρ : ℝ, 1 ≤ ρ → PremiseFactsII.BoundedShrink (CX lam) ρ) ∧
    (¬ (instX lam).toControl.Same ((instX lam).holder (0 : Fin 2)) ((instX lam).holder (1 : Fin 2)) ∧
      (∀ o : Fin 2, Contract.pBad (CX lam) ((instX lam).holder o) / Contract.mass (CX lam) = 1 / 3))

theorem residue_X (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) : ResidueX lam := by
  obtain ⟨⟨-, htS⟩, ⟨⟨s0, b0, ha⟩, hocS⟩, ⟨-, hsR, hsI⟩, ⟨hdb, hdbS⟩, hhu, ⟨hawm, -⟩, ⟨hgt, hgt', hps, hps', hcr, hcr'⟩,
    ⟨hgr, hgr'⟩, ⟨hin, hinS, hnin⟩, ⟨hls, hlsP⟩, hband, hbd, ⟨hns, hpb⟩⟩ := residue_M hlam1 hlam4
  have hawm' : ResidueRules.AWM (CX lam) (· = cX lam (bJ .awT)) := by
    rintro f hf rfl
    obtain ⟨l', hl', hnt, cost, concern, hA⟩ := hawm (bJ .awT) (hf 0) rfl
    exact ⟨cX lam l', fun _ => hl', fun h => hnt (congrArg (fun f : (CX lam).Law => f.1 0) h), _, _, awl_cst hA⟩
  refine ⟨⟨ut_X, superior_cst_iff.2 htS⟩, ⟨⟨(s0, 0), b0, ha⟩, superior_cst_iff.2 hocS⟩,
    ⟨⟨sanctionX lam⟩, superior_cst_iff.2 hsR, not_justified_cst hsI⟩,
    ⟨fun st b => by rw [sumP_cst, mass_coin]; exact hdb st.1 b, superior_cst_iff.2 hdbS⟩, superior_cst_iff.2 hhu,
    ⟨hawm', ?_⟩, ⟨addsSuffering_cst hgt, not_veiledProtects_cst hgt', addsSuffering_cst hps, not_veiledProtects_cst hps',
      addsSuffering_cst hcr, not_veiledProtects_cst hcr'⟩, ⟨fun b hb r => ?_, fun i => ?_⟩, ⟨?_, superior_cst_iff.2 hinS,
      not_diversified_coin (C := CLM lam) (hP := sameProvL lam F₃) hnin⟩, ⟨likeStart_cst hls, prefers_cst_iff.2 hlsP⟩, prefers_cst_iff.2 hband,
    fun ρ hρ => boundedShrink_coin (hbd ρ hρ), ⟨hns, fun o => by rw [pBad_coin, mass_coin]; exact hpb o⟩⟩
  · have hA : _root_.VeilAnimals.AWL (CLM lam) (bJ .awT) (bJ .awC) awCostL awConcernL :=
      { awl_L (lam := lam) with aw := ⟨(awl_L (lam := lam)).aw.welfare_eq⟩ }
    exact ResidueRules.carveout_beats_total (awl_cst (hP := sameProvL lam F₃) hA)
  · exact (sum_filter_coin (hP := sameProvL lam F₃) (fun s => JointWitness.role s (ixB b) = r)).trans
      (hgr b hb r)
  · rw [expect_cst, expect_cst]
    exact hgr' i
  · refine ⟨hin.1, fun f hf st b hb => ?_⟩
    rcases hf with rfl | rfl
    · exact hin.2 _ (Or.inl rfl) st.1 b hb
    · exact hin.2 _ (Or.inr rfl) st.1 b hb

noncomputable def dtX (lam : ℝ) : TortureSanction.Regime (CX lam) (cX lam (bJ .sI)) (cX lam (bJ .sR)) :=
  regimeCoin (dtM lam)

theorem dt_X (h1 : 1 ≤ lam) : (∀ st b, (dtX lam).extra st b = 0 ∧ (dtX lam).heavier st b = 0) ∧
    (CX lam).Superior (cX lam (bJ .sR)) (cX lam (bJ .sI)) ∧ ¬ (CX lam).Justified (cX lam (bJ .sI)) := by
  obtain ⟨h0, hs, hn⟩ := dt_M (lam := lam) h1
  exact ⟨fun st b => h0 st.1 b, superior_cst_iff.2 hs, not_justified_cst hn⟩

open Classical in

theorem cl_X (n : ℕ) :
    Contract.pBad (CX lam) (n, 1) / Contract.mass (CX lam) = 1 / 3 ∧
    (∀ st, (CX lam).bad st (n, 1) ↔ (CX lam).bad st (n, 2)) ∧
    (Contract.pBad (CX lam) (n, 1) / Contract.mass (CX lam)) ^ 2 <
      (∑ st ∈ (CX lam).states with (CX lam).bad st (n, 1) ∧ (CX lam).bad st (n, 2), (CX lam).prob st) /
        Contract.mass (CX lam) := by
  have e : (∑ st ∈ (CX lam).states with (CX lam).bad st (n, 1) ∧ (CX lam).bad st (n, 2), (CX lam).prob st) =
      ∑ s ∈ (CLM lam).states with (CLM lam).bad s (n, 1) ∧ (CLM lam).bad s (n, 2), (CLM lam).prob s :=
by
    rw [Finset.sum_filter, Finset.sum_filter]
    have := sum_states (hP := sameProvL lam F₃)
      (fun s => if (CLM lam).bad s (n, 1) ∧ (CLM lam).bad s (n, 2) then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun st _ => ?_) (this.trans (Finset.sum_congr rfl fun s _ => ?_))
    · exact if_congr Iff.rfl rfl rfl
    · exact if_congr Iff.rfl rfl rfl
  refine ⟨by rw [pBad_coin, mass_coin]; exact (cl_M n).1, fun st => copies_together (lam := lam) n st.1, ?_⟩
  rw [e, pBad_coin, mass_coin]
  exact (cl_M n).2.2.1

end ModelResidue

section Whole

open JointSociety JointWitnessII JointWitnessIII JointWitnessIV
open APCommonFactor (ConductOnly kG JustifiedF)
open JointAllII (LawT baseT DB)

variable {lam : ℝ}

open Classical in

theorem whole_consistentVI (hlam1 : 103 / 100 ≤ lam) (hlam4 : lam ≤ 4) :
    JointL socWorldM (CX lam) lam ∧

    (cX lam (.inl lStar) ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX) ∧
      ∀ f ∈ (CX lam).OrderL (instX lam) 2 ((CX lam).TRules permitsX),
        f ∈ (CX lam).PaternalismRules (instX lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
          ¬ permitsX f ∧ ¬ killsX f) ∧
    ResidueX lam ∧

    (∀ n : ℕ, Contract.pBad (CX lam) (n, 1) / Contract.mass (CX lam) = 1 / 3 ∧
      (∀ st, (CX lam).bad st (n, 1) ↔ (CX lam).bad st (n, 2)) ∧
      (Contract.pBad (CX lam) (n, 1) / Contract.mass (CX lam)) ^ 2 <
        (∑ st ∈ (CX lam).states with (CX lam).bad st (n, 1) ∧ (CX lam).bad st (n, 2), (CX lam).prob st) /
          Contract.mass (CX lam)) ∧

    (∀ cap : socWorldM.Being → Prop, JustifiedF (CX lam) cap (kG (CX lam)) (cX lam (.inl lStar))) ∧
    ((∀ st a, (CX lam).bad st a ↔ (CLM lam).bad st.1 a) ∧ (∀ st, (CX lam).prob st = (CLM lam).prob st.1 / 2) ∧
      ¬ APGRows.Sep (CX lam) ∧ (∃ f ∈ (CX lam).feasible, ¬ ConductOnly (CX lam) ((CX lam).welfare f) (3, 0)) ∧
      ∀ x b, ConductOnly (CX lam) ((CX lam).welfare (cX lam x)) b) ∧

    ((∀ st b, (dtX lam).extra st b = 0 ∧ (dtX lam).heavier st b = 0) ∧
      (CX lam).Superior (cX lam (bJ .sR)) (cX lam (bJ .sI)) ∧ ¬ (CX lam).Justified (cX lam (bJ .sI))) ∧

    (Unverifiable.PremiseNV ({kFB, kT} : Set (Unverifiable.Class (Fin 2) Unit)) ∧
      (kFB.Grave ∧ kFB.T.InScope) ∧ (kT.Grave ∧ kT.T.InScope) ∧
      (pFB.t * pFB.s ≤ (1 + pFB.b) / pFB.k ∧ pFB.yield ≤ 0) ∧ PremiseUT.UT {pairX lam}) ∧

    (Unverifiable.PremiseSEC licM ∧
      rCDN.q * (rCDN.g - (1 + rCDN.b) * rCDN.c) ≤ rCDN.v * rCDN.g + rCDN.h + rCDN.d + rCDN.a ∧
      JointWitness.slKR.S ≤ JointWitness.slKR.X ∧ JointWitness.slKR.BanRegion) ∧

    (saleM.c < saleM.g ∧
      ∀ φ, Chooser φ → φ saleM.uS + φ saleM.uP ≤ φ (saleM.uS + saleM.e) + φ (saleM.uP + saleM.G)) ∧
    (∀ φ, Chooser φ → ConstFamiliesII.vTake φ 0 2 ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3) ∧
      ConstFamiliesII.vCons φ 0 2 1 (1 / 3) ≤ ConstFamiliesII.vHyb φ 0 2 1 (1 / 3)) ∧

    type_of% (numeric_M (lam := lam) (by linarith) hlam4) := by
  have h1 : 1 ≤ lam := by linarith
  have hlam : 1 < lam := by linarith
  exact ⟨jointL_CX hlam, order10_X, residue_X hlam1 hlam4, fun n => cl_X n, justifiedFX, ni_X hlam, dt_X h1,
    ⟨nv_M, kFB_scope, kT_scope, fb_M, ut_X⟩, ⟨sec_M, cdn_M, sl_M⟩, os_M, fv_M.1, numeric_M h1 hlam4⟩

end Whole

end Lex.JointWitnessVI
