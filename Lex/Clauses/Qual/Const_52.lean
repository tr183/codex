import Lex.Clauses.Qual.FeaturesConst4
import Lex.Clauses.Qual.Const_4
import Lex.ConstFamiliesII
import Lex.Space
import Lex.Cyberspace
import Lex.Polities
import Lex.International
import Lex.ReadingsDerived

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A119

variable {W : World}

def C119_1 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := FreedomRule C I t

theorem C119_1_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C119_1 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => freedomRule C I t⟩

def C119_2 : Prop :=
  ∀ φ : ℝ → ℝ, Chooser φ → ∀ w S x h : ℝ, 0 ≤ S → 0 ≤ x → 2 * x ≤ S → 0 ≤ h → h ≤ 1 →
    ConstFamiliesII.vCons φ w S x h ≤ ConstFamiliesII.vHyb φ w S x h ∧
      ConstFamiliesII.vTake φ w S ≤ ConstFamiliesII.vHyb φ w S x h

theorem C119_2_iff : C119_2 ↔ True :=
  ⟨fun _ => trivial, fun _ _ hφ _ _ _ _ hS hx hxS hh0 hh1 =>
    ⟨ConstFamiliesII.hyb_ge_cons hφ hS hh0, ConstFamiliesII.hyb_ge_take hφ hx hxS hh0 hh1⟩⟩

end A119

section A120

variable {W : World}

def C120_1 (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)
    (seat : C.Level → Place) (site : C.Task → Place) (resp : C.Task → ℝ) (dist : Place → Place → ℝ) : Prop :=
  Subsidiarity.Delay C can seat site resp dist →
    (∀ j t, resp t < dist (seat j) (site t) / Subsidiarity.lightSpeed → ¬ Contract.Capable C move can j t) ∧
    ∀ l, C.SubsidiaryCapable move can l → ∀ t,
      (∀ j, seat j ≠ site t → resp t < dist (seat j) (site t) / Subsidiarity.lightSpeed) →
      seat (C.assigned l t) = site t

theorem C120_1_iff (C : Contract W) (move : C.Law → C.Task → C.Level → C.Law) (can : C.Level → C.Task → Prop)
    (seat : C.Level → Place) (site : C.Task → Place) (resp : C.Task → ℝ) (dist : Place → Place → ℝ) :
    C120_1 C move can seat site resp dist ↔ True :=
  ⟨fun _ => trivial, fun _ hD => ⟨fun _ _ h => ReadingsDerived.Delay.not_capable (move := move) hD h,
    fun _ hs _ hfar => ReadingsDerived.decides_at_site_capable hD hs hfar⟩⟩

def C120_3 (C : Contract W) (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place)
    (response : C.Task → ℝ) : Prop :=
  International.UnableBeaten C V →
    (International.LightDelay C V delay site response → ∀ l, C.Justified l → ∀ t₁ t₂,
      International.Fast delay site response t₁ → International.Fast delay site response t₂ → site t₁ ≠ site t₂ →
      V.seat (C.assigned l t₁) = site t₁ ∧ V.seat (C.assigned l t₂) = site t₂ ∧
        C.assigned l t₁ ≠ C.assigned l t₂) ∧
    (International.RoundTrip C V delay site response → ∀ l, C.Justified l → ∀ t,
      (∀ q, q ≠ site t → response t < delay (site t) q + delay q (site t)) → V.seat (C.assigned l t) = site t)

theorem C120_3_iff (C : Contract W) (V : Levels C) (delay : Place → Place → ℝ) (site : C.Task → Place)
    (response : C.Task → ℝ) : C120_3 C V delay site response ↔ True :=
  ⟨fun _ => trivial, fun _ hU => ⟨fun hD _ hl _ _ h₁ h₂ hne => Space.fast_parts_split V hD hU hl h₁ h₂ hne,
    fun hR _ hl _ hf => Space.Justified.review_at_site V hR hU hl hf⟩⟩

def C120_4 (C : Contract W) : Prop :=
  ∀ (li lu : C.Law) (s₀ : C.State) (b₀ : W.Being), li ∈ C.feasible → (∀ s b, C.welfare lu s b ≤ C.welfare li s b) →
    C.welfare lu s₀ b₀ < C.welfare li s₀ b₀ → ¬ C.Justified lu

theorem C120_4_iff (C : Contract W) : C120_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C120_4; intros; apply Space.union_not_justified <;> assumption⟩

end A120

section A121

variable {W : World}

def C121_1 (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) : Prop :=
  G.Partition pol → ∀ (k t : W.Being) (x : G.Site) (lU lH : C.Law) (jU : G.Polity), G.hw k = {x} → jU ≠ pol x →
    Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU

theorem C121_1_iff (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) : C121_1 C G pol ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C121_1; intros; apply Cyberspace.hardware_rule <;> assumption⟩

def C121_2 : Prop :=
  ∀ {ι : Type} (D : Set ι) (f : ι → ℝ) (d d₀ j : ι), (∀ j ∈ D, f d ≤ f j) → j ∈ D → f j < f d₀ → f d < f d₀

theorem C121_2_iff : C121_2 ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C121_2; intros; apply Cyberspace.reregistration_escapes <;> assumption⟩

def C121_2_copies (C : Contract W) : Prop :=
  ∀ (b : W.Being) (P : Finset Place), (∀ c, W.lineage c = W.lineage b → W.place c ∈ P) →
    ∑ p ∈ P, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset.filter (fun c => W.place c = p), C.chance c =
      C.standing (W.lineage b)

theorem C121_2_copies_iff (C : Contract W) : C121_2_copies C ↔ True :=
  ⟨fun _ => trivial, fun _ b P hP => Cyberspace.copies_one_standing (C := C) b P hP⟩

def C121_3 (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    Lineages.ProtectsNoOne C L.competent l (L.lift l b x) b →
    ¬ C.ExAnteFreedomStrict L.competent L.lift l ∧ ¬ C.WeighedFreedomStrict L.competent L.lift l ∧
      l ∉ Contract.PaternalismRules C L bySurrender irreversible

theorem C121_3_iff (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    C121_3 C L bySurrender irreversible ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C121_3; intros; apply Cyberspace.fixed_domicile_rejected <;> assumption⟩

def C121_3_step2 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := FreedomRule C I t

theorem C121_3_step2_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C121_3_step2 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => freedomRule C I t⟩

def C121_4 (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) : Prop :=
  G.Partition pol → ∀ (k t : W.Being) (lU lH : C.Law) (jU : G.Polity) (x : G.Site), (∀ y ∈ G.hw k, pol y ≠ jU) →
    x ∈ G.hw k → Contract.HarmInBadHands C lU lH k t → lH ∈ C.feasible → ¬ C.Justified lU

theorem C121_4_iff (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) : C121_4 C G pol ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C121_4; intros; apply Cyberspace.unreached_rule_rejected <;> assumption⟩

def C121_4_conflict : Prop :=
  ∀ f₁ f₂ : ℝ, 0 < f₁ → 0 < f₂ → ∀ a : Fin 3, 0 < min f₁ f₂ ∧ min f₁ f₂ ≤ Cyberspace.conflictSanction f₁ f₂ a

theorem C121_4_conflict_iff : C121_4_conflict ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C121_4_conflict; intros; apply Cyberspace.conflict_always_sanctioned <;> assumption⟩

end A121

section A122

variable {W : World}

def C122_1 (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    Prop :=
  (∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → bySurrender l b x → irreversible l b x →
    l ∉ Contract.PaternalismRules C L bySurrender irreversible) ∧ C13_5 C

theorem C122_1_iff (C : Contract W) (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    C122_1 C L bySurrender irreversible ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ hx hs hi => Cyberspace.club_exit L hx hs hi, (C13_5_iff C).2 trivial⟩⟩

def C122_2 (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) : Prop :=
  (∀ (j : C.Level) (M : Set W.Being) (t : C.Task), C.scope j = M → C.able j t → C.affected t ⊆ M) ∧
  (G.Partition pol → ∀ j : G.Polity, (∀ x, pol x ≠ j) → ∀ b, ¬ G.Enforceable j b)

theorem C122_2_iff (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) :
    C122_2 C G pol ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ hs ha => Cyberspace.club_tasks_members hs ha,
    fun hP _ hj b => Cyberspace.Geography.club_cannot_enforce hP hj b⟩⟩

def C122_3 (C : Contract W) (κ : ℝ) (ν : W.Being → ℝ) : Prop :=
  Contract.ExactRule C (Standing.withEntity C κ ν)

theorem C122_3_iff (C : Contract W) {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : C122_3 C κ ν ↔ ∀ b, κ * ν b = 0 :=
  Cyberspace.club_no_own_standing hκ hν hy

def C122_4 (C : Contract W) : Prop :=
  ∀ {J Gd : Type} (home : W.Being → J) (best : J → Gd) (u : C.State → W.Being → Gd → ℝ) (g : Gd)
    (lclub lcen : C.Law) (b₁ b₂ : W.Being) (_s₀ : C.State), lclub ∈ C.feasible →
    (∀ s b, C.welfare lclub s b = u s b (best (home b))) → (∀ s b, C.welfare lcen s b = u s b g) →
    (∀ s b g', g' ≠ best (home b) → u s b g' < u s b (best (home b))) → best (home b₁) ≠ best (home b₂) →
    ¬ C.Justified lcen

theorem C122_4_iff (C : Contract W) : C122_4 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C122_4; intros; apply Cyberspace.clubs_beat_uniform <;> assumption⟩

end A122

section A123

variable {W : World}

def C123_1 (C : Contract W) (V : Levels C) : Prop :=
  Subsidiarity.Unable C →
    (∀ l, C.Justified l → ∀ (t : C.Task) (S R : Set W.Being), S ⊆ C.affected t → R ⊆ C.affected t →
      S ∪ R ⊆ C.scope (C.assigned l t)) ∧
    ∀ (t : C.Task) (j : C.Level) (b : W.Being), b ∈ C.affected t → b ∉ C.scope j → ¬ Contract.Decides C V t j

theorem C123_1_iff (C : Contract W) (V : Levels C) : C123_1 C V ↔ True :=
  ⟨fun _ => trivial, fun _ hU => ⟨fun _ h _ _ _ hS hR => Polities.Justified.secession_level h hU hS hR,
    fun _ _ _ hb hj => Polities.part_level_cannot_decide hb hj⟩⟩

def C123_4 (C : Contract W) (I : Institutions C) (t : ℝ) : Prop := ChecksRule C I t

theorem C123_4_iff (C : Contract W) (I : Institutions C) (t : ℝ) : C123_4 C I t ↔ True :=
  ⟨fun _ => trivial, fun _ => checksRule C I t⟩

end A123

section A124

variable {W : World}

def C124_1 (C : Contract W) (t : C.Task) (j : C.Level) (E : Finset W.Being)
    (b : W.Being) : Prop :=
  b ∈ C.electorate t j E

theorem C124_1_iff (C : Contract W) {terr : C.Level → Set Place} (hT : International.Territorial C terr) (t : C.Task)
    (j : C.Level) (E : Finset W.Being) (b : W.Being) :
    C124_1 C t j E b ↔ b ∈ E ∧ b ∈ C.affected t ∧ W.place b ∈ terr j ∧ W.party b :=
  Polities.electorate_territorial hT t j E b

def C124_2 (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (w0 : ℝ) (l lE : C.Law) (m : C.State → ℝ), (∀ b ∈ G, C.chance b = w0) → lE ∈ C.feasible →
    (∀ s, ∀ b ∈ G, C.welfare lE s b = m s) → (∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s) →
    (∀ s b, b ∉ G → C.welfare l s b = C.welfare lE s b) → (∃ s, ∃ b ∈ G, C.welfare l s b < m s) →
    C.Superior lE l ∧ ¬ C.Justified l

theorem C124_2_iff (C : Contract W) : C124_2 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C124_2; intros; apply Polities.equal_shares_superior <;> assumption⟩

def C124_3 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (b : W.Being), l' ∈ C.feasible → Contract.Unharmed C l l' b →
    (∀ s, C.welfare l s b ≤ C.welfare l' s b) → (∃ s, C.welfare l s b < C.welfare l' s b) → ¬ C.Justified l

theorem C124_3_iff (C : Contract W) : C124_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C124_3; intros; apply Polities.stateless_not_justified <;> assumption⟩

def C124_4 (C : Contract W) (L : Liberties C) : Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    Contract.Unharmed C l (L.lift l b x) b →
    (∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
    (∃ s, C.welfare l s b < C.welfare (L.lift l b x) s b) →
    ¬ C.ExAnteFreedom L.competent L.lift l ∧ ¬ Contract.WeighedFreedomStrict C L.competent L.lift l

theorem C124_4_iff (C : Contract W) (L : Liberties C) : C124_4 C L ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hx hf hu hs hg =>
    ⟨Polities.dual_ban_rejected L hx hf hu hs hg, International.ban_fails_freedom_step L hx hf hu hs⟩⟩

end A124

section A125

variable {W : World}

def C125_12 (C : Contract W) (L : Liberties C) : Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    Contract.Unharmed C l (L.lift l b x) b →
    (∀ s, ¬ L.competent s b → C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
    ¬ Contract.WeighedFreedomStrict C L.competent L.lift l

theorem C125_12_iff (C : Contract W) (L : Liberties C) : C125_12 C L ↔ True :=
  ⟨fun _ => trivial, fun _ => by unfold C125_12; intros; apply International.ban_fails_freedom_step <;> assumption⟩

open Classical in

def C125_3 (C : Contract W) (L : Liberties C) : Prop :=
  (∀ (l : C.Law) (b : W.Being) (x : W.Liberty) (τ : ℝ), ¬ C.free l b x → L.lift l b x ∈ C.feasible →
    (∀ s, C.welfare l s b ≤ C.welfare (L.lift l b x) s b) →
    (∀ T, W.gen b ≤ T → ∑ c ∈ (W.upto T).erase b,
      C.chance c * (C.expWelfare l c - C.expWelfare (L.lift l b x) c) ≤ C.chance b * τ) →
    τ ≤ C.expWelfare (L.lift l b x) b - C.expWelfare l b → ¬ Contract.WeighedFreedomStrict C L.competent L.lift l) ∧
  ∀ (lB lK : C.Law) (b : W.Being), lK ∈ C.feasible → Contract.Unharmed C lB lK b →
    (∀ s, C.welfare lB s b ≤ C.welfare lK s b) → (∃ s, C.welfare lB s b < C.welfare lK s b) → ¬ C.Justified lB

theorem C125_3_iff (C : Contract W) (L : Liberties C) : C125_3 C L ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ _ _ _ hx hf hs hfisc hg => Polities.leave_fails_weighing L hx hf hs hfisc hg,
    fun _ _ _ hK hu hs hg => Polities.charge_beats_ban hK hu hs hg⟩⟩

end A125

end Const
end Qual
end Clauses
end Lex
