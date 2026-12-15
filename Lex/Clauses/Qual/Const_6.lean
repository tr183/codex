import Lex.Clauses.Qual.Const_4
import Lex.Family
import Lex.Defences

namespace Lex
namespace Clauses
namespace Qual
namespace Const

section A16

variable {W : World}

def C16_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law), Contract.Harmless C D P l l' → l' ∈ C.feasible →
    ¬ C.Justified l

theorem C16_1_iff (C : Contract W) : C16_1 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hl' => h.not_justified hl'⟩

def C16_3 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lA lB : C.Law), Family.IncapableUnion C k t lA lB → W.actor k → lB ∈ C.feasible →
    ¬ C.Justified lA

theorem C16_3_iff (C : Contract W) : C16_3 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hk hB => h.not_justified hk hB⟩

def C16_4 (C : Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : Prop :=
  ∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
    lD ∈ C.feasible → bySurrender lS y z → irreversible lS y z →
    (∀ b w, bySurrender lD b w → ¬ irreversible lD b w) →
    ¬ C.Justified lS ∧ ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS ∧
      Contract.NoSurrenderEnforced C bySurrender irreversible lD ∧ (∀ b w, C.free lS b w → C.free lD b w)

theorem C16_4_iff (C : Contract W) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    C16_4 C bySurrender irreversible ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ _ _ _ h hxy hx hab hlD hby hirr hrev =>
    Family.no_barred_exit h hxy hx hab hlD hby hirr hrev⟩

def C16_6 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.GuardianCheck C k t lU lC → W.actor k → C.Superior lC lU

theorem C16_6_iff (C : Contract W) : C16_6 C ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ h hk => h.superior hk⟩

end A16

section A17

variable {W : World}

def C17_1 (C : Contract W) (D : Disapproval C) (I : Institutions C) (t : ℝ) : Prop :=
  (∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') →
    ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → I.lift l b x ∈ C.feasible →
      D.Only l (I.lift l b x) b → (∀ s, ¬ I.competent s b → C.welfare l s b ≤ C.welfare (I.lift l b x) s b) →
      l ∉ Contract.Cascade C I t

theorem C17_1_iff (C : Contract W) (D : Disapproval C) (I : Institutions C) (t : ℝ) : C17_1 C D I t ↔ True :=
  ⟨fun _ => trivial, fun _ hex _ _ _ hx hf ho hi => PersonalRights.selfRegarding_not_in_cascade D I t hex hx hf ho hi⟩

def C17_2 (C : Contract W) (I : Institutions C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) :
    Prop :=
  ∀ l, (∀ b x, C.free l b x) → C.WeighedFreedomStrict I.competent I.lift l ∧
    l ∈ Contract.PaternalismRules C I.toLiberties bySurrender irreversible

theorem C17_2_iff (C : Contract W) (I : Institutions C)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) : C17_2 C I bySurrender irreversible ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => PersonalRights.soft_measure_passes I h⟩

def C17_3 : Prop := C13_6

theorem C17_3_iff : C17_3 ↔ True := C13_6_iff

def C17_4 (C : Contract W) (compt : C.State → W.Being → Prop) : Prop :=
  ∀ (l l' : C.Law) (b c : W.Being) (s : C.State), c ≠ b → C.judged compt l l' b s c = C.welfare l' s c

theorem C17_4_iff (C : Contract W) (compt : C.State → W.Being → Prop) : C17_4 C compt ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ _ hc => PersonalRights.copies_are_others hc⟩

def C17_5 (C : Contract W) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) :
    Prop :=
  ∀ (l : C.Law) (b : W.Being) (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible →
    Lineages.ProtectsNoOne C compt l (lift l b x) b →
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l

theorem C17_5_iff (C : Contract W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : C17_5 C compt lift ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ hx hf hp => Defences.request_ban_fails hx hf hp⟩

end A17

end Const
end Qual
end Clauses
end Lex
