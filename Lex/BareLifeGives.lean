import Lex.BareLifeFacts
import Lex.BareLifeBack
import Lex.CriminalGaps
import Lex.VeilChoices
import Lex.Migrate.FamilyW

namespace Lex.BareLifeGives

open Finset Filter Contract BareAnyTwo Lex.Migrate.ReachA
open BareLifeFacts hiding paid
open BareLifeBans (massOf massOf_nonneg)

variable {W : World} {C : Contract W}

def NobodyCharged (C : Contract W) (l' l : C.Law) : Prop :=
  ∃ (G : Finset W.Being) (spared : C.State → W.Being → Prop) (lo d : ℝ), 0 < d ∧
    (∀ s b, spared s b → C.welfare l s b ≤ lo ∧ C.welfare l s b + d ≤ C.welfare l' s b) ∧
    (∀ s b, ¬ C.welfare l' s b < C.welfare l s b) ∧ massOf C G (fun _ _ => False) * 0 < massOf C G spared * d

theorem better_gives {l l' : C.Law} (h : C.ParetoBetter l' l) : NobodyCharged C l' l := by
  classical
  obtain ⟨hle, s₀, b₀, hlt⟩ := h
  refine ⟨{b₀}, fun s b => s = s₀ ∧ b = b₀, C.welfare l s₀ b₀, C.welfare l' s₀ b₀ - C.welfare l s₀ b₀, sub_pos.2 hlt,
    fun s b hs => ?_, fun s b => not_lt.2 (hle s b), ?_⟩
  · obtain ⟨rfl, rfl⟩ := hs
    exact ⟨le_rfl, by linarith⟩
  · rw [mul_zero]
    refine mul_pos ?_ (sub_pos.2 hlt)
    unfold BareLifeBans.massOf
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun x _ => ?_) ⟨s₀, C.mem_states s₀,
      Finset.sum_pos' (fun x _ => ?_) ⟨b₀, Finset.mem_singleton_self _, ?_⟩⟩
    · exact mul_nonneg (C.weight_pos s x).le (by split_ifs <;> norm_num)
    · exact mul_nonneg (C.weight_pos s₀ x).le (by split_ifs <;> norm_num)
    · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]; exact C.weight_pos s₀ b₀

theorem nobodyCharged_superior {l l' : C.Law} (h : NobodyCharged C l' l) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨G, spared, lo, d, hd, h1, h2, h3⟩ := h
  exact many_spared_laws (pays := fun _ _ => False) hd le_rfl h1 (fun s b hlt => absurd hlt (h2 s b)) h3

theorem unreliable_gives {lT lB : C.Law} (M : RankedRules.Torture C lT lB) (hU : M.Unreliable) : NobodyCharged C lB lT :=
  better_gives (BareLifeCases.unreliable_iff.1 ⟨M, hU⟩)

theorem conductSuffices_gives {lF lK : C.Law} {b : W.Being} (h : PersonalRights.ConductSuffices C lF lK b) : NobodyCharged C lK lF :=
  better_gives (BareLifeCases.conductSuffices_better h)

theorem incapableUnion_gives {k t : W.Being} {lA lB : C.Law} (h : Family.IncapableUnion C k t lA lB) (hk : W.actor k) :
    NobodyCharged C lB lA := better_gives (BareLifeCases.incapableUnion_better h hk)

theorem lesserEvil_gives {lP lN : C.Law} {saved : C.State → W.Being} (h : Defences.LesserEvil C lP lN saved) : NobodyCharged C lN lP :=
  better_gives (BareLifeCases.lesserEvil_iff.1 ⟨saved, h⟩)

theorem spares_gives {l l' : C.Law} {d : C.State → W.Being → ℝ} (h : Contract.Spares C l l' d) : NobodyCharged C l' l :=
  better_gives (BareLifeCases.spares_iff.1 ⟨d, h⟩)

theorem sameStarts_gives {L : Contract.Ledger C} {lN lD : C.Law} {att : C.State → W.Being}
    (h : CriminalGeneral.SameStarts L lN lD att) : NobodyCharged C lD lN := better_gives (BareLifeCases.sameStarts_better h)

theorem animalConcern_gives {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ} (h : HumansOnly.AnimalConcern C lP lN cost concern)
    (hle : ∀ s b, cost s b ≤ concern s b) (hlt : ∃ s b, cost s b < concern s b) : NobodyCharged C lP lN :=
  better_gives (BareLifeBack.animal_better h hle hlt)

theorem protectsEverywhere_gives {unprot : C.Law → Prop} {lift : C.Law → C.Law} {cost concern : C.Law → C.State → W.Being → ℝ}
    (h : ConstGaps.ProtectsEverywhere C unprot lift cost concern) :
    ∀ l ∈ C.feasible, unprot l → lift l ∈ C.feasible ∧ NobodyCharged C (lift l) l := fun l hl hu =>
  let ⟨hf, hb⟩ := BareLifeCases.protects_iff.1 ⟨cost, concern, h⟩ l hl hu
  ⟨hf, better_gives hb⟩

theorem nonRival_gives {r : W.Right} (h : EqualRights.NonRival C r) {l : C.Law} (hl : l ∈ C.feasible) {b : W.Being}
    (hb : W.capable b r) (hn : ¬ C.holds l b r) : ∃ l' ∈ C.feasible, NobodyCharged C l' l := by
  obtain ⟨l', hf, h1, h2, s, h3⟩ := h.grant l hl b hb hn
  refine ⟨l', hf, better_gives ⟨fun s' c => ?_, s, b, h3⟩⟩
  by_cases hc : c = b
  · subst hc; exact h2 s'
  · exact h1 s' c hc

theorem banded_gives {lS lR : C.Law} {G : Finset W.Being}
    (ho : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b) (hnet : ∀ᶠ T in atTop, netGain C lS lR T < 0) :
    BareLifeFacts.paid C G (C.welfare lR) (C.welfare lS) (fun s b => C.welfare lS s b - C.welfare lR s b) <
      sparedSum C G (fun s b => C.welfare lS s b < C.welfare lR s b) (fun s b => C.welfare lR s b - C.welfare lS s b) := by
  classical
  obtain ⟨T, h1, h2⟩ := (hnet.and (netGain_eq_group G ho)).exists
  rw [h2] at h1
  have e : BareLifeFacts.paid C G (C.welfare lR) (C.welfare lS) (fun s b => C.welfare lS s b - C.welfare lR s b) -
      sparedSum C G (fun s b => C.welfare lS s b < C.welfare lR s b) (fun s b => C.welfare lR s b - C.welfare lS s b) =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) := by
    unfold BareLifeFacts.paid sparedSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy (C.welfare lS s b) (C.welfare lR s b) with h | h | h
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.ge), h]; ring
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring
  linarith

theorem superior_of_banded_facts {lS lR : C.Law} {lo hi : ℝ} (h : lo < hi) (hB : Banded C lS lR lo hi) {G : Finset W.Being}
    (ho : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lR s b) (hnet : ∀ᶠ T in atTop, netGain C lS lR T < 0) : C.Superior lR lS := by
  obtain ⟨h1, h2⟩ := facts_of_banded hB ho
  exact facts_superior h (fun s b hs => sub_nonneg.2 (le_of_lt hs)) (fun s b hs => ⟨(h1 s b hs).2.1, by linarith, (h1 s b hs).2.2⟩)
    h2 (banded_gives ho hnet)

theorem toll_facts {lB lP : C.Law} {G : Finset W.Being} {killed left : C.State → W.Being → Prop} {lo D : ℝ} (hD : 0 < D)
    (hK : ∀ s b, killed s b → C.welfare lP s b ≤ lo ∧ C.welfare lP s b + D ≤ C.welfare lB s b)
    (hE : ∀ s b, C.welfare lB s b < C.welfare lP s b → left s b ∧ b ∈ G ∧ lo ≤ C.welfare lB s b ∧ C.welfare lP s b ≤ C.welfare lB s b + D)
    (count : massOf C G left ≤ massOf C G killed)
    (more : massOf C G left < massOf C G killed ∨ ∃ s b, ¬ killed s b ∧ C.welfare lP s b < C.welfare lB s b) :
    RankedRules.Verdict C lB lP := by
  classical
  refine RankedRules.verdict_of_superior ?_
  rcases more with h | h
  · exact (many_spared_laws hD hD.le hK (fun s b hl => ⟨(hE s b hl).1, (hE s b hl).2.1, (hE s b hl).2.2.1, (hE s b hl).2.2.2,
      by linarith [(hE s b hl).2.2.1]⟩) (mul_lt_mul_of_pos_right h hD)).1
  · refine facts_superior_someone (G := G) (P := killed) (g := fun _ _ => D) (c := fun _ _ => D) (lo := lo) (hi := lo + D)
      (by linarith) (fun _ _ _ => hD.le) (fun s b hk => ⟨(hK s b hk).1, (hK s b hk).2, by linarith [(hK s b hk).1]⟩)
      (fun s b hl => ⟨(hE s b hl).2.1, (hE s b hl).2.2.1, (hE s b hl).2.2.2, by linarith [(hE s b hl).2.2.1]⟩) ?_ h
    refine (paid_le hD.le fun s b hl => (hE s b hl).1).trans ?_
    show _ ≤ sparedSum C G killed fun _ _ => D
    unfold sparedSum
    rw [sum_const]
    exact mul_le_mul_of_nonneg_right count hD.le

theorem deathToll_gives {lB lP : C.Law} (M : RankedRules.DeathToll C lB lP) (hm : M.lo < M.m) {G : Finset W.Being}
    (hG : ∀ s b, b ∉ G → (M.dead lB s b ↔ M.dead lP s b)) :
    (∀ s b, M.dead lP s b ∧ ¬ M.dead lB s b → C.welfare lP s b ≤ M.lo ∧ C.welfare lP s b + (M.m - M.lo) ≤ C.welfare lB s b) ∧
      (∀ s b, C.welfare lB s b < C.welfare lP s b → (M.dead lB s b ∧ ¬ M.dead lP s b) ∧ b ∈ G ∧ M.lo ≤ C.welfare lB s b ∧
        C.welfare lP s b ≤ C.welfare lB s b + (M.m - M.lo)) ∧
      massOf C G (fun s b => M.dead lB s b ∧ ¬ M.dead lP s b) ≤ massOf C G fun s b => M.dead lP s b ∧ ¬ M.dead lB s b := by
  classical
  refine ⟨fun s b h => ⟨M.deadP s b h.1, by linarith [M.deadP s b h.1, M.aliveB s b h.2]⟩, fun s b h => ?_, ?_⟩
  · have hP : ¬ M.dead lP s b := fun hd => by
      by_cases hB : M.dead lB s b
      · linarith [M.deadP s b hd, M.deadB s b hB]
      · linarith [M.deadP s b hd, M.aliveB s b hB]
    have hB : M.dead lB s b := by_contra fun hB => by linarith [M.aliveP s b hP, M.aliveB s b hB]
    exact ⟨⟨hB, hP⟩, by_contra fun hb => hP ((hG s b hb).1 hB), M.deadB s b hB, by linarith [M.aliveP s b hP, M.deadB s b hB]⟩
  · obtain ⟨T, h1, h2⟩ := (M.toll.and ((Filter.eventually_all_finset G).2 fun b _ => eventually_ge_atTop (W.gen b))).exists
    have hsub : G ⊆ W.upto T := fun b hb => W.mem_upto.2 (h2 b hb)
    have key : massOf C G (fun s b => M.dead lB s b ∧ ¬ M.dead lP s b) - massOf C G (fun s b => M.dead lP s b ∧ ¬ M.dead lB s b) =
        RankedRules.toll C M.dead lB T - RankedRules.toll C M.dead lP T := by
      unfold BareLifeBans.massOf RankedRules.toll
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans (Finset.sum_subset hsub fun b _ hb => ?_)
      · by_cases x : M.dead lB s b <;> by_cases y : M.dead lP s b <;> simp [x, y]
      · by_cases y : M.dead lP s b
        · simp [(hG s b hb).2 y, y]
        · have z : ¬ M.dead lB s b := fun x => y ((hG s b hb).1 x)
          simp [y, z]
    linarith

theorem use_nobody_harmed {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hp : Lineages.ProtectsNoOne C compt l (lift l b x) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l := by
  refine use_fails (G := {b}) (S := fun _ => False) (E := fun _ => False) (lo := 0) (d := 1) (e := 0) (c := fun _ _ => 0) hx hf
    (Finset.mem_singleton_self b) one_pos (fun _ h => h.elim) (fun s a h => absurd h (protectsNoOne_gives hp s a)) (fun _ _ => le_rfl)
    (fun _ h => h.elim) ?_
  rw [often_none fun _ => id, zero_mul, zero_mul]

theorem refuge_facts [DecidableEq W.Being] {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being}
    {x : W.Liberty} {G : Finset W.Being} {H : ℝ} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hout : ∀ s c, c ≠ b → c ∉ G → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (escapes : C.expWelfare l b + H ≤ C.expWelfare (lift l b x) b)
    (cost : ∑ c ∈ G.erase b, C.chance c * (C.expWelfare l c - C.expWelfare (lift l b x) c) ≤ C.chance b * H) :
    ¬ C.WeighedFreedomStrict compt lift l := by
  classical
  refine use_fails_weighed hx hf ?_
  set l' := lift l b x with hl'
  refine ((Filter.eventually_all_finset (insert b G)).2 fun c _ => eventually_ge_atTop (W.gen c)).mono fun T hT => ?_
  have hsub : insert b G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  have e0 : valueP C T id (C.welfare l') ≤ valueP C T id (C.judged compt l l' b) := by
    unfold Contract.valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (C.weight_pos s c).le
    show C.welfare l' s c ≤ C.judged compt l l' b s c
    unfold Contract.judged
    split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  have e1 : ∀ k : C.Law, C.value T id k = ∑ c ∈ W.upto T, C.chance c * C.expWelfare k c := fun k => by
    unfold Contract.value Contract.expWelfare
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [id_eq]; ring
  have e2 : C.value T id l' - C.value T id l = ∑ c ∈ W.upto T, C.chance c * (C.expWelfare l' c - C.expWelfare l c) := by
    rw [e1, e1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e3 : ∑ c ∈ insert b G, C.chance c * (C.expWelfare l' c - C.expWelfare l c) ≤
      ∑ c ∈ W.upto T, C.chance c * (C.expWelfare l' c - C.expWelfare l c) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ hc => mul_nonneg (C.chance_pos c).le (sub_nonneg.2 ?_)
    unfold Contract.expWelfare
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (hout s c (fun h => hc (h ▸ Finset.mem_insert_self _ _)) fun h => hc (Finset.mem_insert_of_mem h)) (C.prob_pos s).le
  have e4 : ∑ c ∈ insert b G, C.chance c * (C.expWelfare l' c - C.expWelfare l c) =
      C.chance b * (C.expWelfare l' b - C.expWelfare l b) - ∑ c ∈ G.erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
    rw [← Finset.insert_erase (Finset.mem_insert_self b G), Finset.sum_insert (Finset.notMem_erase _ _), Finset.erase_insert_eq_erase]
    have e : ∑ c ∈ G.erase b, C.chance c * (C.expWelfare l' c - C.expWelfare l c) =
        -∑ c ∈ G.erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [e]; ring
  have e5 := mul_le_mul_of_nonneg_left escapes (C.chance_pos b).le
  have e6 : C.value T id l' = valueP C T id (C.welfare l') := rfl
  linarith

theorem divorce_facts [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lM lU)
    (others : ∀ s b, b ≠ x → b ≠ y → C.welfare lM s b ≤ C.welfare lU s b)
    (holdout : ∃ s, C.welfare lM s x + C.welfare lM s y < C.welfare lU s x + C.welfare lU s y) : ¬ C.Justified lM :=
  hS.not_justified_of_pairTotal hxy others holdout

theorem divorce_facts_reach [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} {L : C.State → ℝ} {lam : ℝ} (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam) (hlU : lU ∈ C.feasible)
    (others : ∀ s b, b ≠ x → b ≠ y → C.welfare lM s b ≤ C.welfare lU s b) (hL : ∀ s, lossOf C {x, y} lM lU s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ (C.welfare lU s x + C.welfare lU s y) - (C.welfare lM s x + C.welfare lM s y))
    (hstr : ∃ s, (lam - 1) * L s < (C.welfare lU s x + C.welfare lU s y) - (C.welfare lM s x + C.welfare lM s y)) : ¬ C.Justified lM :=
  pair_reach (g := fun s => (C.welfare lU s x + C.welfare lU s y) - (C.welfare lM s x + C.welfare lM s y)) hxy hT hlam
    hlU others (fun s => by ring) hL hcov hstr

theorem divorce_total {lM lU : C.Law} {G : Finset W.Being} {P : C.State → W.Being → Prop} {g c : C.State → W.Being → ℝ}
    (hg : ∀ s b, P s b → 0 ≤ g s b) (brings : ∀ s b, P s b → C.welfare lM s b + g s b ≤ C.welfare lU s b)
    (costs : ∀ s b, C.welfare lU s b < C.welfare lM s b → b ∈ G ∧ C.welfare lM s b ≤ C.welfare lU s b + c s b)
    (total : BareLifeFacts.paid C G (C.welfare lU) (C.welfare lM) c < sparedSum C G P g) : ¬ C.Superior lM lU :=
  fun hs => not_preferred_of_total hg brings costs total hs.1

theorem admitted_gives (M : VeilChoices.Admitted) : BareLifeBack.FallsLowest M.C M.lDes M.lAnn := by
  refine ⟨M.lo, fun s b h => ((M.banded s b).2 h).1, ?_⟩
  obtain ⟨s, hs⟩ := exists_bad (C := M.C) M.exc.official
  by_contra hn
  push Not at hn
  have h1 := M.exc.bad_net s hs
  have h2 : 0 ≤ ∑ b ∈ M.G, M.C.chance b * (M.C.welfare M.lDes s b - M.C.welfare M.lAnn s b) := by
    refine Finset.sum_nonneg fun b _ => mul_nonneg (M.C.chance_pos b).le (sub_nonneg.2 (not_lt.1 fun hlt => ?_))
    exact absurd (M.deep s b hlt) (not_lt.2 (hn s b hlt))
  linarith [M.abuse_pos]

def BorneInstead (C : Contract W) (l' l : C.Law) (b : W.Being) : Prop :=
  (∀ s c, C.welfare l s c ≤ C.welfare l' s c) ∨ ∃ v : C.State → W.Being, (∀ s, v s ≠ b) ∧
    (∀ s c, c ≠ v s → c ≠ b → C.welfare l s c ≤ C.welfare l' s c) ∧
    (∀ s, (C.welfare l s (v s) ≤ C.welfare l' s (v s) ∧ C.welfare l s b ≤ C.welfare l' s b) ∨ BareLosses.Pays C l' l s (v s) b) ∧
    ∃ s, 0 < C.chance (v s) * (C.welfare l' s (v s) - C.welfare l s (v s)) + C.chance b * (C.welfare l' s b - C.welfare l s b)

theorem triage_facts {S : Set C.Law} {l : C.Law} (hj : C.JustifiedWithin S l)
    (borne : ∀ s b, ∀ l' ∈ C.feasible, l' ∈ S → C.suffering l' s b < C.suffering l s b → ¬ C.consents l s b →
      C.expWelfare l b < C.expWelfare l' b →
      (∀ b', expSuffering C l b' < expSuffering C l' b' → expSuffering C l' b' < expSuffering C l b) → BorneInstead C l' l b) :
    ∀ s b, ∀ l' ∈ C.feasible, l' ∈ S → C.suffering l' s b < C.suffering l s b →
      C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨
        ∃ b', expSuffering C l b' < expSuffering C l' b' ∧ expSuffering C l b ≤ expSuffering C l' b' := by
  intro s b l' hl' hS hlt
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := hn
  refine hj.2.2 l' hl' hS ?_
  rcases borne s b l' hl' hS hlt h1 h2 h3 with h | ⟨v, h4, h5, h6, s₁, h7⟩
  · refine superior_of_paretoBetter ⟨h, by_contra fun hc => absurd h2 (not_lt.2 ?_)⟩
    push Not at hc
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hc s b) (C.prob_pos s).le
  · exact BareLosses.pair_superior (x := v) (y := fun _ => b) h4 h5 (fun s => (h6 s).imp_right Or.inl) ⟨s₁, Or.inl h7⟩

theorem triage_facts_full {l : C.Law} (hj : C.Justified l)
    (borne : ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b → ¬ C.consents l s b →
      C.expWelfare l b < C.expWelfare l' b →
      (∀ b', expSuffering C l b' < expSuffering C l' b' → expSuffering C l' b' < expSuffering C l b) → BorneInstead C l' l b) :
    ProtectsExAnte C l := fun s b l' hl' hlt =>
  triage_facts (S := Set.univ) ⟨hj.1, Set.mem_univ l, fun k hk _ => hj.2 k hk⟩ (fun s b k hk _ => borne s b k hk) s b l' hl'
    (Set.mem_univ l') hlt

theorem triageAt_gives {l : C.Law} (hp : Suffering.TriageAt C l) {s₀ : C.State} {b : W.Being} {l' : C.Law} (hl' : l' ∈ C.feasible)
    (hlt : C.suffering l' s₀ b < C.suffering l s₀ b)
    (h3 : ∀ b', expSuffering C l b' < expSuffering C l' b' → expSuffering C l' b' < expSuffering C l b) : BorneInstead C l' l b := by
  have hsp : Suffering.Spares C l' l := ⟨hl', s₀, b, hlt⟩
  have hσ : ∀ s, C.suffering l' s b < C.suffering l s b := fun s => by
    rw [hp.stateless s s₀ b, hp.stateless_sparing l' hsp s s₀ b]; exact hlt
  have pos : ∀ s, 0 < C.suffering l s b := fun s => lt_of_le_of_lt (C.suffering_nonneg l' s b) (hσ s)
  have z : ∀ s c, c ≠ b → C.suffering l s c = 0 := fun s c hc => by
    by_contra hne
    exact hc (hp.one_victim s c b (lt_of_le_of_ne (C.suffering_nonneg l s c) (Ne.symm hne)) (pos s))
  have hG : ∀ s c, C.welfare l' s c = C.welfare l s c + C.suffering l s c - C.suffering l' s c := fun s c => by
    have h1 := hp.goods_fixed l' hsp s c
    rw [Suffering.welfare_eq_goods, Suffering.welfare_eq_goods, h1]; ring
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s₀ v
  · obtain ⟨v, hvb, hv0⟩ := hv
    have hv1 : ∀ s, 0 < C.suffering l' s v := fun s => by rw [hp.stateless_sparing l' hsp s s₀ v]; exact hv0
    have z' : ∀ s c, c ≠ v → C.suffering l' s c = 0 := fun s c hc => by
      by_contra hne
      exact hc (hp.one_victim_sparing l' hsp s c v (lt_of_le_of_ne (C.suffering_nonneg l' s c) (Ne.symm hne)) (hv1 s))
    have hless : C.suffering l' s₀ v < C.suffering l s₀ b := by
      by_contra hge
      push Not at hge
      refine absurd (h3 v (Finset.sum_lt_sum_of_nonempty ⟨s₀, C.mem_states s₀⟩ fun s _ => ?_)) (not_lt.2 ?_)
      · rw [z s v hvb]; exact mul_lt_mul_of_pos_left (hv1 s) (C.prob_pos s)
      · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
        rw [hp.stateless s s₀ b, hp.stateless_sparing l' hsp s s₀ v]; exact hge
    have hle : ∀ s, C.suffering l' s v < C.suffering l s b := fun s => by
      rw [hp.stateless s s₀ b, hp.stateless_sparing l' hsp s s₀ v]; exact hless
    have hch : C.chance b = C.chance v := hp.victims_equal l' hsp s₀ b v (pos s₀) hv0
    have ev : ∀ s, C.welfare l' s v = C.welfare l s v - C.suffering l' s v := fun s => by rw [hG s v, z s v hvb]; ring
    have eb : ∀ s, C.welfare l' s b = C.welfare l s b + C.suffering l s b := fun s => by rw [hG s b, z' s b hvb.symm]; ring
    refine Or.inr ⟨fun _ => v, fun _ => hvb, fun s c h1 h2 => by rw [hG s c, z s c h2, z' s c h1]; linarith, fun s => Or.inr ?_, s₀, ?_⟩
    · have h1 := hp.suffering_first l' hsp s b v (hle s)
      refine ⟨h1.le, by rw [eb]; linarith [pos s], ?_⟩
      rw [hch]
      refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos v).le
      have h2 : C.suffering l' s v + C.welfare l s b ≤ min (C.welfare l' s b) (C.welfare l s v) := by
        refine le_min (by rw [eb]; linarith [hle s]) ?_
        have := ev s; linarith
      have := ev s; linarith
    · show 0 < C.chance v * (C.welfare l' s₀ v - C.welfare l s₀ v) + C.chance b * (C.welfare l' s₀ b - C.welfare l s₀ b)
      rw [hch, ev, eb]
      nlinarith [C.chance_pos v]
  · push Not at hv
    refine Or.inl fun s c => ?_
    by_cases hc : c = b
    · subst hc; rw [hG]; linarith [hσ s]
    · have h1 : C.suffering l' s c = 0 := le_antisymm (by rw [hp.stateless_sparing l' hsp s s₀ c]; exact hv c hc) (C.suffering_nonneg l' s c)
      rw [hG, z s c hc, h1]; linarith

section Models

open SmallTable

def toll (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 1 then 20 else if l then (if s = 0 ∧ (b = 3 ∨ b = 4) then 0 else 9) else (if b = 2 then 0 else 9)

theorem toll_superior : (mk toll).Superior true false := by
  classical
  refine (toll_facts (C := mk toll) (lB := true) (lP := false) (G := Finset.univ) (lo := 0) (D := 9)
    (killed := fun (_ : Fin 3) (b : Fin 5) => b = 2) (left := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ (b = 3 ∨ b = 4))
    (by norm_num) (fun s b h => ?_) (fun s b h => ?_) ?_ (Or.inl ?_)).1
  · subst h
    refine ⟨?_, ?_⟩
    · show toll false s 2 ≤ 0
      norm_num [toll]
    · show toll false s 2 + 9 ≤ toll true s 2
      norm_num [toll]
  · have h' : toll true s b < toll false s b := h
    show (s = 0 ∧ (b = 3 ∨ b = 4)) ∧ b ∈ Finset.univ ∧ 0 ≤ toll true s b ∧ toll false s b ≤ toll true s b + 9
    fin_cases s <;> fin_cases b <;> first | (exfalso; revert h'; norm_num [toll]; done) | norm_num [toll]
  all_goals
    rw [mass_eq, mass_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

end Models

end Lex.BareLifeGives
