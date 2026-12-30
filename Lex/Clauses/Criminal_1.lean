import Lex.Criminal
import Lex.CriminalGeneral
import Lex.PersonalRights
import Lex.SingletonsII
import Lex.Interpretation
import Lex.Transitions
import Lex.WelfareExclusionsII
import Lex.Step1Veiled
import Lex.StandardsBurdens
import Lex.CriminalProcedure

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section Pick

variable {W : World} {C : Contract W}

theorem pick2 {a b : C.Law} (hm : C.feasible = {a, b}) (hn : ¬ C.Justified b) (c : C.Law) :
    C.Justified c ↔ c = a := by
  have hb : b ∈ C.feasible := by rw [hm]; simp
  have ha : a ∈ C.feasible := by rw [hm]; simp
  have hsup : C.Superior a b := by
    by_contra h
    apply hn
    refine ⟨hb, fun l hl => ?_⟩
    rw [hm] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact h
    · exact fun hs => Contract.superior_asymm hs hs
  constructor
  · rintro ⟨hc, hc'⟩
    rw [hm] at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rfl
    · exact absurd hsup (hc' _ ha)
  · rintro rfl
    refine ⟨ha, fun l hl => ?_⟩
    rw [hm] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact fun hs => Contract.superior_asymm hs hs
    · exact Contract.superior_asymm hsup

theorem pick2_sup {a b : C.Law} (hm : C.feasible = {a, b}) (h : C.Superior a b) (c : C.Law) :
    C.Justified c ↔ c = a :=
  pick2 hm (fun hj => hj.2 a (by rw [hm]; simp) h) c

end Pick

section R1

open Lex.Criminal

variable {W : World} {C : Contract W}

def R1_1 (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being) (x : W.Liberty) (c : C.Law) :
    Prop :=
  SelfRegarding C lift l b x → OfUse C lift l b x → c = lift l b x

theorem R1_1_iff {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty}
    (hm : C.feasible = {lift l b x, l}) (hsov : ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b)
    (hsr : SelfRegarding C lift l b x) (hu : OfUse C lift l b x) (c : C.Law) :
    R1_1 lift l b x c ↔ C.Justified c := by
  have hf : lift l b x ∈ C.feasible := by rw [hm]; simp
  rw [pick2 hm (criminalizing_not_justified hsov hf hsr hu).2 c]
  exact ⟨fun h => h hsr hu, fun h _ _ => h⟩

open WelfareExclusions in

def R1_2 {ι : Type*} (s : Finset ι) (w f : ι → ℝ) : Prop := AllPrefer s w f zero

open WelfareExclusions in

def R1_2_derived {ι : Type*} (s : Finset ι) (w f DF : ι → ℝ) : Prop := AllPrefer s w (fun i => f i - DF i) zero

def R1_2_fix {ι : Type*} (s : Finset ι) (w f DF : ι → ℝ) : Prop := ∀ i ∈ s, 0 < w i → DF i ≤ f i

theorem R1_2_fix_iff {ι : Type*} (s : Finset ι) (w f DF : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    R1_2_fix s w f DF ↔ R1_2_derived s w f DF :=
  (WelfareExclusions.path_free_iff s w f DF hw).symm

theorem R1_2_gap {ι : Type*} (s : Finset ι) (w f DF : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) {i : ι} (hi : i ∈ s) (hwi : 0 < w i) (hD : f i < DF i) :
    R1_2 s w f ∧ ¬ R1_2_derived s w f DF := by
  refine ⟨?_, fun h => ?_⟩
  · have := (WelfareExclusions.path_free_iff s w f WelfareExclusions.zero hw).2
      (fun j hj _ => by simpa [WelfareExclusions.zero] using hf j hj)
    simpa [R1_2, WelfareExclusions.zero] using this
  · have := (WelfareExclusions.path_free_iff s w f DF hw).1 h i hi hwi
    linarith

def R1_4 (lGuard c : C.Law) : Prop := c = lGuard

theorem R1_4_iff (L : Contract.Ledger C) {lGuard lPunish : C.Law} (hm : C.feasible = {lGuard, lPunish})
    (hact : C.act lGuard = C.act lPunish) (hb : ∀ s b, L.burden lGuard s b ≤ L.burden lPunish s b)
    (hr : ∀ s b, L.receipt lPunish s b ≤ L.receipt lGuard s b)
    (hlt : ∃ s b, L.burden lGuard s b < L.burden lPunish s b) (c : C.Law) : R1_4 lGuard c ↔ C.Justified c :=
  (pick2 hm (CriminalProcedure.punish_incapable_not_justified L (by rw [hm]; simp) hact hb hr hlt) c).symm

def R1_5a (lB c : C.Law) : Prop := c = lB

theorem R1_5a_iff {lP lB : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lP lB k t)
    (hm : C.feasible = {lB, lP}) (c : C.Law) : R1_5a lB c ↔ C.Justified c :=
  (pick2 hm (PersonalRights.killing_rejected h (by rw [hm]; simp)) c).symm

def R1_5b (lB c : C.Law) : Prop := c = lB

theorem R1_5b_iff {lP lB : C.Law} {k b : W.Being} {dmg : C.State → Prop} (h : PersonalRights.RunsOn C lP lB k b dmg)
    (hm : C.feasible = {lB, lP}) (c : C.Law) : R1_5b lB c ↔ C.Justified c :=
  (pick2 hm (PersonalRights.substrate_damage_rejected h (by rw [hm]; simp)) c).symm

def R1_5c (lN c : C.Law) : Prop := c = lN

theorem R1_5c_iff {compt : C.State → W.Being → Prop} {altered : C.Law → C.State → W.Being → Prop}
    (V : PersonalRights.ValuesJudged C compt altered) {lA lN : C.Law} {k b : W.Being} (hk : W.actor k)
    (hm : C.feasible = {lN, lA}) (hle : ∀ s, C.welfare lA s b ≤ C.welfare lN s b)
    (hbad : ∀ s, C.bad s k → altered lA s b ∧ ¬ altered lN s b ∧ compt s b ∧ V.prior lA s b < V.after lN s b)
    (hothers : ∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lN s c) (c : C.Law) :
    R1_5c lN c ↔ C.Justified c :=
  (pick2 hm (PersonalRights.alteration_rejected V hk (by rw [hm]; simp) hle hbad hothers) c).symm

def R1_6 (lB c : C.Law) : Prop := c = lB

theorem R1_6_iff {lX lD lB : C.Law} (hm : C.feasible = {lB, lX}) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lX s b ≤ C.welfare lD s b) (c : C.Law) : R1_6 lB c ↔ C.Justified c :=
  (pick2 hm (Contract.through_another_le (by rw [hm]; simp) hsup hle) c).symm

end R1

section R7

variable {W : World} {C : Contract W}

def R7_1 (l₀ c : C.Law) : Prop := c = l₀

theorem R7_1_iff {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l l₀ : C.Law} (hr : S.Retroactive l) (hm : C.feasible = {l₀, l}) (c : C.Law) : R7_1 l₀ c ↔ C.Justified c :=
  (pick2 hm (Transitions.unpublished_sanction_not_justified hA hC hr) c).symm

def R7_2 (S : DueProcess.Sanctions C) (l c : C.Law) : Prop := c = S.prosp l

theorem R7_2_iff {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l : C.Law} {s : C.State} {b : W.Being} (ha : CriminalGeneral.Analogy S l s b)
    (hm : C.feasible = {S.prosp l, l}) (c : C.Law) : R7_2 S l c ↔ C.Justified c :=
  (pick2_sup hm (CriminalGeneral.analogy_superior hA hC ha) c).symm

def R7_3 {S : DueProcess.Sanctions C} (R : CriminalGeneral.Readings S) (l c : C.Law) : Prop := c = R.narrow l

theorem R7_3_iff {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    (R : CriminalGeneral.Readings S) {l : C.Law} (hlt : ∃ s b, S.sanction (R.narrow l) s b < S.sanction (R.wide l) s b)
    (hm : C.feasible = {R.narrow l, R.wide l}) (c : C.Law) : R7_3 R l c ↔ C.Justified c :=
  (pick2_sup hm (CriminalGeneral.lenity_superior hA hC R hlt) c).symm

def R7_4_before {lP lV : C.Law} {G : Finset W.Being} (P : CriminalGeneral.Precision C lP lV G) : Prop :=
  CriminalGeneral.wsum C G P.cost < CriminalGeneral.wsum C G P.spared

def R7_4 {lP lV : C.Law} {G : Finset W.Being} (P : CriminalGeneral.Precision C lP lV G) : Prop :=
  CriminalGeneral.wsum C G P.cost ≤ CriminalGeneral.wsum C G P.spared

def R7_4_derived (lP lV : C.Law) : Prop := ∀ᶠ T in atTop, C.value T id lV ≤ C.value T id lP

theorem R7_4_iff {lP lV : C.Law} {G : Finset W.Being} (P : CriminalGeneral.Precision C lP lV G) :
    R7_4 P ↔ R7_4_derived (C := C) lP lV :=
  P.util_iff.symm

def R7_4_fix {lP lV : C.Law} {G : Finset W.Being} (P : CriminalGeneral.Precision C lP lV G) : Prop :=
  CriminalGeneral.wsum C G P.cost ≤ CriminalGeneral.wsum C G P.spared

theorem R7_4_fix_iff {lP lV : C.Law} {G : Finset W.Being} (P : CriminalGeneral.Precision C lP lV G) :
    R7_4_fix P ↔ R7_4_derived (C := C) lP lV :=
  P.util_iff.symm

theorem R7_4_gap {lP lV : C.Law} {G : Finset W.Being} (P : CriminalGeneral.Precision C lP lV G) :
    (R7_4_before P ↔ R7_4_derived (C := C) lP lV) ↔
      CriminalGeneral.wsum C G P.cost ≠ CriminalGeneral.wsum C G P.spared := by
  rw [← R7_4_fix_iff P, R7_4_before, R7_4_fix]
  constructor
  · intro h heq
    have h' := h.2 heq.le
    rw [heq] at h'
    exact lt_irrefl _ h'
  · intro hne
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

def R7_6_derived (α κ H n : ℝ) : Prop := α * κ * H ≤ n

def R7_6 (α κ H n : ℝ) : Prop := R7_6_derived α κ H n

theorem R7_6_iff {α κ H n d : ℝ} (hd : 0 < d) : R7_6 α κ H n ↔ α * κ * H * d ≤ n * d :=
  (SingletonsII.mitior_iff hd).symm

theorem R7_6_unforeseen {κ H n : ℝ} (hn : 0 ≤ n) : R7_6 0 κ H n := by
  show 0 * κ * H ≤ n
  simpa using hn

theorem R7_6_gap (α κ H n : ℝ) : ¬ R7_6 α κ H n ↔ n < α * κ * H := not_le

end R7

section R14

open CriminalGeneral

def R14_1 (a : Act) (malice : Prop) (d : ℝ) : Prop :=
  (malice ∨ a.g ≤ a.π * a.h) ∧ (a.p * a.π * d < a.g ∨ a.p * a.π * a.A < a.g)

theorem R14_1_iff (a : Act) (malice : Prop) (d : ℝ) : R14_1 a malice d ↔ ListedA a malice d := by
  rw [R14_1, ListedA, awardDeters_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨h3, h4⟩ => ?_⟩
    rcases h2 with h | h <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    push Not at h
    exact h2 ⟨h.1, h.2⟩

end R14

section R2

variable {W : World} {C : Contract W} {R : Type}

def R2_1 (D : Lex.Criminal.DeterCase C R) (r : R) (c : C.Law) : Prop := c = D.law r

theorem R2_1_iff (D : Lex.Criminal.DeterCase C R) {r : R} (hd : D.Deters r) (hs : D.HarmSevere) (hp : D.Pays r)
    (hm : C.feasible = {D.law r, D.law D.never}) (c : C.Law) : R2_1 D r c ↔ C.Justified c :=
  (pick2_sup hm (D.superior hd hs hp) c).symm

def R2_2a (D : Lex.Criminal.DeterCase C R) (r : R) : Prop := ∀ s, D.commits r s → D.commits D.never s

theorem R2_2a_iff (D : Lex.Criminal.DeterCase C R) (r : R) : R2_2a D r ↔ D.Deters r := Iff.rfl

def R2_2b (D : Lex.Criminal.DeterCase C R) : Prop := D.wV ≤ D.wA ∧ D.wV - D.harm ≤ D.wA - D.pen

theorem R2_2b_iff (D : Lex.Criminal.DeterCase C R) : R2_2b D ↔ D.HarmSevere :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.start, h.finish⟩⟩

def R2_2c (D : Lex.Criminal.DeterCase C R) (r : R) : Prop :=
  C.chance D.offender * D.pen * D.pConv r < C.chance D.victim * D.harm * D.pPrev r

theorem R2_2c_iff (D : Lex.Criminal.DeterCase C R) (r : R) : R2_2c D r ↔ D.Pays r := Iff.rfl

end R2

section R2_4

open Step1Veiled Suffering

def R2_4_before (m n a b : ℝ) (c : Bool) : Prop := (m * a < n * b → c = true) ∧ (n * b < m * a → c = false)

def R2_4 (m n a b : ℝ) (P : Set Bool) : Prop :=
  (b ≤ a → n * b < m * a → P = {false}) ∧
  ((b < a ∧ m * a < n * b) ∨ (a < b ∧ n * b < m * a) → P = Set.univ) ∧
  (m * a = n * b → (b < a → P = {false}) ∧ (a < b → P = {true}) ∧ (a = b → P = Set.univ))

theorem tg_justified_set (M : TGData) (hyx : M.y < M.x) :
    (M.n * M.y ≤ M.m * M.x → {l | (contract M.spec).Justified l} = ({false} : Set Bool)) ∧
      (M.m * M.x < M.n * M.y → {l | (contract M.spec).Justified l} = Set.univ) :=
  ⟨fun h => M.J_false h hyx, fun h => Set.eq_univ_of_forall fun l => (M.split h hyx).1 l⟩

theorem R2_4_iff (M : TGData) (hyx : M.y < M.x) (P : Set Bool) :
    R2_4 M.m M.n M.x M.y P ↔ P = {l | (contract M.spec).Justified l} := by
  obtain ⟨h1, h2⟩ := tg_justified_set M hyx
  unfold R2_4
  constructor
  · rintro ⟨ha, hb, hc⟩
    rcases le_or_gt (M.n * M.y) (M.m * M.x) with h | h
    · rw [h1 h]
      rcases h.lt_or_eq with h' | h'
      · exact ha hyx.le h'
      · exact (hc h'.symm).1 hyx
    · rw [h2 h]
      exact hb (Or.inl ⟨hyx, h⟩)
  · intro hP
    refine ⟨fun _ h => hP.trans (h1 h.le), fun h => ?_, fun h => ⟨fun _ => hP.trans (h1 h.ge), fun h' => absurd h'
      (not_lt.2 hyx.le), fun h' => absurd h' hyx.ne'⟩⟩
    rcases h with ⟨-, h⟩ | ⟨h', -⟩
    · exact hP.trans (h2 h)
    · exact absurd h' (not_lt.2 hyx.le)

def R2_4_fix (m n a b : ℝ) (c : Bool) : Prop :=
  (m * a < n * b → c = true) ∧ (n * b < m * a → c = false) ∧ (m * a = n * b → (c = true ↔ a < b))

theorem R2_4_fix_iff (M : TGData) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x) (c : Bool) :
    R2_4_fix M.m M.n M.x M.y c ↔
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {c} := by
  obtain ⟨h1, h2⟩ := M.order_veiled ht0 htx hyx
  have hxy : ¬ M.x < M.y := not_lt.2 hyx.le
  rcases lt_or_ge ((M.m : ℝ) * M.x) (M.n * M.y) with h | h
  · rw [h1 h, Set.singleton_eq_singleton_iff]
    constructor
    · rintro ⟨ha, -, -⟩; rw [ha h]
    · intro he
      subst he
      exact ⟨fun _ => rfl, fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩
  · rw [h2 h, Set.singleton_eq_singleton_iff]
    constructor
    · rintro ⟨-, hb, he⟩
      rcases h.lt_or_eq with h' | h'
      · rw [hb h']
      · cases c
        · rfl
        · exact absurd ((he h'.symm).1 rfl) hxy
    · intro he
      subst he
      exact ⟨fun h' => absurd h' (by linarith), fun _ => rfl, fun _ => by simp [hxy]⟩

theorem R2_4_gap (m n a b : ℝ) (heq : m * a = n * b) (hba : b < a) :
    R2_4_before m n a b true ∧ ¬ R2_4_fix m n a b true := by
  refine ⟨⟨fun _ => rfl, fun h => absurd heq (ne_of_gt h)⟩, fun ⟨_, _, h⟩ => ?_⟩
  exact absurd ((h heq).1 rfl) (not_lt.2 hba.le)

end R2_4

section R3

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E]

open Lex.Criminal

def R3_2 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (δ : ℝ) : Prop :=
  PG T / (PG T + PI T) < tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) ∧
    tD (T.cost₁ φ) (T.cost₂ φ) δ (PG T) (PI T) < T.tOf φ

theorem R3_2_iff (T : DueProcess.Trial C E) {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ)
    (hδ : 0 < δ) (hG : 0 < PG T) (hI : 0 < PI T) :
    R3_2 T φ δ ↔ PG T / (PG T + PI T) < T.tOf φ := by
  have hpr : PG T / (PG T + PI T) < T.tOf φ ↔ T.cost₂ φ * PG T < T.cost₁ φ * PI T := by
    rw [DueProcess.Trial.tOf, Chooser.ratio_lt_ratio_iff (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨a, b⟩; exact a.trans b
  · intro h
    exact tD_between T h₁ h₂ hδ hG hI (hpr.1 h)

def R3_3 (T : DueProcess.Trial C E) (φ : ℝ → ℝ) (δ : ℝ) (r : Finset E) : Prop :=
  ∀ e, 0 < T.pG e + T.pI e → (e ∈ r ↔
    (T.cost₁ φ + δ / PI T) / ((T.cost₁ φ + δ / PI T) + (T.cost₂ φ + δ / PG T)) < T.post e)

theorem R3_3_iff (T : DueProcess.Trial C E) {φ : ℝ → ℝ} {δ : ℝ} (h₁ : 0 < T.cost₁ φ) (h₂ : 0 < T.cost₂ φ)
    (hδ : 0 ≤ δ) (hG : 0 < PG T) (hI : 0 < PI T) (r : Finset E) :
    R3_3 T φ δ r ↔ ∀ e, 0 < T.pG e + T.pI e → (e ∈ r ↔ e ∈ thrD T φ δ) := by
  refine forall_congr' fun e => imp_congr_right fun hp => ?_
  rw [thrD, Finset.mem_filter, netD_pos_iff T h₁ h₂ hδ hG hI hp]
  simp [tD]

end R3

section R3_5

variable {W : World} {C : Contract W} {R : Type} (D : Lex.Criminal.DeterCase C R)

def R3_5a (r' : R) (c : C.Law) : Prop := c = D.law r'

theorem R3_5a_iff (hS : StandardsBurdens.SanctionSevere D) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.victim * D.harm * (StandardsBurdens.pCommit D r' - StandardsBurdens.pCommit D r) <
      C.chance D.offender * D.pen * (D.pConv r - D.pConv r'))
    (hm : C.feasible = {D.law r', D.law r}) (c : C.Law) : R3_5a D r' c ↔ C.Justified c :=
  (pick2 hm (StandardsBurdens.floor_not_justified D hS hc hu) c).symm

def R3_5b (r : R) (c : C.Law) : Prop := c = D.law r

theorem R3_5b_iff (hS : D.HarmSevere) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.offender * D.pen * (D.pConv r - D.pConv r') <
      C.chance D.victim * D.harm * (StandardsBurdens.pCommit D r' - StandardsBurdens.pCommit D r))
    (hm : C.feasible = {D.law r, D.law r'}) (c : C.Law) : R3_5b D r c ↔ C.Justified c :=
  (pick2 hm (StandardsBurdens.ceiling_not_justified D hS hc hu) c).symm

end R3_5

end Criminal
end Clauses
end Lex
