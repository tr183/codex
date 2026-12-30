import Lex.CoreOD
import Lex.StruckLift
import Lex.SmallTable

namespace Lex.OrderInForce

open Filter Contract MinCascade StruckLift CoreOD

section AnyTests

variable {α : Type*} {n : ℕ}

theorem undom_eq_iUnion_run (t : Fin n → α → Prop) (S : Set α) :
    undom (List.ofFn t) S = ⋃ σ : Equiv.Perm (Fin n), Characterization.runG S (List.ofFn (t ∘ σ)) := by
  rw [undom_ofFn_eq_undominated, ArchitectureAxioms.undominated_eq_iUnion_perm]

theorem undom_congr {t t' : Fin n → α → Prop} {S : Set α} (h : ∀ i, ∀ a ∈ S, (t i a ↔ t' i a)) :
    undom (List.ofFn t) S = undom (List.ofFn t') S := by
  have key : ∀ {t t' : Fin n → α → Prop}, (∀ i, ∀ a ∈ S, (t i a ↔ t' i a)) → ∀ a ∈ S, ∀ b ∈ S, Dom (List.ofFn t) a b → Dom (List.ofFn t') a b := by
    rintro t t' h a ha b hb ⟨h1, P, hP, hb', ha'⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    refine ⟨fun Q hQ hQa => ?_, t' i, List.mem_ofFn.2 ⟨i, rfl⟩, (h i b hb).1 hb', fun h' => ha' ((h i a ha).2 h')⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hQ
    exact (h j b hb).1 (h1 _ (List.mem_ofFn.2 ⟨j, rfl⟩) ((h j a ha).2 hQa))
  ext a
  exact ⟨fun H => ⟨H.1, fun b hb hd => H.2 b hb (key (fun i a ha => (h i a ha).symm) a H.1 b hb hd)⟩,
    fun H => ⟨H.1, fun b hb hd => H.2 b hb (key h a H.1 b hb hd)⟩⟩

theorem undom_nonempty (t : Fin n → α → Prop) {S : Set α} (hS : S.Finite) (hne : S.Nonempty) : (undom (List.ofFn t) S).Nonempty := by
  rw [undom_ofFn_eq_undominated]
  exact ArchitectureAxioms.undominated_nonempty _ hS hne

end AnyTests

section OneModel

variable {W : World} (C : Contract W)

def testsS (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ) : Fin 4 → C.Law → Prop :=
  ![SufferingTest C A S, FreedomTestS C compt, AlikeReading.RightsTestR C A, Floor C t]

noncomputable def orderGS (cap : W.Being → Prop) (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law :=
  undom (List.ofFn (testsS C (C.apgProfile cap) (JG C cap) compt t)) (JG C cap)

variable {C} {cap : W.Being → Prop} {compt : C.State → W.Being → Prop} {t : ℝ}

theorem orderGS_eq_iUnion_run : orderGS C cap compt t =
    ⋃ σ : Equiv.Perm (Fin 4), Characterization.runG (JG C cap) (List.ofFn (testsS C (C.apgProfile cap) (JG C cap) compt t ∘ σ)) :=
  undom_eq_iUnion_run _ _

theorem orderGS_eq_orderG (lift : C.Law → W.Being → W.Liberty → C.Law) (h : ∀ l ∈ JG C cap, FreedomTest C compt l → FreedomTestS C compt l) :
    orderGS C cap compt t = orderG C cap compt lift t := by
  show _ = OrderOfDecision C (C.apgProfile cap) (JG C cap) compt t
  rw [OrderOfDecision, odTests_eq_ofFn]
  refine undom_congr fun i a ha => ?_
  fin_cases i
  · exact Iff.rfl
  · exact ⟨freedomTest_of_S, h a ha⟩
  · exact Iff.rfl
  · exact Iff.rfl

theorem orderGS_eq_orderG_of_saturated (lift : C.Law → W.Being → W.Liberty → C.Law) (h : Saturated C) :
    orderGS C cap compt t = orderG C cap compt lift t :=
  orderGS_eq_orderG lift fun _ _ hF => (freedomTestS_iff_of_saturated h).2 hF

theorem orderGS_nonempty (hfin : C.feasible.Finite) (hne : (JG C cap).Nonempty) : (orderGS C cap compt t).Nonempty :=
  undom_nonempty _ (hfin.subset fun _ h => h.1) hne

end OneModel

structure Family (W : World) (L Θ : Type*) where
  C : Θ → Contract W
  law : ∀ θ, L → (C θ).Law
  F : Set L

namespace Family

variable {W : World} {L Θ : Type*} (M : Family W L Θ) (A : Set Θ) (cap : W.Being → Prop)

abbrev Prof : Type _ := ∀ θ, L → (M.C θ).State → W.Being → ℝ

noncomputable def welf : Prof M := fun θ l => (M.C θ).apgProfile cap ((M.C θ).welfare (M.law θ l))

noncomputable def suff : Prof M := fun θ l => (M.C θ).apgProfile cap (negS (M.C θ) (M.law θ l))

variable {M}

def Pref (A : Set Θ) (u : Prof M) (l l' : L) : Prop := ∀ θ ∈ A, PrefersP (M.C θ) (u θ l) (u θ l')

def Beats (A : Set Θ) (u : Prof M) (l l' : L) : Prop := Pref A u l l' ∧ ∃ θ ∈ A, SuperiorP (M.C θ) (u θ l) (u θ l')

variable {A} {u : Prof M} {l l' k : L}

theorem Beats.irrefl : ¬ Beats A u l l := fun ⟨_, _, _, h⟩ => superiorP_irrefl _ h

theorem Pref.trans (h : Pref A u l l') (h' : Pref A u l' k) : Pref A u l k := fun θ hθ =>
  ((h θ hθ).and (h' θ hθ)).mono fun _ hT φ hφ => (hT.2 φ hφ).trans (hT.1 φ hφ)

theorem Beats.trans (h : Beats A u l l') (h' : Beats A u l' k) : Beats A u l k := by
  obtain ⟨p, θ, hθ, s⟩ := h
  refine ⟨p.trans h'.1, θ, hθ, ?_⟩
  obtain ⟨_, φ, hφ, s'⟩ := s
  exact ⟨p.trans h'.1 θ hθ, φ, hφ, (s'.and (h'.1 θ hθ)).mono fun T hT => (hT.2 φ hφ).trans_lt hT.1⟩

theorem exists_unbeaten {S : Set L} (hS : S.Finite) (hne : S.Nonempty) : ∃ l ∈ S, ∀ l' ∈ S, ¬ Beats A u l' l := by
  have : Finite S := hS.to_subtype
  let r : S → S → Prop := fun a b => Beats A u a.1 b.1
  have hirr : Std.Irrefl r := ⟨fun _ => Beats.irrefl⟩
  have htr : IsTrans S r := ⟨fun _ _ _ hab hbc => hab.trans hbc⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨l₀, hl₀⟩, trivial⟩
  exact ⟨m.1, m.2, fun l' hl' hs => hm ⟨l', hl'⟩ trivial hs⟩

variable (M A)

def J : Set L := {l | l ∈ M.F ∧ ∀ l' ∈ M.F, ¬ Beats A (M.welf cap) l' l}

def Suffering (l : L) : Prop := ∀ l' ∈ M.J A cap, Beats A (M.suff cap) l' l → Pref A (M.welf cap) l l'

def order (Fr Ri Fl : L → Prop) : Set L := undom (List.ofFn ![M.Suffering A cap, Fr, Ri, Fl]) (M.J A cap)

def FreedomAll (compt : ∀ θ, (M.C θ).State → W.Being → Prop) (l : L) : Prop := ∀ θ ∈ A, FreedomTestS (M.C θ) (compt θ) (M.law θ l)

def RightsAll (l : L) : Prop := ∀ θ ∈ A, AlikeReading.RightsTestR (M.C θ) ((M.C θ).apgProfile cap) (M.law θ l)

def FloorAll (t : ℝ) (l : L) : Prop := ∀ θ ∈ A, Floor (M.C θ) t (M.law θ l)

variable {M A cap} {Fr Ri Fl : L → Prop}

theorem order_eq_iUnion_run : M.order A cap Fr Ri Fl =
    ⋃ σ : Equiv.Perm (Fin 4), Characterization.runG (M.J A cap) (List.ofFn (![M.Suffering A cap, Fr, Ri, Fl] ∘ σ)) :=
  undom_eq_iUnion_run _ _

theorem not_kept_of_beaten (hl' : l' ∈ M.F) (h : Beats A (M.welf cap) l' l) : l ∉ M.order A cap Fr Ri Fl :=
  fun hl => hl.1.2 l' hl' h

theorem order_nonempty (hF : M.F.Finite) (hne : M.F.Nonempty) : (M.J A cap).Nonempty ∧ (M.order A cap Fr Ri Fl).Nonempty := by
  obtain ⟨l, hl, h⟩ := exists_unbeaten (A := A) (u := M.welf cap) hF hne
  exact ⟨⟨l, hl, h⟩, undom_nonempty _ (hF.subset fun _ h => h.1) ⟨l, hl, h⟩⟩

theorem exists_suffering (hF : M.F.Finite) (hne : M.F.Nonempty) : ∃ l ∈ M.J A cap, M.Suffering A cap l := by
  obtain ⟨l, hl, h⟩ := exists_unbeaten (A := A) (u := M.suff cap) (S := M.J A cap) (hF.subset fun _ h => h.1) (order_nonempty (A := A) (cap := cap) (Fr := fun _ => True) (Ri := fun _ => True) (Fl := fun _ => True) hF hne).1
  exact ⟨l, hl, fun l' hl' hs => (h l' hl' hs).elim⟩

def one (C : Contract W) : Family W C.Law Unit := ⟨fun _ => C, fun _ => id, C.feasible⟩

theorem beats_one {C : Contract W} {u : Prof (one C)} {l l' : C.Law} : Beats Set.univ u l l' ↔ SuperiorP C (u () l) (u () l') :=
  ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨fun _ _ => h.1, (), trivial, h⟩⟩

theorem J_one (C : Contract W) : (one C).J Set.univ cap = JG C cap :=
  Set.ext fun _ => and_congr_right fun _ => forall₂_congr fun _ _ => not_congr beats_one

theorem order_single (C : Contract W) (compt : C.State → W.Being → Prop) (t : ℝ) :
    (one C).order Set.univ cap ((one C).FreedomAll Set.univ fun _ => compt) ((one C).RightsAll Set.univ cap) ((one C).FloorAll Set.univ t) = orderGS C cap compt t := by
  unfold order orderGS
  rw [J_one]
  refine undom_congr fun i a _ => ?_
  fin_cases i
  · show (∀ l' ∈ (one C).J Set.univ cap, _) ↔ ∀ l' ∈ JG C cap, _
    rw [J_one]
    exact forall₂_congr fun _ _ => imp_congr beats_one ⟨fun h => h () trivial, fun h _ _ => h⟩
  · exact ⟨fun h => h () trivial, fun h _ _ => h⟩
  · exact ⟨fun h => h () trivial, fun h _ _ => h⟩
  · exact ⟨fun h => h () trivial, fun h _ _ => h⟩

noncomputable abbrev model (θ : Bool) : Contract Checks.TwoOffices.world := SmallTable.mk fun (l : Bool) _ b => if b = 0 ∧ l = θ then 1 else 0

noncomputable abbrev cross : Family Checks.TwoOffices.world Bool Bool := ⟨model, fun _ => id, Set.univ⟩

theorem model_superior (θ : Bool) : (model θ).Superior θ (!θ) := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, (0 : Fin 3), (0 : Fin 5), ?_⟩
  · show (if b = 0 ∧ (!θ) = θ then (1 : ℝ) else 0) ≤ if b = 0 ∧ θ = θ then 1 else 0
    cases θ <;> simp <;> split_ifs <;> norm_num
  · show (if (0 : Fin 5) = 0 ∧ (!θ) = θ then (1 : ℝ) else 0) < if (0 : Fin 5) = 0 ∧ θ = θ then 1 else 0
    cases θ <;> simp

theorem not_model_by_model : (∀ θ : Bool, ¬ (model θ).Justified (!θ)) ∧ cross.J Set.univ (fun _ => False) = Set.univ := by
  refine ⟨fun θ h => h.2 θ trivial (model_superior θ), Set.eq_univ_of_forall fun l => ⟨trivial, fun l' _ h => ?_⟩⟩
  rcases eq_or_ne l' l with e | e
  · subst e; exact Beats.irrefl h
  · obtain rfl : l' = !l := by cases l <;> cases l' <;> first | rfl | exact absurd rfl e
    have h1 : PrefersP (model l) ((model l).welfare (!l)) ((model l).welfare l) := by
      have := h.1 l trivial
      unfold welf at this
      rwa [apgProfile_bot, apgProfile_bot] at this
    obtain ⟨_, φ, hφ, hs⟩ := model_superior l
    obtain ⟨T, hT, hT'⟩ := (hs.and h1).exists
    exact absurd (hT' φ hφ) (not_le.2 hT)

end Family

namespace Differs

open StruckLift.Twice

theorem negS_twice (l : Bool × Bool) : negS twice l = fun _ _ => 0 := by
  funext s b
  show -max (-(w l.1 b)) 0 = 0
  have : 0 ≤ w l.1 b := by unfold w; split_ifs <;> norm_num
  rw [max_eq_right (by linarith), neg_zero]

theorem orders_differ (compt : Fin 3 → Fin 5 → Prop) (lift : (Bool × Bool) → Fin 5 → Unit → Bool × Bool) :
    (false, true) ∈ orderG twice (fun _ => False) compt lift 0 ∧ (false, true) ∉ orderGS twice (fun _ => False) compt 0 := by
  have hA : twice.apgProfile (fun _ => False) = id := funext apgProfile_bot
  have hv : ∀ (T : ℕ) (φ : ℝ → ℝ) (l : Bool × Bool), twice.value T φ l = 3 * (φ 1 + 4 * φ 0) := fun T φ l => by
    show valueP twice T φ (fun _ b => w l.1 b) = _
    unfold Contract.valueP
    rw [Checks.TwoOffices.upto_eq T]
    show ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * φ (w l.1 b) = _
    obtain ⟨a, _⟩ := l
    cases a <;> simp [w, Fin.sum_univ_five] <;> ring
  have hJ : ∀ l ∈ twice.feasible, twice.JustifiedAPG (fun _ => False) l := fun l hl =>
    (justifiedAPG_bot_iff (C := twice)).2 ⟨hl, fun l' _ ⟨_, φ, _, h⟩ => by
      obtain ⟨T, hT⟩ := h.exists
      rw [hv, hv] at hT
      exact lt_irrefl _ hT⟩
  have hb : (false, true) ∈ twice.feasible := rfl
  have hf : (true, false) ∈ twice.feasible := rfl
  have suff : ∀ l, SufferingTest twice id (JG twice fun _ => False) l := fun l =>
    sufferingTest_of_const fun l' _ => by rw [negS_twice, negS_twice]
  have rights : ∀ l, AlikeReading.RightsTestR twice id l := fun l => rightsTest_of_same_holds twice fun _ _ _ _ _ => Iff.rfl
  have floor : ∀ l, Floor twice 0 l := fun l s b => by
    show 0 ≤ w l.1 b
    unfold w; split_ifs <;> norm_num
  have free : FreedomTestS twice compt (true, false) := freedomTestS_of_free fun b x => fun _ => rfl
  constructor
  · show _ ∈ OrderOfDecision twice (twice.apgProfile fun _ => False) _ compt 0
    rw [hA]
    refine ⟨hJ _ hb, fun l _ hd => ?_⟩
    obtain ⟨P, hP, _, hn⟩ := hd.2
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hn (suff _)
    · exact hn (old_test_turns_on_the_entry compt).2.1
    · exact hn (rights _)
    · exact hn (floor _)
  · intro h
    refine h.2 (true, false) (hJ _ hf) ?_
    rw [hA]
    refine ⟨fun P hP _ => ?_, FreedomTestS twice compt, List.mem_ofFn.2 ⟨1, rfl⟩, free, (old_test_turns_on_the_entry compt).2.2.2⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
    fin_cases i
    · exact suff _
    · exact free
    · exact rights _
    · exact floor _

end Differs

end Lex.OrderInForce
