import Lex.OrdinalSuffering
import Lex.Sustainable

namespace Lex.OrdinalSufferingWitness

open Contract MinCascade

section Closed

variable (β : Type) [Fintype β] [Nontrivial β]

abbrev world : World where
  Being := β
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := β
  lineage b := b
  lives _ := trivial
  entity_backed _ := ⟨(exists_pair_ne β).choose, trivial⟩
  animal_sentient _ _ := trivial
  animal_not_party _ hb := by cases hb
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind _ _ _ := rfl
  finite_lineage _ := Set.toFinite _
  lineage_single _ _ h _ := h

structure Data where
  L : Type
  F : Set L
  g : L → β → ℝ
  d : L → β → ℝ
  free : L → β → Prop
  cap : ℝ
  hg : ∀ l b, 0 ≤ g l b
  hd : ∀ l b, 0 ≤ d l b
  hcap : ∀ l, ∑ b, g l b ≤ cap
  hcap0 : 0 ≤ cap

variable {β}

noncomputable abbrev closed (S : Data β) : Contract (world β) :=
  Assemble.assemble S.L S.F
    { State := β, states := Finset.univ, bad := fun s b => b = s
      some_bad := fun s => ⟨s, rfl⟩
      some_good := fun s => ⟨(exists_ne s).choose, trivial, (exists_ne s).choose_spec⟩
      bad_possible := fun b _ => ⟨⟨b, rfl⟩, ⟨(exists_ne b).choose, fun h => (exists_ne b).choose_spec h.symm⟩⟩
      animal_lower := fun _ _ hb _ => by apply le_of_lt; cases hb }
    { welfare := fun l _ b => S.g l b + 0 - S.d l b, suffering := fun l _ b => S.d l b, share := fun l _ b => S.g l b
      good := fun _ x e => x + e, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => S.cap
      regen := fun _ x => x + S.cap
      suffering_nonneg := fun l _ b => S.hd l b
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h
      use_nonneg := fun _ _ _ _ => S.hcap0
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ _ _ h => by simpa using h
      share_nonneg := fun l _ b => S.hg l b
      budget := fun l _ _ _ s _ => (Finset.sum_le_univ_sum_of_nonneg (S.hg l)).trans (S.hcap l) }
    (N := Assemble.Institutions.basic (free := fun l b _ => S.free l b))

variable (S : Data β)

theorem upto_eq (T : ℕ) : (world β).upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact (World.mem_upto (world β)).2 (Nat.zero_le T)

theorem welfare_eq (l : S.L) (s b : β) : (closed S).welfare l s b = S.g l b - S.d l b := by
  show S.g l b + 0 - S.d l b = _
  ring

theorem suffering_eq (l : S.L) (s b : β) : (closed S).suffering l s b = S.d l b := rfl

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : S.L) :
    (closed S).value T φ l = (Fintype.card β : ℝ) * ∑ b, φ (S.g l b - S.d l b) := by
  unfold Contract.value
  rw [upto_eq]
  have e : ∀ s b, (closed S).prob s * (closed S).chance b * φ ((closed S).welfare l s b) =
      φ (S.g l b - S.d l b) := fun s b => by
    rw [welfare_eq]
    show 1 * 1 * _ = _
    ring
  calc _ = ∑ _s : β, ∑ b : β, φ (S.g l b - S.d l b) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => e s b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem floor_iff (t : ℝ) (l : S.L) : Floor (closed S) t l ↔ ∀ b, t ≤ S.g l b - S.d l b := by
  constructor
  · intro h b
    have := h b b
    rwa [welfare_eq] at this
  · intro h s b
    rw [welfare_eq]
    exact h b

theorem rights (l : S.L) : RightsTest (closed S) l :=
  PairModels.rights_all fun _ _ => trivial

variable {S}

theorem lt_of_sum {φ : ℝ → ℝ} {l l' : S.L} (h : ∑ b, φ (S.g l' b - S.d l' b) < ∑ b, φ (S.g l b - S.d l b)) :
    ∀ᶠ T in Filter.atTop, (closed S).value T φ l' < (closed S).value T φ l := by
  refine Filter.Eventually.of_forall fun T => ?_
  rw [value_eq, value_eq]
  have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  exact mul_lt_mul_of_pos_left h this

theorem le_of_sum {φ : ℝ → ℝ} {l l' : S.L} (h : ∑ b, φ (S.g l' b - S.d l' b) ≤ ∑ b, φ (S.g l b - S.d l b))
    (T : ℕ) : (closed S).value T φ l' ≤ (closed S).value T φ l := by
  rw [value_eq, value_eq]
  have : (0 : ℝ) ≤ Fintype.card β := by positivity
  exact mul_le_mul_of_nonneg_left h this

end Closed

section Sole

variable {W : World} {C : Contract W}

theorem od_sole_floor {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ} {m : C.Law}
    (hm : m ∈ S) (hall : ∀ P ∈ odTests C A S compt t, P m) (honly : ∀ l ∈ S, Floor C t l → l = m) :
    OrderOfDecision C A S compt t = {m} := by
  have hF : Floor C t ∈ odTests C A S compt t := (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl)))
  ext l
  simp only [OrderOfDecision, undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hnd⟩
    by_contra hne
    exact hnd m hm ⟨fun P hP _ => hall P hP, Floor C t, hF, hall _ hF, fun hf => hne (honly l hl hf)⟩
  · rintro rfl
    exact ⟨hm, fun b _ ⟨_, P, hP, _, hPm⟩ => hPm (hall P hP)⟩

end Sole

namespace TwoReadings

abbrev B := Fin 4

abbrev ban : Bool := false
abbrev act : Bool := true

noncomputable def goods (g₁ : ℝ) (l : Bool) (b : B) : ℝ :=
  if l = ban then (if b = 0 then 8 else 10) else (if b = 0 then 10 else g₁)

noncomputable def suff (d₁ : ℝ) (l : Bool) (b : B) : ℝ := if l = act ∧ b ≠ 0 then d₁ else 0

def freeR (l : Bool) (b : B) : Prop := ¬ (l = ban ∧ b = 0)

theorem goods_nonneg {g₁ : ℝ} (h : 0 ≤ g₁) (l : Bool) (b : B) : 0 ≤ goods g₁ l b := by
  unfold goods; split_ifs <;> linarith

theorem suff_nonneg {d₁ : ℝ} (h : 0 ≤ d₁) (l : Bool) (b : B) : 0 ≤ suff d₁ l b := by
  unfold suff; split_ifs <;> linarith

theorem goods_sum_le {g₁ : ℝ} (h : g₁ ≤ 10) (l : Bool) : ∑ b, goods g₁ l b ≤ 40 := by
  simp only [Fin.sum_univ_four, goods]
  cases l <;> simp <;> linarith

noncomputable abbrev data (g₁ d₁ : ℝ) (h0 : 0 ≤ g₁) (h1 : g₁ ≤ 10) (hd : 0 ≤ d₁) : Data B where
  L := Bool
  F := Set.univ
  g := goods g₁
  d := suff d₁
  free := freeR
  cap := 40
  hg := goods_nonneg h0
  hd := suff_nonneg hd
  hcap := goods_sum_le h1
  hcap0 := by norm_num

noncomputable abbrev C (g₁ d₁ : ℝ) (h0 : 0 ≤ g₁) (h1 : g₁ ≤ 10) (hd : 0 ≤ d₁) : Contract (world B) :=
  closed (data g₁ d₁ h0 h1 hd)

noncomputable abbrev loss : Contract (world B) := C 9 0 (by norm_num) (by norm_num) le_rfl

noncomputable abbrev strict : Contract (world B) := C 10 1 (by norm_num) (by norm_num) (by norm_num)

theorem welf (g₁ d₁ : ℝ) (hg : g₁ - d₁ = 9) (l : Bool) (b : B) :
    goods g₁ l b - suff d₁ l b = (if l = ban then (if b = 0 then 8 else 10) else (if b = 0 then 10 else 9)) := by
  unfold goods suff
  cases l <;> by_cases hb : b = 0 <;> simp [hb] <;> linarith

theorem same_welfare : (∀ (l : Bool) (s b : B), loss.welfare l s b = strict.welfare l s b) ∧
    (∀ (l : Bool) (b : B) x, loss.free l b x ↔ strict.free l b x) ∧
    (∀ (l : Bool) (b : B) r, loss.holds l b r ∧ strict.holds l b r) := by
  refine ⟨fun l s b => ?_, fun _ _ _ => Iff.rfl, fun _ _ _ => ⟨trivial, trivial⟩⟩
  rw [welfare_eq, welfare_eq]
  show goods 9 l b - suff 0 l b = goods 10 l b - suff 1 l b
  rw [welf 9 0 (by norm_num), welf 10 1 (by norm_num)]

section Readings

variable {g₁ d₁ : ℝ} {h0 : 0 ≤ g₁} {h1 : g₁ ≤ 10} {hd : 0 ≤ d₁}

theorem sum_welf (hg : g₁ - d₁ = 9) (φ : ℝ → ℝ) (l : Bool) :
    ∑ b : B, φ (goods g₁ l b - suff d₁ l b) =
      if l = ban then φ 8 + 3 * φ 10 else φ 10 + 3 * φ 9 := by
  simp only [Fin.sum_univ_four, welf g₁ d₁ hg]
  cases l <;> simp <;> ring

theorem util_ban (hg : g₁ - d₁ = 9) :
    ∀ᶠ T in Filter.atTop, (C g₁ d₁ h0 h1 hd).value T id act < (C g₁ d₁ h0 h1 hd).value T id ban :=
  lt_of_sum (S := data g₁ d₁ h0 h1 hd) (by
    show ∑ b : B, id (goods g₁ act b - suff d₁ act b) < ∑ b : B, id (goods g₁ ban b - suff d₁ ban b)
    rw [sum_welf hg, sum_welf hg]; simp; norm_num)

theorem cap_act (hg : g₁ - d₁ = 9) :
    ∀ᶠ T in Filter.atTop, (C g₁ d₁ h0 h1 hd).value T (fun x => min x 9) ban <
      (C g₁ d₁ h0 h1 hd).value T (fun x => min x 9) act := by
  refine lt_of_sum (S := data g₁ d₁ h0 h1 hd) ?_
  have e1 := sum_welf hg (fun x => min x 9) ban
  have e2 := sum_welf hg (fun x => min x 9) act
  simp only at e1 e2
  show ∑ b : B, min (goods g₁ ban b - suff d₁ ban b) 9 < ∑ b : B, min (goods g₁ act b - suff d₁ act b) 9
  rw [e1, e2]; simp; norm_num

theorem justified_ban (hg : g₁ - d₁ = 9) : (C g₁ d₁ h0 h1 hd).Justified ban :=
  ⟨Set.mem_univ _, fun l' _ hs => by
    cases l'
    · exact superior_irrefl _ hs
    · exact not_superior_of_lt chooser_id (util_ban hg) hs⟩

theorem justified_act (hg : g₁ - d₁ = 9) : (C g₁ d₁ h0 h1 hd).Justified act :=
  ⟨Set.mem_univ _, fun l' _ hs => by
    cases l'
    · exact not_superior_of_lt (chooser_min 9) (cap_act hg) hs
    · exact superior_irrefl _ hs⟩

theorem floor_ban (hg : g₁ - d₁ = 9) (t : ℝ) : Floor (C g₁ d₁ h0 h1 hd) t ban ↔ t ≤ 8 := by
  rw [floor_iff]
  show (∀ b : B, t ≤ goods g₁ ban b - suff d₁ ban b) ↔ _
  simp only [welf g₁ d₁ hg]
  constructor
  · intro h; simpa using h 0
  · intro ht b; by_cases hb : b = 0 <;> simp [hb] <;> linarith

theorem floor_act (hg : g₁ - d₁ = 9) (t : ℝ) : Floor (C g₁ d₁ h0 h1 hd) t act ↔ t ≤ 9 := by
  rw [floor_iff]
  show (∀ b : B, t ≤ goods g₁ act b - suff d₁ act b) ↔ _
  simp only [welf g₁ d₁ hg]
  constructor
  · intro h; simpa using h 1
  · intro ht b; by_cases hb : b = 0 <;> simp [hb] <;> linarith

theorem sustainable_nine (hg : g₁ - d₁ = 9) : Sustainable.SustainableLevel (C g₁ d₁ h0 h1 hd) 9 :=
  Sustainable.sustainable_of_pair (a := ban) (b := act) (Set.ext fun l => by cases l <;> simp)
    (floor_ban hg) (floor_act hg) (by norm_num)

theorem exactLift_act {p : B} {x : Unit} (hx : ¬ (C g₁ d₁ h0 h1 hd).free ban p x) :
    ExactLift (C g₁ d₁ h0 h1 hd) ban p x act := by
  have hp : p = 0 := by
    by_contra hne
    exact hx (show freeR ban p from fun h => hne h.2)
  subst hp
  refine ⟨fun h => Bool.noConfusion h.1, fun c y hc => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  have hc0 : c ≠ 0 := fun h => hc ⟨h, Subsingleton.elim _ _⟩
  show freeR act c ↔ freeR ban c
  exact iff_of_true (fun h => Bool.noConfusion h.1) (fun h => hc0 h.2)

theorem provisionsComplete : ProvisionsComplete (C g₁ d₁ h0 h1 hd) := by
  intro l₁ _ l₂ _ hs
  have e : l₁ = l₂ := by
    have h := hs.free_eq 0 ()
    change freeR l₁ 0 ↔ freeR l₂ 0 at h
    cases l₁ <;> cases l₂ <;> simp_all [freeR]
  rw [e]

theorem hyps (hg : g₁ - d₁ = 9) :
    (∀ p x, ¬ (C g₁ d₁ h0 h1 hd).free ban p x → ExactLift (C g₁ d₁ h0 h1 hd) ban p x act) ∧
    (∀ p x, ¬ (C g₁ d₁ h0 h1 hd).free ban p x →
      ∀ s, (C g₁ d₁ h0 h1 hd).welfare ban s p ≤ (C g₁ d₁ h0 h1 hd).welfare act s p) ∧
    (∀ x y, (C g₁ d₁ h0 h1 hd).free act x y) ∧
    (RightsTest (C g₁ d₁ h0 h1 hd) ban ↔ RightsTest (C g₁ d₁ h0 h1 hd) act) := by
  refine ⟨fun p x hx => exactLift_act hx, fun p x hx s => ?_, fun x y => ?_, iff_of_true (rights _ _) (rights _ _)⟩
  · have hp : p = 0 := by
      by_contra hne
      exact hx (show freeR ban p from fun h => hne h.2)
    rw [welfare_eq, welfare_eq]
    show goods g₁ ban p - suff d₁ ban p ≤ goods g₁ act p - suff d₁ act p
    rw [welf g₁ d₁ hg, welf g₁ d₁ hg, hp]
    norm_num
  · show freeR act x
    exact fun h => Bool.noConfusion h.1

end Readings

theorem loss_negS : negS loss ban = negS loss act := by
  funext s x
  show -suff 0 ban x = -suff 0 act x
  simp [suff]

theorem strict_le (s x : B) : strict.suffering ban s x ≤ strict.suffering act s x := by
  show suff 1 ban x ≤ suff 1 act x
  by_cases hx : x = 0 <;> simp [suff, hx]

theorem strict_lt : ∃ s x, strict.suffering ban s x < strict.suffering act s x :=
  ⟨0, 1, by show suff 1 ban 1 < suff 1 act 1; simp [suff]⟩

theorem two_readings {compt : B → B → Prop} :
    OrderOfDecision loss id {ban, act} compt 9 = {act} ∧
      OrderOfDecision strict id {ban, act} compt 9 = {ban, act} := by
  have hgL : (9 : ℝ) - 0 = 9 := by norm_num
  have hgS : (10 : ℝ) - 1 = 9 := by norm_num
  obtain ⟨hl, hh, hfb, hR⟩ := hyps (h0 := by norm_num) (h1 := by norm_num) (hd := le_rfl) hgL
  obtain ⟨hl', hh', hfb', hR'⟩ := hyps (h0 := by norm_num) (h1 := by norm_num) (hd := by norm_num) hgS
  have tL := OrdinalSuffering.two_completions (C := loss) (compt := compt) (t := 9)
    hl (Set.mem_univ _) provisionsComplete hh (util_ban hgL) hfb hR ((floor_act hgL 9).2 le_rfl)
  have tS := OrdinalSuffering.two_completions (C := strict) (compt := compt) (t := 9)
    hl' (Set.mem_univ _) provisionsComplete hh' (util_ban hgS) hfb' hR' ((floor_act hgS 9).2 le_rfl)
  have nL : ¬ Floor loss 9 ban := fun h => by have := (floor_ban hgL 9).1 h; norm_num at this
  have nS : ¬ Floor strict 9 ban := fun h => by have := (floor_ban hgS 9).1 h; norm_num at this
  exact ⟨(tL.1 loss_negS).2 nL, (tS.2 strict_le strict_lt).2 nS⟩

theorem two_readings_low {compt : B → B → Prop} {t : ℝ} (ht : t ≤ 8) :
    OrderOfDecision loss id {ban, act} compt t = {ban, act} ∧
      OrderOfDecision strict id {ban, act} compt t = {ban} := by
  have hgL : (9 : ℝ) - 0 = 9 := by norm_num
  have hgS : (10 : ℝ) - 1 = 9 := by norm_num
  obtain ⟨hl, hh, hfb, hR⟩ := hyps (h0 := by norm_num) (h1 := by norm_num) (hd := le_rfl) hgL
  obtain ⟨hl', hh', hfb', hR'⟩ := hyps (h0 := by norm_num) (h1 := by norm_num) (hd := by norm_num) hgS
  have tL := OrdinalSuffering.two_completions (C := loss) (compt := compt) (t := t)
    hl (Set.mem_univ _) provisionsComplete hh (util_ban hgL) hfb hR ((floor_act hgL t).2 (by linarith))
  have tS := OrdinalSuffering.two_completions (C := strict) (compt := compt) (t := t)
    hl' (Set.mem_univ _) provisionsComplete hh' (util_ban hgS) hfb' hR' ((floor_act hgS t).2 (by linarith))
  exact ⟨(tL.1 loss_negS).1 ((floor_ban hgL t).2 ht), (tS.2 strict_le strict_lt).1 ((floor_ban hgS t).2 ht)⟩

end TwoReadings

namespace Settlement

open TwoReadings (B)

abbrev L := Fin 3

noncomputable def welf (l : L) (b : B) : ℝ :=
  if l = 0 then (if b = 0 then 8 else 10) else if l = 1 then (if b = 0 then 10 else 9)
  else (if b = 0 then 183 / 20 else 19 / 2)

noncomputable def suff (ds : ℝ) (l : L) (b : B) : ℝ := if l = 2 ∧ b ≠ 0 then ds else 0

noncomputable def goods (ds : ℝ) (l : L) (b : B) : ℝ := welf l b + suff ds l b

def freeS (l : L) (b : B) : Prop := ¬ (l ≠ 1 ∧ b = 0)

theorem welf_nonneg (l : L) (b : B) : 0 ≤ welf l b := by unfold welf; split_ifs <;> norm_num

theorem suff_nonneg {ds : ℝ} (h : 0 ≤ ds) (l : L) (b : B) : 0 ≤ suff ds l b := by
  unfold suff; split_ifs <;> linarith

theorem welf_le (l : L) (b : B) : welf l b ≤ 10 := by unfold welf; split_ifs <;> norm_num

theorem suff_le (ds : ℝ) (h : 0 ≤ ds) (l : L) (b : B) : suff ds l b ≤ ds := by unfold suff; split_ifs <;> linarith

theorem goods_sum_le {ds : ℝ} (h : 0 ≤ ds) (l : L) : ∑ b, goods ds l b ≤ 40 + 4 * ds := by
  simp only [Fin.sum_univ_four, goods]
  linarith [welf_le l 0, welf_le l 1, welf_le l 2, welf_le l 3, suff_le ds h l 0, suff_le ds h l 1,
    suff_le ds h l 2, suff_le ds h l 3]

noncomputable abbrev data (ds : ℝ) (h : 0 ≤ ds) : Data B where
  L := L
  F := Set.univ
  g := goods ds
  d := suff ds
  free := freeS
  cap := 40 + 4 * ds
  hg := fun l b => add_nonneg (welf_nonneg l b) (suff_nonneg h l b)
  hd := suff_nonneg h
  hcap := goods_sum_le h
  hcap0 := by linarith

noncomputable abbrev C (ds : ℝ) (h : 0 ≤ ds) : Contract (world B) := closed (data ds h)

variable {ds : ℝ} {h : 0 ≤ ds}

theorem wf (l : L) (b : B) : goods ds l b - suff ds l b = welf l b := by unfold goods; ring

theorem w_eq (l : L) (s b : B) : (C ds h).welfare l s b = welf l b := by
  rw [welfare_eq]; exact wf l b

theorem sum_welf (φ : ℝ → ℝ) (l : L) :
    ∑ b : B, φ (goods ds l b - suff ds l b) = φ (welf l 0) + 3 * φ (welf l 1) := by
  simp only [Fin.sum_univ_four, wf]
  have e2 : welf l 2 = welf l 1 := by unfold welf; simp
  have e3 : welf l 3 = welf l 1 := by unfold welf; simp
  rw [e2, e3]; ring

theorem welf_vals : welf 0 0 = 8 ∧ welf 0 1 = 10 ∧ welf 1 0 = 10 ∧ welf 1 1 = 9 ∧ welf 2 0 = 183 / 20 ∧
    welf 2 1 = 19 / 2 := by
  unfold welf; simp

theorem chooser_settle_act {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 10 + 3 * φ 9 ≤ φ (183 / 20) + 3 * φ (19 / 2) := by
  have c1 := hφ.2.2 (Set.mem_univ (9 : ℝ)) (Set.mem_univ (10 : ℝ)) (show (0 : ℝ) ≤ 17 / 20 by norm_num)
    (show (0 : ℝ) ≤ 3 / 20 by norm_num) (by norm_num)
  have c2 := hφ.2.2 (Set.mem_univ (9 : ℝ)) (Set.mem_univ (10 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at c1 c2
  have e1 : (17 / 20 : ℝ) * 9 + 3 / 20 * 10 = 183 / 20 := by norm_num
  have e2 : (1 / 2 : ℝ) * 9 + 1 / 2 * 10 = 19 / 2 := by norm_num
  rw [e1] at c1
  rw [e2] at c2
  have hm := hφ.1 (show (9 : ℝ) ≤ 10 by norm_num)
  linarith

theorem lt_welf {φ : ℝ → ℝ} {l l' : L}
    (hv : φ (welf l' 0) + 3 * φ (welf l' 1) < φ (welf l 0) + 3 * φ (welf l 1)) :
    ∀ᶠ T in Filter.atTop, (C ds h).value T φ l' < (C ds h).value T φ l :=
  lt_of_sum (S := data ds h) (by
    show ∑ b : B, φ (goods ds l' b - suff ds l' b) < ∑ b : B, φ (goods ds l b - suff ds l b)
    rw [sum_welf, sum_welf]; exact hv)

theorem settle_superior_act : (C ds h).Superior 2 1 := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := welf_vals
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => le_of_sum (S := data ds h) ?_ T, id, chooser_id,
    lt_welf (by rw [b0, b1, c0, c1]; norm_num)⟩
  show ∑ b : B, φ (goods ds 1 b - suff ds 1 b) ≤ ∑ b : B, φ (goods ds 2 b - suff ds 2 b)
  rw [sum_welf, sum_welf, b0, b1, c0, c1]
  exact chooser_settle_act hφ

theorem justified_eq : {l : L | (C ds h).Justified l} = {0, 2} := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := welf_vals
  have j0 : (C ds h).Justified 0 := ⟨Set.mem_univ _, fun l' _ hs => by
    fin_cases l'
    · exact superior_irrefl _ hs
    · exact not_superior_of_lt chooser_id (lt_welf (by norm_num [welf])) hs
    · exact not_superior_of_lt chooser_id (lt_welf (by norm_num [welf])) hs⟩
  have j2 : (C ds h).Justified 2 := ⟨Set.mem_univ _, fun l' _ hs => by
    fin_cases l'
    · refine not_superior_of_lt (chooser_min (183 / 20)) (lt_welf ?_) hs
      norm_num [welf]
    · exact not_superior_of_lt chooser_id (lt_welf (by norm_num [welf])) hs
    · exact superior_irrefl _ hs⟩
  have n1 : ¬ (C ds h).Justified 1 := fun hj => hj.2 2 (Set.mem_univ _) settle_superior_act
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases l
  · exact iff_of_true j0 (Or.inl rfl)
  · exact iff_of_false n1 (by decide)
  · exact iff_of_true j2 (Or.inr rfl)

theorem floor_iff' (t : ℝ) (l : L) : Floor (C ds h) t l ↔ t ≤ welf l 0 ∧ t ≤ welf l 1 := by
  rw [floor_iff]
  show (∀ b : B, t ≤ goods ds l b - suff ds l b) ↔ _
  simp only [wf]
  have e2 : welf l 2 = welf l 1 := by unfold welf; simp
  have e3 : welf l 3 = welf l 1 := by unfold welf; simp
  constructor
  · intro hf; exact ⟨hf 0, hf 1⟩
  · rintro ⟨h0, h1⟩ b
    fin_cases b
    · exact h0
    · exact h1
    · exact e2 ▸ h1
    · exact e3 ▸ h1

theorem sustainable_settle : Sustainable.SustainableLevel (C ds h) (183 / 20) := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := welf_vals
  refine ⟨⟨2, Set.mem_univ _, (floor_iff' _ _).2 (by rw [c0, c1]; norm_num)⟩, fun l _ t' hf => ?_⟩
  have := (floor_iff' t' l).1 hf
  fin_cases l
  · have := this.1; norm_num [welf] at this; linarith
  · have := this.2; norm_num [welf] at this; linarith
  · have := this.1; norm_num [welf] at this; linarith

theorem floor_only (l : L) (hf : Floor (C ds h) (183 / 20) l) : l = 2 := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := welf_vals
  have := (floor_iff' _ l).1 hf
  fin_cases l
  · have := this.1; norm_num [welf] at this
  · have := this.2; norm_num [welf] at this
  · rfl

theorem exactLift_eq_act {l l' : L} {p : B} {x : Unit} (hx : ¬ (C ds h).free l p x)
    (he : ExactLift (C ds h) l p x l') : l' = 1 := by
  have hp : p = 0 := by
    by_contra hne
    exact hx (show freeS l p from fun h => hne h.2)
  have hf : freeS l' p := he.frees
  by_contra hne
  exact hf ⟨hne, hp⟩

theorem freedom {compt : B → B → Prop} (l : L) (hl : l ≠ 1) : FreedomTest (C ds h) compt l := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := welf_vals
  intro p x hx l' _ he
  obtain rfl := exactLift_eq_act hx he
  have hp : p = 0 := by
    by_contra hne
    exact hx (show freeS l p from fun h => hne h.2)
  have e : judged (C ds h) compt l 1 p = (C ds h).welfare 1 := by
    funext s c
    unfold judged
    split_ifs with hc
    · rw [hc.1]
      refine max_eq_left ?_
      rw [w_eq, w_eq, hp]
      fin_cases l
      · norm_num [welf]
      · exact absurd rfl hl
      · norm_num [welf]
    · rfl
  rw [e]
  have hv : ∀ᶠ T in Filter.atTop, (C ds h).value T id 1 < (C ds h).value T id l := by
    refine lt_welf ?_
    simp only [id]
    fin_cases l
    · norm_num [welf]
    · exact absurd rfl hl
    · norm_num [welf]
  exact hv

theorem od_settle_goods {compt : B → B → Prop} :
    OrderOfDecision (C 0 le_rfl) id {l : L | (C 0 le_rfl).Justified l} compt (183 / 20) = {2} := by
  rw [justified_eq]
  refine od_sole_floor (Or.inr rfl) (fun P hP => ?_) (fun l _ hf => floor_only l hf)
  rcases (PairModels.mem_odTests _).1 hP with rfl | rfl | rfl | rfl
  · refine PairModels.suff_pass fun l' _ s x => ?_
    show suff 0 2 x ≤ suff 0 l' x
    unfold suff; split_ifs <;> norm_num
  · exact freedom 2 (by decide)
  · exact rights _ _
  · obtain ⟨-, -, -, -, c0, c1⟩ := welf_vals
    exact (floor_iff' _ _).2 (by rw [c0, c1]; norm_num)

theorem od_settle_direct (hds : 0 < ds) {compt : B → B → Prop} :
    OrderOfDecision (C ds hds.le) id {l : L | (C ds hds.le).Justified l} compt (183 / 20) = {0, 2} := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := welf_vals
  rw [justified_eq]
  have s0 : SufferingTest (C ds hds.le) id {0, 2} 0 := PairModels.suff_pass fun l' _ s x => by
    show suff ds 0 x ≤ suff ds l' x
    have := suff_nonneg hds.le l' x
    simpa [suff] using this
  have s2 : ¬ SufferingTest (C ds hds.le) id {0, 2} 2 :=
    PairModels.suff_fail (Or.inl rfl) (fun s x => by
        show suff ds 0 x ≤ suff ds 2 x
        have := suff_nonneg hds.le 2 x
        simpa [suff] using this)
      ⟨0, 1, by show suff ds 0 1 < suff ds 2 1; simp [suff]; exact hds⟩
      (PairModels.not_excused_of_util (lt_welf (by simp only [id]; rw [a0, a1, c0, c1]; norm_num)))
  have f2 : Floor (C ds hds.le) (183 / 20) 2 := (floor_iff' _ _).2 (by rw [c0, c1]; norm_num)
  have f0 : ¬ Floor (C ds hds.le) (183 / 20) 0 := fun hf => absurd (floor_only 0 hf) (by decide)
  exact PairModels.od_conflict ((PairModels.mem_odTests _).2 (Or.inl rfl))
    ((PairModels.mem_odTests _).2 (Or.inr (Or.inr (Or.inr rfl)))) s0 s2 f2 f0

end Settlement

end Lex.OrdinalSufferingWitness
