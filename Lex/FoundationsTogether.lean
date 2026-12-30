import Lex.OwnRiskByRisk
import Lex.TestsOnEachAccount
import Lex.AttackersLoss

namespace Lex.FoundationsTogether

open Finset Filter Contract MinCascade OrderInForce VeilAsPrinted OwnRiskByRisk HybridRisk

abbrev B := Fin 6

def kindT : B → Kind := ![.human, .human, .human, .human, .animal, .human]

def bodyT : B → Substrate := ![.body, .body, .body, .cyber, .body, .body]

def lineT : B → B := ![0, 1, 2, 2, 4, 5]

abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindT
  substrate := bodyT
  place _ := .earth
  gen b := if b = 5 then 1 else 0
  sentient _ := True
  party b := b ≠ 4
  actor b := b = 0 ∨ b = 1
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage := lineT
  lives := fun b => by fin_cases b <;> simp [kindT, bodyT, Kind.Lives]
  entity_backed := fun _ => ⟨0, trivial⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindT]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := by decide
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := by decide

noncomputable def standT : B → ℝ := ![1, 1, 1, 0, 1 / 4, 1]

noncomputable def chanceT : B → ℝ := ![1, 1, 1 / 2, 1 / 2, 1 / 4, 1]

abbrev St := Bool × Bool × Bool

def badT (s : St) (b : B) : Prop := b = if s.1 then 0 else 1

instance (s : St) (b : B) : Decidable (badT s b) := by unfold badT; infer_instance

inductive Law
  | bare | protect (x : Bool) | take | useBody | own
  deriving DecidableEq

open Law

inductive Act
  | owned | bodyUsed
  deriving DecidableEq

def does : Law → B → Set Act
  | useBody, b => {a | b = 0 ∧ a = .bodyUsed}
  | own, b => {a | b = 0 ∧ a = .owned}
  | _, _ => ∅

def agreed (_ : Law) (_ : B) : Prop := False

def Possible (l : Law) : Prop := ∀ b, kindT b = .human → .owned ∉ does l b ∧ (.bodyUsed ∈ does l b → agreed l b)

def harmful (θ : Fin 3) (x : Bool) : Prop := θ = if x then 0 else 1

instance (θ : Fin 3) (x : Bool) : Decidable (harmful θ x) := by unfold harmful; infer_instance

def harmed (θ : Fin 3) : Law → Prop
  | protect x => θ ≠ 2 ∧ ¬ harmful θ x
  | _ => θ ≠ 2

instance (θ : Fin 3) (l : Law) : Decidable (harmed θ l) := by cases l <;> unfold harmed <;> infer_instance

def isUse : Law → Bool
  | useBody => true
  | own => true
  | _ => false

def isProtect : Law → Bool
  | protect _ => true
  | _ => false

noncomputable def zero (k : ℝ) (l : Law) (s : St) : ℝ := (if isUse l then 7 else 8) + k + if s.2.2 then 2 else 0

noncomputable def goodsK (k : ℝ) (θ : Fin 3) (l : Law) (s : St) : B → ℝ :=
  ![zero k l s, if isProtect l then 9 else if θ = 2 ∧ l = take then 20 else 10, 6, 6, if s.2.1 then 5 else 3, if isUse l then 4 else 2]

noncomputable def goods (θ : Fin 3) (l : Law) (s : St) (b : B) : ℝ := goodsK (if s.2.1 then 2 else 0) θ l s b

noncomputable def pain (θ : Fin 3) (l : Law) (s : St) : B → ℝ :=
  ![if l = take ∧ s.1 = false then 2 else 0, if l = take ∧ s.1 = true then 2 else 0, 0, 0, if harmed θ l then 8 else 0, 0]

def gain (l : Law) (s : St) (b : B) : ℝ := if l = take ∧ badT s b then 5 else 0

theorem goods_nonneg (θ : Fin 3) (l : Law) (s : St) (b : B) : 0 ≤ goods θ l s b := by
  unfold goods goodsK zero
  fin_cases b <;> simp <;> split_ifs <;> norm_num

theorem pain_nonneg (θ : Fin 3) (l : Law) (s : St) (b : B) : 0 ≤ pain θ l s b := by
  unfold pain
  fin_cases b <;> simp <;> split_ifs <;> norm_num

theorem chanceT_pos (b : B) : 0 < chanceT b := by fin_cases b <;> norm_num [chanceT]

noncomputable abbrev veil : Assemble.Veil world where
  State := St
  states := univ
  bad := badT
  bad_actor := fun s b h => by
    unfold badT at h; rw [h]; rcases s with ⟨_ | _, _⟩ <;> simp
  some_bad := fun s => ⟨_, rfl⟩
  some_good := fun s => ⟨if s.1 then 1 else 0, by rcases s with ⟨_ | _, _⟩ <;> simp, by rcases s with ⟨_ | _, _⟩ <;> simp [badT]⟩
  bad_possible := fun b hb => by
    rcases hb with rfl | rfl
    · exact ⟨⟨(true, true, true), by simp [badT]⟩, (false, true, true), by simp [badT]⟩
    · exact ⟨⟨(false, true, true), by simp [badT]⟩, (true, true, true), by simp [badT]⟩
  chance := chanceT
  chance_pos := chanceT_pos
  standing := standT
  standing_split := fun L => by
    have e : ∀ L : B, (world.finite_lineage L).toFinset = univ.filter fun b : B => lineT b = L := fun L => by ext b; simp
    rw [e, sum_filter]
    fin_cases L <;> simp [Fin.sum_univ_six, lineT, chanceT, standT]
    norm_num
  copies_equal := by
    intro b b' h
    have h' : lineT b = lineT b' := h
    revert h'
    fin_cases b <;> fin_cases b' <;> simp [lineT, chanceT]
  persons_equal := by
    intro b b' h h'
    have k : ∀ b : B, kindT b ≠ .animal → standT (lineT b) = 1 := fun b hb => by fin_cases b <;> simp_all [kindT, lineT, standT]
    exact (k b h).trans (k b' h').symm
  animal_lower := by
    intro b b' h h'
    have h1 : kindT b = .animal := h
    have h2 : kindT b' = .human := h'
    show standT (lineT b) ≤ standT (lineT b')
    revert h1 h2
    fin_cases b <;> fin_cases b' <;> simp [kindT, lineT, standT] <;> norm_num

noncomputable abbrev acc (θ : Fin 3) : Contract world :=
  Assemble.assemble Law {l | Possible l} veil
    { welfare := fun l s b => goods θ l s b - pain θ l s b
      suffering := pain θ
      share := goods θ
      good := fun _ x _ => x
      env := fun l s _ _ => ∑ c : B, goods θ l s c
      use := fun l s _ _ => ∑ c : B, goods θ l s c
      regen := fun _ x => 2 * x
      suffering_nonneg := pain_nonneg θ
      suffering_sentient := fun _ _ _ h => absurd trivial h
      welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h
      good_mono_env := fun _ _ _ _ _ => le_rfl
      use_nonneg := fun _ _ _ _ => sum_nonneg fun _ _ => goods_nonneg θ _ _ _
      env_nonneg := fun _ _ _ _ => sum_nonneg fun _ _ => goods_nonneg θ _ _ _
      env_step := fun _ _ _ _ => by ring
      regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
      share_nonneg := goods_nonneg θ
      budget := fun _ _ _ _ g _ => sum_le_sum_of_subset_of_nonneg (subset_univ g) fun _ _ _ => goods_nonneg θ _ _ _ }
    { Action := Unit
      act := fun _ _ _ => ()
      payoffIf := fun l s b _ => goods θ l s b - pain θ l s b + gain l s b
      malice := gain
      malice_nonneg := fun l s b => by unfold gain; split_ifs <;> norm_num
      malice_good := fun l s b h => by unfold gain; exact ite_eq_right fun h' => h h'.2
      payoff_act := fun _ _ _ => rfl
      selfish := fun _ _ => True
      self_interest := fun _ _ _ _ _ _ => le_rfl
      mostly_selfish := fun b hb => veil.lt_two_mul_filter b hb _ fun _ => trivial }
    { free := fun l b _ => ¬ (b = 1 ∧ isProtect l = true) }

noncomputable abbrev fam : Family world Law (Fin 3) := ⟨acc, fun _ => id, {l | Possible l}⟩

theorem who_counts (θ : Fin 3) : (∀ b : B, kindT b = .human → (acc θ).standing (lineT b) = 1) ∧ (lineT 3 = lineT 2 ∧ (acc θ).chance (2 : B) = 1 / 2 ∧ (acc θ).chance (3 : B) = 1 / 2) ∧
    (kindT 4 = .animal ∧ (acc θ).chance (4 : B) = 1 / 4) ∧ ∀ s s', (acc θ).prob s = (acc θ).prob s' :=
  ⟨fun b hb => by
    show standT (lineT b) = 1
    revert hb
    fin_cases b <;> simp [kindT, lineT, standT], ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

def lik : Fin 3 → ℝ := ![32, 2, 1]

def A : Set (Fin 3) := believable lik 32

theorem mem_A {θ : Fin 3} : θ ∈ A ↔ θ ≠ 2 := by
  show (32 : ℝ) < 32 * lik θ ↔ _
  fin_cases θ <;> norm_num [lik]

theorem conduct_iff {θ : Fin 3} {s s' : St} : (acc θ).conduct s = (acc θ).conduct s' ↔ s.1 = s'.1 := by
  constructor
  · intro h
    have h' : badT s 0 ↔ badT s' 0 := bad_iff_of_conduct (C := acc θ) h (0 : B)
    rcases s with ⟨_ | _, _⟩ <;> rcases s' with ⟨_ | _, _⟩ <;> simp_all [badT]
  · exact fun h => conduct_eq_of_bad (C := acc θ) fun a => by
      show badT s a ↔ badT s' a
      unfold badT; rw [h]

def coins (θ : Fin 3) : Risks (acc θ) where
  R := Bool
  O := Bool
  out r s := if r then s.2.2 else s.2.1
  told s s' h1 h2 := by
    have h3 := h2 true
    have h4 := h2 false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h3 h4
    exact Prod.ext (conduct_iff.1 h1) (Prod.ext h4 h3)

def marks (θ : Fin 3) (_ : (acc θ).Law) (b : B) (r : (coins θ).R) : Prop := b = 0 ∧ r = false

noncomputable def W (θ : Fin 3) (l : Law) (s : St) (b : B) : ℝ := goodsK 1 θ l s b - pain θ l s b

theorem cell {θ : Fin 3} {l : Law} (s s' : St) : key (coins θ) (marks θ l) (0 : B) s' = key (coins θ) (marks θ l) (0 : B) s ↔ s'.1 = s.1 ∧ s'.2.2 = s.2.2 := by
  rw [cell_iff, conduct_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h r hr => ?_⟩
  · simpa [coins] using h true (by simp [marks])
  · have : r = true := by
      rcases r with _ | _
      · exact absurd ⟨rfl, rfl⟩ hr
      · rfl
    subst this
    simpa [coins] using h

theorem averaged_add (θ : Fin 3) (l : Law) (h : Bool → B → ℝ) (s : St) (b : B) :
    byRisk (coins θ) (marks θ l) (fun s b => (acc θ).welfare l s b + h s.1 b) s b = W θ l s b + h s.1 b := by
  classical
  by_cases hb : b = 0
  · subst hb
    have h1 : (∑ a ∈ (acc θ).states with key (coins θ) (marks θ l) (0 : B) a = key (coins θ) (marks θ l) (0 : B) s, (acc θ).prob a * ((acc θ).welfare l a (0 : B) + h a.1 0)) =
        ∑ a : St, if a.1 = s.1 ∧ a.2.2 = s.2.2 then (1 : ℝ) * (goods θ l a 0 - pain θ l a 0 + h a.1 0) else 0 := by
      rw [sum_filter]
      exact sum_congr rfl fun a _ => if_congr (cell s a) rfl rfl
    have h2 : (∑ a ∈ (acc θ).states with key (coins θ) (marks θ l) (0 : B) a = key (coins θ) (marks θ l) (0 : B) s, (acc θ).prob a) =
        ∑ a : St, if a.1 = s.1 ∧ a.2.2 = s.2.2 then (1 : ℝ) else 0 := by
      rw [sum_filter]
      exact sum_congr rfl fun a _ => if_congr (cell s a) rfl rfl
    unfold byRisk cmean
    refine (congrArg₂ (· / ·) (Eq.trans (by congr!) h1) (Eq.trans (by congr!) h2)).trans ?_
    obtain ⟨i, x, y⟩ := s
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, goods, W, goodsK, zero, pain]
    cases i <;> cases y <;> simp <;> ring
  · rw [byRisk_of_not fun r hr => hb hr.1]
    show goods θ l s b - pain θ l s b + h s.1 b = _
    unfold W goods goodsK
    fin_cases b <;> simp_all

theorem averaged (θ : Fin 3) (l : Law) : welfareBy (coins θ) (marks θ) l = W θ l := by
  funext s b
  have := averaged_add θ l (fun _ _ => 0) s b
  simp only [add_zero] at this
  exact this

theorem averaged_pain (θ : Fin 3) (l : Law) (s : St) (b : B) : sufferingBy (coins θ) (marks θ) l s b = -pain θ l s b := by
  unfold sufferingBy
  refine (unmarked_kept (C := acc θ) (fun s s' h h2 => ?_) s).trans rfl
  show -pain θ l s b = -pain θ l s' b
  have h1 := conduct_iff.1 h
  unfold pain
  rw [h1]

noncomputable def tot (v : St → B → ℝ) : ℝ := ∑ s : St, ∑ b : B, chanceT b * v s b

theorem value_eq (θ : Fin 3) {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (v : St → B → ℝ) : valueP (acc θ) T φ v = ∑ s : St, ∑ b : B, chanceT b * φ (v s b) := by
  unfold Contract.valueP
  have e : world.upto T = univ := by
    ext b
    simp only [mem_univ, iff_true]
    refine (World.mem_upto world).2 ?_
    show (if b = 5 then 1 else 0) ≤ T
    split_ifs <;> omega
  rw [e]
  refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
  show (1 : ℝ) * chanceT b * φ _ = _
  rw [one_mul]

variable {θ : Fin 3} {u v : St → B → ℝ}

theorem prefers (h : ∀ s b, v s b ≤ u s b) : PrefersP (acc θ) u v := (eventually_ge_atTop 1).mono fun T hT φ hφ => by
  rw [value_eq θ hT, value_eq θ hT]
  exact sum_le_sum fun s _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (chanceT_pos b).le

theorem not_prefers (h : tot u < tot v) : ¬ PrefersP (acc θ) u v := fun hp => by
  obtain ⟨T, hT, h1⟩ := ((eventually_ge_atTop 1).and hp).exists
  have := h1 id chooser_id
  rw [value_eq θ hT, value_eq θ hT] at this
  exact absurd this (not_le.2 h)

theorem superior_of (hp : PrefersP (acc θ) u v) (h : tot v < tot u) : SuperiorP (acc θ) u v :=
  ⟨hp, id, chooser_id, (eventually_ge_atTop 1).mono fun T hT => by rw [value_eq θ hT, value_eq θ hT]; exact h⟩

theorem not_superior (h : ∀ s b, v s b ≤ u s b) : ¬ SuperiorP (acc θ) v u := fun hs =>
  let ⟨φ, hφ, hT⟩ := hs.2
  let ⟨_, h1, h2⟩ := (hT.and (prefers (θ := θ) h)).exists
  absurd h1 (not_lt.2 (h2 φ hφ))

local macro "table" : tactic => `(tactic| (simp [tot, W, goods, goodsK, zero, pain, gain, chanceT, badT, harmed, harmful, isUse, isProtect, Fintype.sum_prod_type, Fin.sum_univ_six] <;> norm_num))

theorem possible_iff (l : Law) : Possible l ↔ l ≠ useBody ∧ l ≠ own := by
  constructor
  · rintro h
    constructor
    · rintro rfl; exact (h 0 rfl).2 ⟨rfl, rfl⟩
    · rintro rfl; exact (h 0 rfl).1 ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩ b -
    cases l <;> simp_all [does]

noncomputable abbrev left : Set Law := pageLeft fam A coins marks

noncomputable abbrev kept (able : ∀ θ, (acc θ).State → B → Prop) : Set Law := pageOrder fam A coins marks able (-5)

noncomputable abbrev ask (able : ∀ θ, (acc θ).State → B → Prop) (θ : Fin 3) (i : Fin 4) (l : Law) : Prop := pageTests fam A coins marks able (-5) θ i l

def home (x : Bool) : Fin 3 := if x then 0 else 1

theorem home_mem (x : Bool) : home x ∈ A := mem_A.2 (by cases x <;> decide)

theorem mem_left_of {l : Law} (hl : Possible l) (h : ∀ l', Possible l' → l' ≠ l → ∃ θ ∈ A, tot (W θ l') < tot (W θ l)) : l ∈ left := by
  refine ⟨hl, fun l' hl' hb => ?_⟩
  by_cases e : l' = l
  · subst e
    obtain ⟨_, θ, _, hs⟩ := hb
    exact CoreOD.superiorP_irrefl _ hs
  · obtain ⟨θ, hθ, ht⟩ := h l' hl' e
    have := hb.1 θ hθ
    simp only [averaged] at this
    exact not_prefers ht this

theorem protect_left (x : Bool) : protect x ∈ left := by
  refine mem_left_of ((possible_iff _).2 (by simp)) fun l' hl' hne => ⟨home x, home_mem x, ?_⟩
  rw [possible_iff] at hl'
  cases x <;> rcases l' with _ | (_ | _) | _ | _ | _ <;> simp_all [home] <;> table

theorem bare_left : bare ∈ left := by
  refine mem_left_of ((possible_iff _).2 (by simp)) fun l' hl' hne => ?_
  rw [possible_iff] at hl'
  rcases l' with _ | (_ | _) | _ | _ | _
  · exact absurd rfl hne
  · exact ⟨0, mem_A.2 (by decide), by table⟩
  · exact ⟨1, mem_A.2 (by decide), by table⟩
  · exact ⟨0, mem_A.2 (by decide), by table⟩
  · exact absurd rfl hl'.1
  · exact absurd rfl hl'.2

theorem bare_beats_take {θ : Fin 3} (hθ : θ ∈ A) : SuperiorP (acc θ) (W θ bare) (W θ take) := by
  have h2 := mem_A.1 hθ
  refine superior_of (prefers fun s b => ?_) ?_
  · obtain ⟨i, x, y⟩ := s
    unfold W goodsK zero pain harmed isUse isProtect
    fin_cases b <;> cases i <;> simp [h2]
  · fin_cases θ
    · table
    · table
    · exact absurd rfl h2

theorem take_not_left : take ∉ left := fun h => by
  refine h.2 bare ((possible_iff _).2 (by simp)) ⟨fun θ hθ => ?_, 0, mem_A.2 (by decide), ?_⟩
  · simp only [averaged]; exact (bare_beats_take hθ).1
  · simp only [averaged]; exact bare_beats_take (mem_A.2 (by decide))

theorem left_eq : left = {bare, protect true, protect false} := by
  ext l
  constructor
  · intro h
    have hp := (possible_iff l).1 h.1
    rcases l with _ | (_ | _) | _ | _ | _
    · simp
    · simp
    · simp
    · exact absurd h take_not_left
    · exact absurd rfl hp.1
    · exact absurd rfl hp.2
  · rintro (rfl | rfl | rfl)
    exacts [bare_left, protect_left _, protect_left _]

theorem welfare_ge (θ : Fin 3) (l : Law) (s : St) (b : B) : -5 ≤ goods θ l s b - pain θ l s b := by
  obtain ⟨i, y, z⟩ := s
  unfold goods goodsK zero pain
  fin_cases b <;> simp <;> (try split_ifs) <;> norm_num

theorem floor_met (l : Law) : fam.FloorAll A (-5) l := fun θ _ s b => welfare_ge θ l s b

theorem protect_freedom (x : Bool) (able : St → B → Prop) : StruckLift.FreedomTestS (acc (home x)) able (protect x) := by
  classical
  intro b y hb l' hl' hlift
  have hb1 : b = 1 := (not_not.1 hb).1
  subst hb1
  have hf : ¬ (isProtect l' = true) := by
    obtain ⟨e, he, hs⟩ := hlift
    intro hc
    exact (hs.free 1 y).1 he.frees ⟨rfl, hc⟩
  have hp := (possible_iff l').1 hl'
  refine (eventually_ge_atTop 1).mono fun T hT => ?_
  have e : (acc (home x)).value T id (protect x) = tot fun s b => goods (home x) (protect x) s b - pain (home x) (protect x) s b :=
    value_eq (home x) hT id (fun s b => goods (home x) (protect x) s b - pain (home x) (protect x) s b)
  rw [e, value_eq _ hT]
  refine lt_of_le_of_lt (b := tot fun s c => if c = 1 then max (goods (home x) l' s c - pain (home x) l' s c) (goods (home x) (protect x) s c - pain (home x) (protect x) s c)
      else goods (home x) l' s c - pain (home x) l' s c) ?_ ?_
  · refine sum_le_sum fun s _ => sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (chanceT_pos c).le
    simp only [id, Contract.judged]
    by_cases h1 : c = 1
    · subst h1
      rw [ite_eq_left rfl]
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    · rw [ite_eq_right h1]
      split_ifs with h
      · exact absurd h.1 h1
      · exact le_rfl
  · rcases l' with _ | z | _ | _ | _
    · cases x <;> simp [home] <;> table
    · exact absurd rfl hf
    · cases x <;> simp [home] <;> table
    · exact absurd rfl hp.1
    · exact absurd rfl hp.2

theorem no_pain (x : Bool) (s : St) (b : B) : pain (home x) (protect x) s b = 0 := by
  unfold pain
  fin_cases b <;> cases x <;> simp [home, harmed, harmful]

theorem protect_passes (x : Bool) (able : ∀ θ, (acc θ).State → B → Prop) (i : Fin 4) :
    ask able (home x) i (protect x) := by
  fin_cases i
  · intro l' _ hs
    refine (not_superior (θ := home x) (u := sufferingBy (coins (home x)) (marks (home x)) (protect x)) (fun s b => ?_) hs).elim
    rw [averaged_pain, averaged_pain, no_pain]
    linarith [pain_nonneg (home x) l' s b]
  · exact protect_freedom x _
  · exact fun _ _ _ _ _ _ => Iff.rfl
  · exact floor_met _

theorem protect_kept (able : ∀ θ, (acc θ).State → B → Prop) (x : Bool) : protect x ∈ kept able := by
  refine mem_keptOnEach.2 ⟨home x, home_mem x, protect_left x, fun l' _ hd => ?_⟩
  obtain ⟨-, P, hP, -, hn⟩ := hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
  exact hn (protect_passes x able i)

theorem bare_fails (x : Bool) (able : ∀ θ, (acc θ).State → B → Prop) :
    ¬ ask able (home x) 0 bare := fun h => by
  have h : testsBy (coins (home x)) (marks (home x)) (id '' left) (able (home x)) (-5) 0 bare := h
  have h' := h (protect x) ⟨_, protect_left x, rfl⟩ (superior_of (prefers fun s b => ?_) ?_)
  · have := h'.1
    rw [averaged, averaged] at this
    refine not_prefers ?_ this
    cases x <;> simp only [home] <;> table
  · rw [averaged_pain, averaged_pain, no_pain]
    linarith [pain_nonneg (home x) bare s b]
  · simp only [tot, averaged_pain, no_pain]
    cases x <;> simp only [home] <;> table

theorem bare_not_kept (able : ∀ θ, (acc θ).State → B → Prop) : bare ∉ kept able := fun h => by
  obtain ⟨θ, hθ, -, hn⟩ := mem_keptOnEach.1 h
  obtain ⟨x, rfl⟩ : ∃ x, home x = θ := by
    have := mem_A.1 hθ
    fin_cases θ
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩, absurd rfl this]
  refine hn (protect x) (protect_left x) ⟨fun P hP _ => ?_, _, List.mem_ofFn.2 ⟨0, rfl⟩, protect_passes x able 0, bare_fails x able⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hP
  exact protect_passes x able i

theorem kept_eq (able : ∀ θ, (acc θ).State → B → Prop) : kept able = {protect true, protect false} := by
  ext l
  constructor
  · intro h
    have h1 : l ∈ left := h.1
    rw [left_eq] at h1
    rcases h1 with rfl | h1
    · exact absurd h (bare_not_kept able)
    · exact h1
  · rintro (rfl | rfl)
    exacts [protect_kept able _, protect_kept able _]

theorem floor_level : (∀ l, Possible l → fam.FloorAll A (-5) l) ∧ ∀ l, Possible l → ∀ t, fam.FloorAll A t l → t ≤ -5 := by
  refine ⟨fun l _ => floor_met l, fun l hl t h => ?_⟩
  have h0 : t ≤ goods 0 l (true, false, true) 4 - pain 0 l (true, false, true) 4 := h 0 (mem_A.2 (by decide)) (true, false, true) (4 : B)
  have h1 : t ≤ goods 1 l (true, false, true) 4 - pain 1 l (true, false, true) 4 := h 1 (mem_A.2 (by decide)) (true, false, true) (4 : B)
  have := (possible_iff l).1 hl
  rcases l with _ | (_ | _) | _ | _ | _
  · norm_num [goods, goodsK, pain, harmed] at h0; exact h0
  · norm_num [goods, goodsK, pain, harmed, harmful] at h0; exact h0
  · norm_num [goods, goodsK, pain, harmed, harmful] at h1; exact h1
  · norm_num [goods, goodsK, pain, harmed] at h0; exact h0
  · exact absurd rfl this.1
  · exact absurd rfl this.2

theorem home_guarantees (x : Bool) (s : St) (b : B) : 2 ≤ (acc (home x)).welfare (protect x) s b := by
  show 2 ≤ goods (home x) (protect x) s b - pain (home x) (protect x) s b
  obtain ⟨i, y, z⟩ := s
  unfold goods goodsK zero pain
  fin_cases b <;> cases x <;> cases y <;> cases z <;> simp [home, harmed, harmful, isUse, isProtect] <;> norm_num

theorem use_beats_bare {l : Law} (hl : l = useBody ∨ l = own) (θ : Fin 3) : SuperiorP (acc θ) (W θ l) (W θ bare) := by
  have key : ∀ φ : ℝ → ℝ, Chooser φ → ∀ z : ℝ, 5 ≤ z → φ z + φ 2 ≤ φ (z - 1) + φ 4 := fun φ hφ z hz => by
    have h1 : φ (z - 1) ≥ φ z + φ 2 - φ 3 := by
      have hz0 : (0 : ℝ) < z - 2 := by linarith
      have a := hφ.2.2 (Set.mem_univ z) (Set.mem_univ (2 : ℝ)) (div_nonneg (by linarith) hz0.le : (0 : ℝ) ≤ (z - 3) / (z - 2)) (by positivity : (0 : ℝ) ≤ 1 / (z - 2)) (by field_simp; ring)
      have b := hφ.2.2 (Set.mem_univ z) (Set.mem_univ (2 : ℝ)) (by positivity : (0 : ℝ) ≤ 1 / (z - 2)) (div_nonneg (by linarith) hz0.le : (0 : ℝ) ≤ (z - 3) / (z - 2)) (by field_simp; ring)
      simp only [smul_eq_mul] at a b
      rw [show (z - 3) / (z - 2) * z + 1 / (z - 2) * 2 = z - 1 by field_simp; ring] at a
      rw [show 1 / (z - 2) * z + (z - 3) / (z - 2) * 2 = 3 by field_simp; ring] at b
      have c : (z - 3) / (z - 2) + 1 / (z - 2) = 1 := by field_simp; ring
      have d : ((z - 3) / (z - 2) + 1 / (z - 2)) * (φ z + φ 2) = φ z + φ 2 := by rw [c, one_mul]
      generalize (z - 3) / (z - 2) = p at a b d
      generalize 1 / (z - 2) = q at a b d
      nlinarith
    have h2 : φ 3 ≤ φ 4 := hφ.1 (by norm_num)
    linarith
  refine superior_of ((eventually_ge_atTop 1).mono fun T hT φ hφ => ?_) ?_
  · rw [value_eq θ hT, value_eq θ hT]
    refine sum_le_sum fun s _ => ?_
    obtain ⟨i, x, y⟩ := s
    have k1 := key φ hφ 9 (by norm_num)
    have k2 := key φ hφ 11 (by norm_num)
    norm_num at k1 k2
    rcases hl with rfl | rfl <;> cases y <;> simp [Fin.sum_univ_six, W, goodsK, zero, pain, chanceT, isUse, isProtect, harmed] <;> norm_num <;> linarith
  · rcases hl with rfl | rfl <;> fin_cases θ <;> table

theorem bar_works : bare ∈ left ∧ bare ∉ pageLeft { fam with F := Set.univ } A coins marks := by
  refine ⟨bare_left, fun h => h.2 useBody trivial ⟨fun θ _ => ?_, 0, mem_A.2 (by decide), ?_⟩⟩
  · show PrefersP (acc θ) (welfareBy (coins θ) (marks θ) useBody) (welfareBy (coins θ) (marks θ) bare)
    rw [averaged, averaged]; exact (use_beats_bare (Or.inl rfl) θ).1
  · show SuperiorP (acc 0) (welfareBy (coins 0) (marks 0) useBody) (welfareBy (coins 0) (marks 0) bare)
    rw [averaged, averaged]; exact use_beats_bare (Or.inl rfl) 0

theorem edge_works : 32 * lik 2 = lik 0 ∧ (2 : Fin 3) ∉ A ∧ take ∉ left ∧ take ∈ pageLeft fam Set.univ coins marks := by
  refine ⟨by norm_num [lik], fun h => mem_A.1 h rfl, take_not_left, (possible_iff _).2 (by simp), fun l' hl' hb => ?_⟩
  have hp := (possible_iff l').1 hl'
  have h := hb.1 2 trivial
  simp only [averaged] at h
  rcases l' with _ | (_ | _) | _ | _ | _
  · exact not_prefers (by table) h
  · exact not_prefers (by table) h
  · exact not_prefers (by table) h
  · obtain ⟨_, θ, _, hs⟩ := hb
    exact CoreOD.superiorP_irrefl _ hs
  · exact absurd rfl hp.1
  · exact absurd rfl hp.2

theorem gain_works : (∀ θ s, (acc θ).malice take s (if s.1 then 0 else 1) = 5) ∧ take ∉ left ∧
    ∀ l', Possible l' → ¬ Family.Beats (M := fam) A (fun θ k => byRisk (coins θ) (marks θ k) (fun s b => (acc θ).welfare k s b + (acc θ).malice k s b)) l' take := by
  refine ⟨fun θ s => by show gain take s _ = 5; simp [gain, badT], take_not_left, fun l' hl' hb => ?_⟩
  have e : ∀ θ k, byRisk (coins θ) (marks θ k) (fun s b => (acc θ).welfare k s b + (acc θ).malice k s b) = fun s b => W θ k s b + gain k s b := fun θ k => by
    funext s b
    exact averaged_add θ k (fun i b => gain k (i, true, true) b) s b
  have hp := (possible_iff l').1 hl'
  have h := hb.1 0 (mem_A.2 (by decide))
  simp only [e] at h
  rcases l' with _ | (_ | _) | _ | _ | _
  · exact not_prefers (by table) h
  · exact not_prefers (by table) h
  · exact not_prefers (by table) h
  · obtain ⟨_, θ, _, hs⟩ := hb
    exact CoreOD.superiorP_irrefl _ hs
  · exact absurd rfl hp.1
  · exact absurd rfl hp.2

def lost (l : Law) (s : St) (b : B) : ℝ := if l ≠ take ∧ badT s b then 6 else 0

def force (θ : Fin 3) : AttackersLoss.NeededForce (acc θ) where
  attacks := fun _ s b => badT s b
  loss := lost
  pain := lost
  pain_nonneg := fun l s b => by unfold lost; split_ifs <;> norm_num
  pain_le := fun _ _ _ => le_rfl
  loss_only := fun l s b h => by unfold lost; exact ite_eq_right fun h' => h h'.2

theorem loss_works : (∀ θ s, (force θ).loss bare s (if s.1 then 0 else 1) = 6) ∧ take ∉ left ∧
    ∀ l', Possible l' → ¬ Family.Beats (M := fam) A (fun θ k => byRisk (coins θ) (marks θ k) ((force θ).full k)) l' take := by
  refine ⟨fun θ s => by show lost bare s _ = 6; simp [lost, badT], take_not_left, fun l' hl' hb => ?_⟩
  have e : ∀ θ k, byRisk (coins θ) (marks θ k) ((force θ).full k) = fun s b => W θ k s b - lost k s b := fun θ k => by
    funext s b
    have := averaged_add θ k (fun i b => -lost k (i, true, true) b) s b
    simp only [← sub_eq_add_neg] at this
    exact this
  have hp := (possible_iff l').1 hl'
  have h := hb.1 0 (mem_A.2 (by decide))
  simp only [e] at h
  rcases l' with _ | (_ | _) | _ | _ | _
  · exact not_prefers (by simp only [lost]; table) h
  · exact not_prefers (by simp only [lost]; table) h
  · exact not_prefers (by simp only [lost]; table) h
  · obtain ⟨_, θ, _, hs⟩ := hb
    exact CoreOD.superiorP_irrefl _ hs
  · exact absurd rfl hp.1
  · exact absurd rfl hp.2

theorem coin_half (θ : Fin 3) (r o : Bool) (s : St) : (coins θ).chanceOf r o s = 1 / 2 := by
  classical
  have e : ∀ s' : (acc θ).State, (acc θ).conduct s' = (acc θ).conduct s ↔ s'.1 = s.1 := fun s' => conduct_iff
  have h1 : (∑ z : (acc θ).State with (acc θ).conduct z = (acc θ).conduct s ∧ (coins θ).out r z = o, (acc θ).prob z) =
      ∑ z : St, if z.1 = s.1 ∧ (if r = true then z.2.2 else z.2.1) = o then (1 : ℝ) else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun a _ => if_congr (and_congr (e a) Iff.rfl) rfl rfl
  have h2 : (∑ z : (acc θ).State with (acc θ).conduct z = (acc θ).conduct s, (acc θ).prob z) = ∑ z : St, if z.1 = s.1 then (1 : ℝ) else 0 := by
    rw [sum_filter]
    exact sum_congr rfl fun a _ => if_congr (e a) rfl rfl
  unfold Risks.chanceOf
  refine (congrArg₂ (· / ·) (Eq.trans (by congr!) h1) (Eq.trans (by congr!) h2)).trans ?_
  obtain ⟨i, x, y⟩ := s
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;> cases o <;> cases i <;> simp <;> norm_num

theorem marks_proper (θ : Fin 3) (l : Law) : Proper (coins θ) (marks θ l) := fun _ r _ o s s' => (coin_half θ r o s).trans (coin_half θ r o s').symm

theorem averaging_bites (θ : Fin 3) : (acc θ).welfare bare (true, true, false) (0 : B) = 10 ∧ (acc θ).welfare bare (true, false, false) (0 : B) = 8 ∧
    ∀ x, welfareBy (coins θ) (marks θ) bare (true, x, false) (0 : B) = 9 := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · show goods θ bare _ 0 - pain θ bare _ 0 = 10
    simp [goods, goodsK, zero, pain, isUse]; norm_num
  · show goods θ bare _ 0 - pain θ bare _ 0 = 8
    simp [goods, goodsK, zero, pain, isUse]
  · rw [averaged]
    simp [W, goodsK, zero, pain, isUse]; norm_num

theorem exists_home {θ : Fin 3} (hθ : θ ∈ A) : ∃ x, home x = θ := by
  have := mem_A.1 hθ
  fin_cases θ
  exacts [⟨true, rfl⟩, ⟨false, rfl⟩, absurd rfl this]

theorem answers (able : ∀ θ, (acc θ).State → B → Prop) (x : Bool) (i : Fin 4) :
    ask able (home x) i (protect x) ∧ (ask able (home !x) i (protect x) ↔ i = 2 ∨ i = 3) ∧ (ask able (home x) i bare ↔ i ≠ 0) := by
  refine ⟨protect_passes x able i, ?_, ?_⟩
  · fin_cases i
    · refine iff_of_false (fun h => ?_) (by decide)
      have h : testsBy (coins (home !x)) (marks (home !x)) (id '' left) (able (home !x)) (-5) 0 (protect x) := h
      have h' := h (protect !x) ⟨_, protect_left _, rfl⟩ (superior_of (prefers fun s b => ?_) ?_)
      · have := h'.1
        rw [averaged, averaged] at this
        refine not_prefers ?_ this
        cases x <;> simp only [home] <;> table
      · rw [averaged_pain, averaged_pain, no_pain]
        linarith [pain_nonneg (home !x) (protect x) s b]
      · simp only [tot, averaged_pain, no_pain]
        cases x <;> simp only [home] <;> table
    · refine iff_of_false (fun h => ?_) (by decide)
      have h : testsBy (coins (home !x)) (marks (home !x)) (id '' left) (able (home !x)) (-5) 1 (protect x) := h
      have hl : StruckLift.LiftS (acc (home !x)) (protect x) (1 : B) () bare := StruckLift.liftS_of_exact
        { frees := fun h => Bool.false_ne_true h.2
          free_else := fun c y hc => ⟨fun _ h2 => hc ⟨h2.1, rfl⟩, fun _ h2 => Bool.false_ne_true h2.2⟩
          holds_eq := fun _ _ => Iff.rfl
          checks_eq := fun _ _ => Iff.rfl
          needs_eq := fun _ => rfl
          assigned_eq := fun _ => rfl
          inForce_eq := fun _ => Iff.rfl }
      have h1 := h (1 : B) () (fun h2 => h2 ⟨rfl, rfl⟩) bare ((possible_iff _).2 (by simp)) hl
      obtain ⟨T, h2, hT⟩ := (h1.and (eventually_ge_atTop 1)).exists
      have e : (acc (home !x)).value T id (protect x) = tot fun s b => goods (home !x) (protect x) s b - pain (home !x) (protect x) s b :=
        value_eq (home !x) hT id (fun s b => goods (home !x) (protect x) s b - pain (home !x) (protect x) s b)
      rw [e, value_eq _ hT] at h2
      refine absurd (h2.trans (b := tot fun s b => goods (home !x) (protect x) s b - pain (home !x) (protect x) s b) (c := tot fun s b => goods (home !x) bare s b - pain (home !x) bare s b) ?_) (not_lt.2 ?_)
      · cases x <;> simp only [home] <;> table
      · refine sum_le_sum fun s _ => sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (chanceT_pos c).le
        simp only [id, Contract.judged]
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl
    · exact iff_of_true (fun _ _ _ _ _ _ => Iff.rfl) (Or.inl rfl)
    · exact iff_of_true (floor_met _) (Or.inr rfl)
  · fin_cases i
    · exact iff_of_false (bare_fails x able) (by decide)
    · exact iff_of_true (StruckLift.freedomTestS_of_free fun b y h => Bool.false_ne_true h.2) (by decide)
    · exact iff_of_true (fun _ _ _ _ _ _ => Iff.rfl) (by decide)
    · exact iff_of_true (floor_met _) (by decide)

def settled (able : ∀ θ, (acc θ).State → B → Prop) (v : Fin 4 → Prop) (θ : Fin 3) (i : Fin 4) (l : Law) : Prop :=
  ((∀ θ₁ ∈ A, ∀ θ₂ ∈ A, (ask able θ₁ i l ↔ ask able θ₂ i l)) ∧ ask able θ i l) ∨ (¬ (∀ θ₁ ∈ A, ∀ θ₂ ∈ A, (ask able θ₁ i l ↔ ask able θ₂ i l)) ∧ v i)

theorem settled_bare (able : ∀ θ, (acc θ).State → B → Prop) (v : Fin 4 → Prop) {θ : Fin 3} (hθ : θ ∈ A) (i : Fin 4) : settled able v θ i bare ↔ i ≠ 0 := by
  have e : ∀ θ ∈ A, (ask able θ i bare ↔ i ≠ 0) := fun θ hθ => by
    obtain ⟨x, rfl⟩ := exists_home hθ
    exact (answers able x i).2.2
  have h : ∀ θ₁ ∈ A, ∀ θ₂ ∈ A, (ask able θ₁ i bare ↔ ask able θ₂ i bare) := fun a ha b hb => (e a ha).trans (e b hb).symm
  exact ⟨fun hs => (e θ hθ).1 (hs.elim (fun h1 => h1.2) fun h1 => absurd h h1.1), fun hi => Or.inl ⟨h, (e θ hθ).2 hi⟩⟩

theorem settled_protect (able : ∀ θ, (acc θ).State → B → Prop) (v : Fin 4 → Prop) (x : Bool) {θ : Fin 3} (hθ : θ ∈ A) (i : Fin 4) : settled able v θ i (protect x) ↔ (i = 2 ∨ i = 3) ∨ v i := by
  have h1 := (answers able x i).1
  have h2 := (answers able x i).2.1
  by_cases hi : i = 2 ∨ i = 3
  · have e : ∀ θ ∈ A, ask able θ i (protect x) := fun θ hθ => by
      obtain ⟨y, rfl⟩ := exists_home hθ
      by_cases hy : y = x
      · subst hy; exact h1
      · obtain rfl : y = !x := by cases x <;> cases y <;> simp_all
        exact h2.2 hi
    exact ⟨fun _ => Or.inl hi, fun _ => Or.inl ⟨fun a ha b hb => iff_of_true (e a ha) (e b hb), e θ hθ⟩⟩
  · have hn : ¬ ∀ θ₁ ∈ A, ∀ θ₂ ∈ A, (ask able θ₁ i (protect x) ↔ ask able θ₂ i (protect x)) := fun h => hi (h2.1 ((h _ (home_mem x) _ (home_mem !x)).1 h1))
    exact ⟨fun hs => Or.inr (hs.elim (fun h3 => absurd h3.1 hn) fun h3 => h3.2), fun hv => Or.inr ⟨hn, hv.resolve_left hi⟩⟩

noncomputable abbrev keptSettled (able : ∀ θ, (acc θ).State → B → Prop) (v : Fin 4 → Prop) : Set Law := keptOnEach (fun θ => List.ofFn (settled able v θ)) A left

theorem settled_iff (able : ∀ θ, (acc θ).State → B → Prop) (v : Fin 4 → Prop) :
    (bare ∈ keptSettled able v ↔ ¬ (v 0 ∧ v 1)) ∧ ∀ x, (protect x ∈ keptSettled able v ↔ v 0 ∨ v 1) := by
  have key : ∀ l ∈ left, (l ∈ keptSettled able v ↔ ∀ l' ∈ left, ¬ Dom (List.ofFn (settled able v 0)) l l') := fun l hl => by
    have h0 : (0 : Fin 3) ∈ A := mem_A.2 (by decide)
    have same : ∀ θ ∈ A, ∀ i, ∀ l ∈ left, (settled able v θ i l ↔ settled able v 0 i l) := fun θ hθ i l hl => by
      rw [left_eq] at hl
      rcases hl with rfl | rfl | rfl
      · rw [settled_bare able v hθ, settled_bare able v h0]
      · rw [settled_protect able v _ hθ, settled_protect able v _ h0]
      · rw [settled_protect able v _ hθ, settled_protect able v _ h0]
    rw [mem_keptOnEach]
    constructor
    · rintro ⟨θ, hθ, -, h⟩ l' hl' hd
      refine h l' hl' (TestsOnEachAccount.dom_iff.2 ?_)
      obtain ⟨a, i, b, c⟩ := TestsOnEachAccount.dom_iff.1 hd
      exact ⟨fun j hj => (same θ hθ j l' hl').2 (a j ((same θ hθ j l hl).1 hj)), i, (same θ hθ i l' hl').2 b, fun h5 => c ((same θ hθ i l hl).1 h5)⟩
    · exact fun h => ⟨0, h0, hl, h⟩
  have h0 : (0 : Fin 3) ∈ A := mem_A.2 (by decide)
  have all : ∀ q : Law → Prop, (∀ l' ∈ left, q l') ↔ q bare ∧ q (protect true) ∧ q (protect false) := fun q => by rw [left_eq]; simp
  constructor
  · rw [key _ bare_left, all]
    simp only [TestsOnEachAccount.dom_iff, TestsOnEachAccount.all4, TestsOnEachAccount.ex4, settled_bare able v h0, settled_protect able v _ h0]
    simp
    tauto
  · intro x
    rw [key _ (protect_left x), all]
    simp only [TestsOnEachAccount.dom_iff, TestsOnEachAccount.all4, TestsOnEachAccount.ex4, settled_bare able v h0, settled_protect able v _ h0]
    simp
    tauto

theorem burden_can_turn (able : ∀ θ, (acc θ).State → B → Prop) :
    keptSettled able (fun _ => True) = {protect true, protect false} ∧ keptSettled able (fun i => i ≠ 1) = left ∧ keptSettled able (fun i => i ≠ 0) = left ∧ keptSettled able (fun _ => False) = {bare} := by
  have mem : ∀ v l, l ∈ keptSettled able v → l = bare ∨ ∃ x, l = protect x := fun v l h => by
    have h1 : l ∈ left := h.1
    rw [left_eq] at h1
    rcases h1 with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]
  refine ⟨?_, Set.Subset.antisymm (fun _ h => h.1) fun l hl => ?_, Set.Subset.antisymm (fun _ h => h.1) fun l hl => ?_, ?_⟩
  · have h := settled_iff able fun _ => True
    ext l
    constructor
    · intro hl
      rcases mem _ l hl with rfl | ⟨x, rfl⟩
      · exact absurd ⟨trivial, trivial⟩ (h.1.1 hl)
      · cases x <;> simp
    · rintro (rfl | rfl) <;> exact (h.2 _).2 (Or.inl trivial)
  · have h := settled_iff able fun i => i ≠ 1
    rw [left_eq] at hl
    rcases hl with rfl | rfl | rfl
    exacts [h.1.2 fun h1 => h1.2 rfl, (h.2 _).2 (Or.inl (by decide)), (h.2 _).2 (Or.inl (by decide))]
  · have h := settled_iff able fun i => i ≠ 0
    rw [left_eq] at hl
    rcases hl with rfl | rfl | rfl
    exacts [h.1.2 fun h1 => h1.1 rfl, (h.2 _).2 (Or.inr (by decide)), (h.2 _).2 (Or.inr (by decide))]
  · have h := settled_iff able fun _ => False
    ext l
    constructor
    · intro hl
      rcases mem _ l hl with rfl | ⟨x, rfl⟩
      · rfl
      · rcases (h.2 x).1 hl with h | h <;> exact h.elim
    · rintro rfl
      exact h.1.2 fun h1 => h1.1

theorem together (able : ∀ θ, (acc θ).State → B → Prop) :
    {l | Possible l} = {bare, protect true, protect false, take} ∧ left = {bare, protect true, protect false} ∧ kept able = {protect true, protect false} := by
  refine ⟨?_, left_eq, kept_eq able⟩
  ext l
  rw [Set.mem_ofPred_eq, possible_iff]
  rcases l with _ | (_ | _) | _ | _ | _ <;> simp

end Lex.FoundationsTogether
