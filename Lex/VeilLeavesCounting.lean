import Lex.AttackersLoss
import Lex.GoodsAndPain

namespace Lex.VeilLeavesCounting

open Contract Finset FiniteLots AttackersLoss

variable {W : World} {C : Contract W}

theorem valueP_exchange (σ : W.Being ≃ W.Being) (hg : ∀ b, W.gen (σ b) = W.gen b) (hc : ∀ b, C.chance (σ b) = C.chance b) (T : ℕ) (φ : ℝ → ℝ)
    (w : C.State → W.Being → ℝ) : valueP C T φ (fun s b => w s (σ b)) = valueP C T φ w := by
  unfold valueP
  refine sum_congr rfl fun s _ => sum_equiv σ (fun b => ?_) fun b _ => by rw [hc]
  rw [W.mem_upto, W.mem_upto, hg]

structure MeetsVeil (c : Count C) : Prop where
  irrefl : ∀ l, ¬ SuperiorP C (c l) (c l)
  trans : ∀ l₁ l₂ l₃, SuperiorP C (c l₁) (c l₂) → SuperiorP C (c l₂) (c l₃) → SuperiorP C (c l₁) (c l₃)
  menu : ∀ M : Set C.Law, M.Finite → M.Nonempty → ∃ l, Stands c M l
  blind : ∀ σ : C.Law → W.Being ≃ W.Being, (∀ l b, W.gen (σ l b) = W.gen b) → (∀ l b, C.chance (σ l b) = C.chance b) →
    ∀ l l', SuperiorP C (fun s b => c l s (σ l b)) (fun s b => c l' s (σ l' b)) ↔ SuperiorP C (c l) (c l')
  better : ∀ l l', (∀ s b, c l' s b ≤ c l s b) → (∃ s b, c l' s b < c l s b) → SuperiorP C (c l) (c l')

theorem every_count (c : Count C) : MeetsVeil c where
  irrefl := AttackersLoss.irrefl c
  trans _ _ _ := AttackersLoss.trans c
  menu M hM hne := by
    obtain ⟨l₀, h₀⟩ := hne
    obtain ⟨l, hl, -⟩ := exists_stands c hM h₀
    exact ⟨l, hl⟩
  blind σ hg hc l l' := by
    unfold SuperiorP PrefersP
    simp only [valueP_exchange (σ l) (hg l) (hc l), valueP_exchange (σ l') (hg l') (hc l')]
  better _ _ := superiorP_of_le

def has (N : NeededForce C) : Count C := fun l s b => C.payoffIf l s b (C.act l s b) - N.loss l s b

theorem has_eq (N : NeededForce C) (l : C.Law) (s : C.State) (b : W.Being) : has N l s b = N.full l s b + C.malice l s b := by
  unfold has NeededForce.full; rw [C.payoff_act]; ring

theorem same_of_calm (N : NeededForce C) {l l' : C.Law} (h : ∀ s b, C.malice l s b = 0 ∧ N.loss l s b = 0) (h' : ∀ s b, C.malice l' s b = 0 ∧ N.loss l' s b = 0) :
    (SuperiorP C (has N l) (has N l') ↔ C.Superior l l') ∧ (SuperiorP C (N.full l) (N.full l') ↔ C.Superior l l') := by
  have e : ∀ l, (∀ s b, C.malice l s b = 0 ∧ N.loss l s b = 0) → has N l = C.welfare l := fun l h => by
    funext s b; rw [has_eq, (h s b).1]; unfold NeededForce.full; rw [(h s b).2]; ring
  exact ⟨by rw [e l h, e l' h']; exact Iff.rfl, (superior_iff_full N (fun s b => (h s b).2) fun s b => (h' s b).2).symm⟩

structure Act where
  a : Bool → ℝ
  v : Bool → ℝ
  m : Bool → ℝ
  n : Bool → ℝ
  violent : Prop
  a_nonneg : ∀ l, 0 ≤ a l
  v_nonneg : ∀ l, 0 ≤ v l
  m_nonneg : ∀ l, 0 ≤ m l
  n_nonneg : ∀ l, 0 ≤ n l
  n_only : ¬ violent → ∀ l, n l = 0

open Lex.Checks.TwoOffices (world)

def tab (D : Act) : GoodsAndPain.Table Bool 0 where
  pr _ := 1
  pr_pos _ := one_pos
  g l s b := if s = 0 then (if b = 0 then D.a l + D.n l else if b = 1 then D.v l else 10) else 10
  g_nonneg := fun l s b => by split_ifs; exacts [add_nonneg (D.a_nonneg l) (D.n_nonneg l), D.v_nonneg l, by norm_num, by norm_num]
  p _ _ _ := 0
  p_nonneg _ _ _ := le_rfl

noncomputable def there (z : ℝ) (s : Fin 2) (b : Fin 5) : ℝ := if s = 0 ∧ b = 0 then z else 0

theorem there_nonneg {z : ℝ} (h : 0 ≤ z) (s : Fin 2) (b : Fin 5) : 0 ≤ there z s b := by unfold there; split_ifs; exacts [h, le_rfl]

noncomputable abbrev con (D : Act) : Contract world :=
  { GoodsAndPain.mk (tab D) with
    payoffIf := fun l s b _ => (tab D).g l s b - 0 + there (D.m l) s b
    malice := fun l s b => there (D.m l) s b
    malice_nonneg := fun l s b => there_nonneg (D.m_nonneg l) s b
    malice_good := fun _ _ _ h => ite_eq_right fun hs => h (iff_of_true hs.1 hs.2)
    payoff_act := fun _ _ _ => rfl
    self_interest := fun _ _ _ _ _ _ => le_rfl }

noncomputable def force (D : Act) : NeededForce (con D) where
  attacks _ s b := s = (0 : Fin 2) ∧ b = (0 : Fin 5) ∧ D.violent
  loss l s b := there (D.n l) s b
  pain _ _ _ := 0
  pain_nonneg _ _ _ := le_rfl
  pain_le l s b := there_nonneg (D.n_nonneg l) s b
  loss_only l s b h := by
    unfold there
    split_ifs with hs
    · exact D.n_only (fun hv => h ⟨hs.1, hs.2, hv⟩) l
    · rfl

noncomputable def lev (D : Act) (z : Bool → ℝ) (l : Bool) (s : Fin 2) (b : Fin 5) : ℝ := (tab D).g l s b - 0 + there (z l) s b

theorem lots (D : Act) (z : Bool → ℝ) (l l' : Bool) : SuperiorP (con D) (lev D z l) (lev D z l') ↔
    Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![D.a l + D.n l + z l, D.v l] ![D.a l' + D.n l' + z l', D.v l'] := by
  refine FiniteLots.superiorP_iff ⟨fun _ => 1, fun _ φ => 8 * φ 10, Filter.Eventually.of_forall fun T => ⟨one_pos, fun φ => ?_⟩⟩
  have e : ∀ l, valueP (con D) T φ (lev D z l) = φ (D.a l + D.n l + z l) + φ (D.v l) + 8 * φ 10 := fun l => by
    refine (GoodsAndPain.valueP_eq (tab D) T φ (lev D z l)).trans ?_
    simp only [Fin.sum_univ_five, lev, tab, there]
    simp
    ring
  rw [e, e]
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, and_self]

theorem plain_iff (D : Act) (l l' : Bool) : SuperiorP (con D) (has (force D) l) (has (force D) l') ↔
    Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![D.a l + D.m l, D.v l] ![D.a l' + D.m l', D.v l'] := by
  have h := lots D (fun l => D.m l - D.n l) l l'
  have e : ∀ l, lev D (fun l => D.m l - D.n l) l = has (force D) l := fun l => by
    funext s b
    show (tab D).g l s b - 0 + there (D.m l - D.n l) s b = (tab D).g l s b - 0 + there (D.m l) s b - there (D.n l) s b
    unfold there; split_ifs <;> ring
  rw [e, e] at h
  rwa [show D.a l + D.n l + (D.m l - D.n l) = D.a l + D.m l by ring, show D.a l' + D.n l' + (D.m l' - D.n l') = D.a l' + D.m l' by ring] at h

theorem full_iff (D : Act) (l l' : Bool) : SuperiorP (con D) ((force D).full l) ((force D).full l') ↔
    Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![D.a l, D.v l] ![D.a l', D.v l'] := by
  have h := lots D (fun l => - D.n l) l l'
  have e : ∀ l, lev D (fun l => - D.n l) l = (force D).full l := fun l => by
    funext s b
    show (tab D).g l s b - 0 + there (- D.n l) s b = (tab D).g l s b - 0 - there (D.n l) s b
    unfold there; split_ifs <;> ring
  rw [e, e] at h
  rwa [show D.a l + D.n l + - D.n l = D.a l by ring, show D.a l' + D.n l' + - D.n l' = D.a l' by ring] at h

theorem contract_iff (D : Act) (l l' : Bool) : (con D).Superior l l' ↔ Sup univ (fun _ : Fin 2 => (1 : ℝ)) ![D.a l + D.n l, D.v l] ![D.a l' + D.n l', D.v l'] := by
  have h := lots D (fun _ => 0) l l'
  have e : ∀ l, lev D (fun _ => 0) l = (con D).welfare l := fun l => by
    funext s b
    show (tab D).g l s b - 0 + there 0 s b = (tab D).g l s b - 0
    unfold there; split_ifs <;> ring
  rw [e, e] at h
  simp only [add_zero] at h
  exact h

noncomputable def theft : Act where
  a _ := 1
  v l := if l then 15 / 2 else 10
  m l := if l then 2 else 0
  n _ := 0
  violent := False
  a_nonneg _ := zero_le_one
  v_nonneg l := by split_ifs <;> norm_num
  m_nonneg l := by split_ifs <;> norm_num
  n_nonneg _ := le_rfl
  n_only _ _ := rfl

noncomputable def shot : Act where
  a l := if l then 7 else 10
  v l := if l then 10 else 8
  m _ := 0
  n l := if l then 3 else 0
  violent := True
  a_nonneg l := by split_ifs <;> norm_num
  v_nonneg l := by split_ifs <;> norm_num
  m_nonneg _ := le_rfl
  n_nonneg l := by split_ifs <;> norm_num
  n_only h _ := absurd trivial h

theorem theft_plain : ¬ SuperiorP (con theft) (has (force theft) true) (has (force theft) false) ∧ ¬ SuperiorP (con theft) (has (force theft) false) (has (force theft) true) := by
  rw [plain_iff, plain_iff, pair_sup, pair_sup]; norm_num [theft]

theorem theft_contract : (con theft).Superior false true := by
  rw [contract_iff, pair_sup]; norm_num [theft]

theorem shot_plain : SuperiorP (con shot) (has (force shot) false) (has (force shot) true) := by
  rw [plain_iff, pair_sup]; norm_num [shot]

theorem shot_contract : (con shot).Superior true false := by
  rw [contract_iff, pair_sup]; norm_num [shot]

theorem first_only : SuperiorP (con theft) ((force theft).full false) ((force theft).full true) ∧ SuperiorP (con shot) ((force shot).full false) ((force shot).full true) := by
  rw [full_iff, full_iff, pair_sup, pair_sup]; norm_num [theft, shot]

noncomputable def Act.asPlain (D : Act) : Act :=
  { D with a := fun l => D.a l + D.m l, a_nonneg := fun l => add_nonneg (D.a_nonneg l) (D.m_nonneg l), m := fun _ => 0, m_nonneg := fun _ => le_rfl, n := fun _ => 0, n_nonneg := fun _ => le_rfl, n_only := fun _ _ => rfl }

noncomputable def Act.asFull (D : Act) : Act := { D with n := fun _ => 0, n_nonneg := fun _ => le_rfl, n_only := fun _ _ => rfl }

theorem as_core (D : Act) (l l' : Bool) : ((con D.asPlain).Superior l l' ↔ SuperiorP (con D) (has (force D) l) (has (force D) l')) ∧
    ((con D.asFull).Superior l l' ↔ SuperiorP (con D) ((force D).full l) ((force D).full l')) := by
  rw [contract_iff, contract_iff, plain_iff, full_iff]
  simp only [Act.asPlain, Act.asFull, add_zero, and_self]

theorem independent : ∃ (C : Contract world) (N : NeededForce C) (l l' : C.Law), MeetsVeil (has N) ∧ MeetsVeil N.full ∧ MeetsVeil C.welfare ∧
    (∀ k k', (∀ s b, C.malice k s b = 0 ∧ N.loss k s b = 0) → (∀ s b, C.malice k' s b = 0 ∧ N.loss k' s b = 0) →
      (SuperiorP C (has N k) (has N k') ↔ C.Superior k k') ∧ (SuperiorP C (N.full k) (N.full k') ↔ C.Superior k k')) ∧
    SuperiorP C (has N l) (has N l') ∧ SuperiorP C (N.full l) (N.full l') ∧ C.Superior l' l :=
  ⟨con shot, force shot, false, true, every_count _, every_count _, every_count _, fun _ _ h h' => same_of_calm _ h h', shot_plain, first_only.2, shot_contract⟩

section Table

variable {Law Choice ι β : Type*}

structure Situation (Law Choice ι : Type*) where
  result : Law → (ι → Choice) → ι → ℝ
  does : Law → ι → Choice
  gain : Law → (ι → Choice) → ι → ℝ
  force : Law → (ι → Choice) → ι → ℝ

def Same (S S' : Situation Law Choice ι) : Prop := S.result = S'.result ∧ S.does = S'.does

def SeesOnlyTable (V : Situation Law Choice ι → β) : Prop := ∀ S S', Same S S' → V S = V S'

theorem seesOnlyTable_iff (V : Situation Law Choice ι → β) : SeesOnlyTable V ↔ ∃ f : (Law → (ι → Choice) → ι → ℝ) → (Law → ι → Choice) → β, ∀ S, V S = f S.result S.does :=
  ⟨fun h => ⟨fun r d => V ⟨r, d, fun _ _ _ => 0, fun _ _ _ => 0⟩, fun _ => h _ _ ⟨rfl, rfl⟩⟩, fun ⟨f, hf⟩ S S' h => by rw [hf, hf, h.1, h.2]⟩

def Situation.plain (S : Situation Law Choice ι) (l : Law) (i : ι) : ℝ := S.result l (S.does l) i

def Situation.counted (S : Situation Law Choice ι) (l : Law) (i : ι) : ℝ := S.result l (S.does l) i - S.gain l (S.does l) i + S.force l (S.does l) i

theorem plain_sees_table (P : Finset ι) (w : ι → ℝ) (l l' : Law) : SeesOnlyTable fun S : Situation Law Choice ι => Sup P w (S.plain l) (S.plain l') := fun S S' h => by
  have e : S.plain = S'.plain := by funext l i; unfold Situation.plain; rw [h.1, h.2]
  simp only [e]

noncomputable def taking : Situation Bool Bool (Fin 2) where
  result l c := if l ∧ c 0 then ![3, 15 / 2] else ![1, 10]
  does l _ := l
  gain l c := if l ∧ c 0 then ![2, 0] else ![0, 0]
  force _ _ _ := 0

noncomputable def claiming : Situation Bool Bool (Fin 2) := { taking with gain := fun _ _ _ => 0 }

noncomputable def attacker : Situation Bool Bool (Fin 2) where
  result l c := if c 0 then (if l then ![7, 10] else ![10, 8]) else ![10, 10]
  does _ _ := true
  gain _ _ _ := 0
  force l c := if l ∧ c 0 then ![3, 0] else ![0, 0]

noncomputable def witness : Situation Bool Bool (Fin 2) := { attacker with force := fun _ _ _ => 0 }

def Verdict (S : Situation Bool Bool (Fin 2)) (l l' : Bool) : Prop := Sup univ (fun _ => 1) (S.counted l) (S.counted l')

theorem verdict_pair (S : Situation Bool Bool (Fin 2)) (l l' : Bool) {a b c d : ℝ} (h : S.counted l = ![a, b]) (h' : S.counted l' = ![c, d]) :
    Verdict S l l' ↔ (min c d ≤ min a b ∧ c + d ≤ a + b) ∧ ¬ (min a b ≤ min c d ∧ a + b ≤ c + d) := by unfold Verdict; rw [h, h', pair_sup]

theorem theft_tax : Same taking claiming ∧ Verdict taking false true ∧ ¬ Verdict claiming false true := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · refine (verdict_pair (a := 1) (b := 10) (c := 1) (d := 15 / 2) taking _ _ ?_ ?_).2 (by norm_num)
    all_goals funext i; fin_cases i <;> norm_num [taking, Situation.counted]
  · refine fun h => absurd ((verdict_pair (a := 1) (b := 10) (c := 3) (d := 15 / 2) claiming _ _ ?_ ?_).1 h) (by norm_num)
    all_goals funext i; fin_cases i <;> norm_num [claiming, taking, Situation.counted]

theorem attacker_witness : Same attacker witness ∧ Verdict attacker true false ∧ Verdict witness false true := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · refine (verdict_pair (a := 10) (b := 10) (c := 10) (d := 8) attacker _ _ ?_ ?_).2 (by norm_num)
    all_goals funext i; fin_cases i <;> norm_num [attacker, Situation.counted]
  · refine (verdict_pair (a := 10) (b := 8) (c := 7) (d := 10) witness _ _ ?_ ?_).2 (by norm_num)
    all_goals funext i; fin_cases i <;> norm_num [witness, attacker, Situation.counted]

theorem no_rule {V : Situation Bool Bool (Fin 2) → Prop} (hV : SeesOnlyTable V) :
    (¬ ∀ S, V S ↔ Verdict S false true) ∧ ¬ ∀ S, V S ↔ Verdict S true false := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hs, h1, h2⟩ := theft_tax
    exact h2 ((h _).1 (hV _ _ hs ▸ (h _).2 h1))
  · obtain ⟨hs, h1, h2⟩ := attacker_witness
    exact h2.not_symm ((h _).1 (hV _ _ hs ▸ (h _).2 h1))

end Table

end Lex.VeilLeavesCounting
