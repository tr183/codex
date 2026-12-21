import Lex.JointWitness

open Finset Filter

namespace Lex.JointWitnessII

open JointSociety
open HumansOnly (AnimalConcern)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {lam : ℝ}

open JointAllII (InD envMax lFree envS_le_envMax welS_le_envMax ReachK reachK_self LawT baseT mapT baseT_mapT
  welT sufT envT useT welT_le_envMax sufT_nonneg useT_nonneg envT_nonneg envT_step DSet welS_D_eq KeepsD keepsD_of
  keepsD_right keepsD_measure keepsD_check keepsD_level keepsD_liberty welT_mapT DB inD_linS welS_le_star_D eq_of_DB
  sum_gen pAdd linS_ind)

noncomputable def phiL (lam x : ℝ) : ℝ := x + (lam - 1) * max x 0

def Costly (lam : ℝ) (l : LawS) (p : Fin 3 → ℕ → ℝ) : Prop :=
  ∃ N, ∀ s, (∀ n, N ≤ n → InD (n, false) → p s n = welS l s (n, false)) ∧
    ∑ n ∈ DSet N, phiL lam (p s n - welS l s (n, false)) ≤ 0

def FeasL (lam : ℝ) : LawT → Prop
  | .inl l => l.animal ≠ 2
  | .inr q => q.1.animal ≠ 2 ∧ (∀ s n, InD (n, false) → ReachK s n (q.2 s n)) ∧ Costly lam q.1 q.2

theorem FeasL.animal {x : LawT} (h : FeasL lam x) : (baseT x).animal ≠ 2 := by
  rcases x with l | q
  · exact h
  · exact h.1

theorem phiL_one (x : ℝ) : phiL 1 x = x := by simp [phiL]

theorem feasL_one_of_feasT {x : LawT} (h : JointAllII.FeasT x) : FeasL 1 x := by
  rcases x with l | q
  · exact h
  · obtain ⟨ha, hr, N, hN⟩ := h
    exact ⟨ha, hr, N, fun s => ⟨(hN s).1, by simp only [phiL_one]; exact (hN s).2.le⟩⟩

theorem feasL_anti {lam lam' : ℝ} (h : lam ≤ lam') {x : LawT} (hx : FeasL lam' x) : FeasL lam x := by
  rcases x with l | q
  · exact hx
  · obtain ⟨ha, hr, N, hN⟩ := hx
    refine ⟨ha, hr, N, fun s => ⟨(hN s).1, le_trans (Finset.sum_le_sum fun n _ => ?_) (hN s).2⟩⟩
    have := mul_le_mul_of_nonneg_right (sub_le_sub_right h 1) (le_max_right (q.2 s n - welS q.1 s (n, false)) 0)
    unfold phiL
    linarith

theorem welT_inr_D {q : LawS × (Fin 3 → ℕ → ℝ)} (h : FeasL lam (.inr q)) (s : Fin 3) (n : ℕ) (hn : InD (n, false)) :
    welT (.inr q) s (n, false) = q.2 s n := by
  simp only [welT, if_pos hn]
  exact min_eq_left (h.2.1 s n hn).le_envMax

theorem FeasL.mapT {f : LawS → LawS} (hf : KeepsD f) {x : LawT} (h : FeasL lam x) : FeasL lam (mapT f x) := by
  rcases x with l | q
  · show (f l).animal ≠ 2
    rw [hf.1]; exact h
  · obtain ⟨ha, hr, N, hN⟩ := h
    refine ⟨by rw [hf.1]; exact ha, hr, N, fun s => ⟨fun n hn hD => ?_, ?_⟩⟩
    · rw [(hN s).1 n hn hD]
      exact (hf.2 q.1 s (n, false) hD).symm
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)) (hN s).2
      rw [hf.2 q.1 s (n, false) (Finset.mem_filter.1 hn).2]

noncomputable abbrev contractL (lam : ℝ) (F : Frame) : Contract F.W :=
  Assemble.assemble LawT {x | FeasL lam x}
    { State := Fin 3, states := Finset.univ, bad := fun s b => F.W.actor b ∧ (F.key b).1 % 3 = s.val
      bad_actor := fun _ _ h => h.1
      some_bad := fun s => ⟨F.ind s.val, F.ind_actor _, by rw [F.ind_key]; exact Nat.mod_eq_of_lt s.isLt⟩
      some_good := fun s => ⟨F.ind (s.val + 1), F.ind_actor _, fun h => by
        have h2 : (s.val + 1) % 3 = s.val := by
          have := h.2
          rwa [F.ind_key] at this
        have h3 := s.isLt
        omega⟩
      bad_possible := fun b hb => ⟨⟨⟨(F.key b).1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
        ⟨⟨((F.key b).1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
          have h2 : (F.key b).1 % 3 = ((F.key b).1 + 1) % 3 := h.2
          omega⟩⟩
      chance := F.ch, chance_pos := F.ch_pos, standing := F.st, standing_split := F.standing_split
      copies_equal := F.copies_equal, persons_equal := F.persons_equal, animal_lower := F.animal_lower }
    { welfare := fun x s b => welT x s (F.key b), suffering := fun x s b => sufT x s (F.key b)
      share := fun _ _ _ => 0, good := fun _ _ e => e, env := fun x _ p n => envT x p n
      use := fun x _ p n => useT x p n, regen := fun _ _ => 3
      suffering_nonneg := fun x s b => sufT_nonneg x s _
      suffering_sentient := fun _ _ b h => absurd (F.sentient b) h
      welfare_eq := fun x s b => by
        rcases x with l | q
        · show welS l s (F.key b) = envP l (F.W.place b) (F.W.gen b) - sufS l s (F.key b)
          rw [F.place_earth, F.gen_key]
          rfl
        · show welT (.inr q) s (F.key b) = envP lFree (F.W.place b) (F.W.gen b) -
            (envMax (F.key b).1 - welT (.inr q) s (F.key b))
          rw [F.place_earth, F.gen_key]
          show _ = envMax (F.key b).1 - _
          ring
      good_mono_share := fun _ _ _ _ _ => le_rfl, good_mono_env := fun _ _ _ _ h => h
      use_nonneg := fun x _ p n => useT_nonneg x p n, env_nonneg := fun x _ p n => envT_nonneg x p n
      env_step := fun x _ p n => envT_step x p n, regen_mono := fun _ _ _ _ => le_rfl
      budget := fun x _ p n _ _ => by simp [useT_nonneg] }
    (N := { holds := fun x b _ => (baseT x).right = true ∨ F.key b ≠ (0, false)
            free := fun x b _ => (baseT x).liberty = true ∨ F.key b ≠ (0, false)
            inForce := fun x _ => (baseT x).measure = true
            without := fun x _ => mapT (fun l => {l with measure := false}) x
            without_feasible := fun _ _ h _ => FeasL.mapT (keepsD_measure false) h
            Office := Fin 2, coercive := fun _ => True
            checks := fun x o' o => (o' = 1 ∧ o = 0 ∧ (baseT x).check = true) ∨ (o' = 0 ∧ o = 1)
            needs := fun x _ => if (baseT x).check then Set.univ else {0}, Level := Fin 2
            smaller := fun j k => j < k, assigned := fun x _ => (baseT x).level
            smaller_scope := fun _ _ _ => subset_rfl, smaller_irrefl := fun j => lt_irrefl j })

noncomputable abbrev CL (lam : ℝ) : Contract socWorld := contractL lam F₁

noncomputable abbrev CL' (lam : ℝ) : Contract recWorld := contractL lam F₂

@[simp] theorem welfare_def (x : LawT) (s : Fin 3) (b : ℕ × Fin 3) : (CL lam).welfare x s b = welT x s (linS b) := rfl
@[simp] theorem feasible_iff (x : LawT) : x ∈ (CL lam).feasible ↔ FeasL lam x := Iff.rfl

theorem welfare_inl (l : LawS) (s : Fin 3) (b : ℕ × Fin 3) : (CL lam).welfare (.inl l) s b = C₁.welfare l s b := rfl

theorem welfare_out {b : ℕ × Fin 3} (hb : ¬ DB b) (x : LawT) (s : Fin 3) :
    (CL lam).welfare x s b = C₁.welfare (baseT x) s b := by
  rcases x with l | q
  · rfl
  · show (if InD (linS b) then _ else _) = _
    rw [if_neg (fun h => hb (inD_linS.1 h))]
    rfl

theorem welfare_mapT {f : LawS → LawS} (hf : KeepsD f) (x : LawT) (s : Fin 3) (b : ℕ × Fin 3) :
    (CL lam).welfare (mapT f x) s b =
      (CL lam).welfare x s b + (C₁.welfare (f (baseT x)) s b - C₁.welfare (baseT x) s b) :=
  welT_mapT hf x s (linS b)

theorem le_star_D {x : LawT} (hx : FeasL lam x) (s : Fin 3) {b : ℕ × Fin 3} (hb : DB b) :
    (CL lam).welfare x s b ≤ (CL lam).welfare (.inl lStar) s b := by
  obtain ⟨n, i⟩ := b
  obtain ⟨hi, h2, h9⟩ := hb
  simp only at hi h2 h9
  subst hi
  have hk : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]
  rcases x with l | q
  · show welS l s (linS (n, 0)) ≤ welS lStar s (linS (n, 0))
    rw [hk]; exact welS_le_star_D l s h2
  · show welT (.inr q) s (linS (n, 0)) ≤ welS lStar s (linS (n, 0))
    rw [hk, welT_inr_D hx s n ⟨rfl, h2, h9⟩]
    obtain ⟨l₂, -, h⟩ := (hx.2.1 s n ⟨rfl, h2, h9⟩).2
    exact h.trans (welS_le_star_D l₂ s h2)

theorem star_feasibleT : (.inl lStar : LawT) ∈ (CL lam).feasible := star_feasible

theorem floor_starT : (CL lam).Floor 2 (.inl lStar) := floor_star

theorem justified_star : (CL lam).Justified (.inl lStar) := by
  refine ⟨star_feasibleT, fun y hy => ?_⟩
  rcases y with l | q
  · exact JointSociety.justified_star.2 l hy
  · have hfa : q.1.animal ≠ 2 := hy.1
    by_cases hc : q.1.check = true
    · by_cases ha : q.1.animal = 0
      · refine Contract.not_superior_of_floor floor_starT ⟨0, (0, 0), ?_⟩
        rw [welfare_out (by simp [DB])]
        show welS q.1 0 (linS (0, 0)) < 2
        simpa [linS] using below_of_noProtection ha 0
      · refine Contract.not_superior_of_le fun s b => ?_
        by_cases hb : DB b
        · exact le_star_D hy s hb
        · rw [welfare_out hb]
          exact le_star hc ha s (linS b)
    · refine Contract.not_superior_of_floor floor_starT ⟨0, (1, 0), ?_⟩
      rw [welfare_out (by simp [DB])]
      show welS q.1 0 (linS (1, 0)) < 2
      simpa [linS] using below_of_noCheck (Bool.eq_false_iff.2 hc)

theorem reachK_of_feas {x : LawT} (hx : FeasL lam x) (s : Fin 3) {n : ℕ} (hn : InD (n, false)) :
    ReachK s n (welT x s (n, false)) := by
  rcases x with l | q
  · exact reachK_self l hx s n
  · rw [welT_inr_D hx s n hn]
    exact hx.2.1 s n hn

theorem reachK_of_withinReach {s : Fin 3} {n : ℕ} (hn : InD (n, false)) {x : ℝ}
    (h : Contract.WithinReach (CL lam) s (n, 0) x) : ReachK s n x := by
  have hk : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]
  obtain ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ := h
  rw [welfare_def, hk] at h₁ h₂
  obtain ⟨⟨l₁, hl₁, e₁⟩, -⟩ := reachK_of_feas hy₁ s hn
  obtain ⟨-, ⟨l₂, hl₂, e₂⟩⟩ := reachK_of_feas hy₂ s hn
  exact ⟨⟨l₁, hl₁, e₁.trans h₁⟩, ⟨l₂, hl₂, h₂.trans e₂⟩⟩

theorem phiL_eq (lam x : ℝ) : phiL lam x = lam * max x 0 - max (-x) 0 := by
  unfold phiL
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]; ring

theorem phiL_zero (lam : ℝ) : phiL lam 0 = 0 := by simp [phiL]

theorem phiL_add {lam : ℝ} (h : 1 ≤ lam) (x y : ℝ) : phiL lam (x + y) ≤ phiL lam x + phiL lam y := by
  unfold phiL
  have hm : max (x + y) 0 ≤ max x 0 + max y 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _)) (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h1 := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ lam - 1)
  have e : (lam - 1) * (max x 0 + max y 0) = (lam - 1) * max x 0 + (lam - 1) * max y 0 := by ring
  linarith

theorem phiL_mono {lam : ℝ} (h : 1 ≤ lam) {x y : ℝ} (hxy : x ≤ y) : phiL lam x ≤ phiL lam y := by
  unfold phiL
  have := mul_le_mul_of_nonneg_left (max_le_max hxy (le_refl (0 : ℝ))) (by linarith : (0 : ℝ) ≤ lam - 1)
  linarith

theorem sum_phiL (lam : ℝ) (G : Finset (ℕ × Fin 3)) (τ : Fin 3 → ℕ × Fin 3 → ℝ) (s : Fin 3) :
    ∑ b ∈ G, phiL lam (τ s b) = lam * Contract.received (CL lam) G τ s - Contract.paid (CL lam) G τ s := by
  simp only [Contract.received, Contract.paid, phiL_eq, Finset.sum_sub_distrib, Finset.mul_sum]

theorem feasL_pAdd (hlam : 1 ≤ lam) {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) {x : LawT} (hx : FeasL lam x)
    {τ : Fin 3 → ℕ × Fin 3 → ℝ} (hτ : ∀ s, ∑ b ∈ G, phiL lam (τ s b) ≤ 0)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach (CL lam) s b ((CL lam).welfare x s b + τ s b)) :
    FeasL lam (.inr (baseT x, pAdd x G τ)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ b ∈ G, b.1 < M := ⟨G.sup Prod.fst + 1, fun b hb =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hb)⟩
  have hsumτ : ∀ s K, (∀ b ∈ G, b.1 < K) →
      ∑ n ∈ DSet K, phiL lam (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) ≤ 0 := by
    intro s K hK
    have e : ∀ n, phiL lam (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) =
        if (n, (0 : Fin 3)) ∈ G then phiL lam (τ s (n, 0)) else 0 := fun n => by
      split_ifs <;> simp [phiL_zero]
    simp only [e]
    rw [sum_gen hG (fun b => phiL lam (τ s b)) hK]
    exact hτ s
  refine ⟨hx.animal, fun s n hn => ?_, ?_⟩
  · show ReachK s n (pAdd x G τ s n)
    unfold pAdd
    by_cases hg : (n, (0 : Fin 3)) ∈ G
    · have h := hreach s _ hg
      rw [welfare_def, linS_ind] at h
      rw [if_pos hg]
      exact reachK_of_withinReach hn h
    · rw [if_neg hg, add_zero]
      exact reachK_of_feas hx s hn
  · rcases x with l | q
    · refine ⟨M, fun s => ⟨fun n hn hD => ?_, ?_⟩⟩
      · have hg : (n, (0 : Fin 3)) ∉ G := fun hg => absurd (hM _ hg) (not_lt.2 hn)
        show welT (.inl l) s (n, false) + (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) = welS l s (n, false)
        rw [if_neg hg, add_zero]
        rfl
      · have e : ∀ n, pAdd (.inl l) G τ s n - welS l s (n, false) =
            if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0 :=
          fun n => by
            show welS l s (n, false) + _ - _ = _
            ring
        show ∑ n ∈ DSet M, phiL lam (pAdd (.inl l) G τ s n - welS l s (n, false)) ≤ 0
        simp only [e]
        exact hsumτ s M hM
    · obtain ⟨N, hN⟩ := hx.2.2
      refine ⟨max N M, fun s => ⟨fun n hn hD => ?_, ?_⟩⟩
      · have hg : (n, (0 : Fin 3)) ∉ G := fun hg =>
          absurd (hM _ hg) (not_lt.2 (le_of_max_le_right hn))
        show welT (.inr q) s (n, false) + (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) =
          welS q.1 s (n, false)
        rw [if_neg hg, add_zero, welT_inr_D hx s n hD]
        exact (hN s).1 n (le_of_max_le_left hn) hD
      · have e : ∀ n ∈ DSet (max N M), pAdd (.inr q) G τ s n - welS q.1 s (n, false) =
            (q.2 s n - welS q.1 s (n, false)) + if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0 :=
          fun n hn => by
            unfold pAdd
            rw [welT_inr_D hx s n (Finset.mem_filter.1 hn).2]
            ring
        have hsub : DSet N ⊆ DSet (max N M) := fun n hn => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2
            (lt_of_lt_of_le (Finset.mem_range.1 h1) (le_max_left N M)), h2⟩
        have hold : ∑ n ∈ DSet (max N M), phiL lam (q.2 s n - welS q.1 s (n, false)) ≤ 0 := by
          rw [← Finset.sum_subset hsub fun n hn hn' => by
            obtain ⟨-, h2⟩ := Finset.mem_filter.1 hn
            have : N ≤ n := by
              by_contra hlt
              exact hn' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (not_le.1 hlt), h2⟩)
            rw [(hN s).1 n this h2, sub_self, phiL_zero]]
          exact (hN s).2
        have hnew := hsumτ s (max N M) (fun b hb => lt_of_lt_of_le (hM b hb) (le_max_right N M))
        show ∑ n ∈ DSet (max N M), phiL lam (pAdd (.inr q) G τ s n - welS q.1 s (n, false)) ≤ 0
        calc ∑ n ∈ DSet (max N M), phiL lam (pAdd (.inr q) G τ s n - welS q.1 s (n, false))
            = ∑ n ∈ DSet (max N M), phiL lam ((q.2 s n - welS q.1 s (n, false)) +
                if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) :=
              Finset.sum_congr rfl fun n hn => by rw [e n hn]
          _ ≤ ∑ n ∈ DSet (max N M), (phiL lam (q.2 s n - welS q.1 s (n, false)) +
                phiL lam (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0)) :=
              Finset.sum_le_sum fun n _ => phiL_add hlam _ _
          _ ≤ 0 := by
              rw [Finset.sum_add_distrib]
              linarith

theorem wastefulTransfers_D (hlam : 1 ≤ lam) {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) :
    Contract.WastefulTransfers (CL lam) G lam := by
  intro x hx τ hτ hreach
  have hfeas := feasL_pAdd hlam hG hx (τ := τ) (fun s => by rw [sum_phiL]; linarith [hτ s]) hreach
  refine ⟨.inr (baseT x, pAdd x G τ), hfeas, fun s b => ?_⟩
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

theorem costlyTransfers_D (hlam : 1 ≤ lam) {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) :
    Contract.CostlyTransfers (CL lam) G lam :=
  (wastefulTransfers_D hlam hG).costly

noncomputable def instT (lam : ℝ) : Institutions (CL lam) where
  lift x _ _ := mapT (fun l => {l with liberty := true}) x
  isLift := ⟨fun x _ _ => Or.inl (by simp), fun x _ _ _ _ _ => Or.inl (by simp)⟩
  exact x b y hx _ := by
    have hb : linS b = (0, false) := by by_contra h; exact hx (Or.inr h)
    exact { frees := Or.inl (by simp)
            free_else := fun c _ hc => iff_of_true (Or.inl (by simp))
              (Or.inr fun e => hc ⟨linS_zero_false e hb, Subsingleton.elim _ _⟩)
            holds_eq := fun _ _ => by simp, checks_eq := fun _ _ => by simp, needs_eq := fun _ => by simp
            assigned_eq := fun _ => by simp, inForce_eq := fun _ => by simp }
  feasible_of_exact _ _ _ hx _ _ _ _ := FeasL.mapT (keepsD_liberty true) hx
  competent _ _ := True
  holder o := (o.val, 0)
  holder_actor _ := rfl
  move x _ j := mapT (fun l => {l with level := j}) x
  move_assigned x _ j := by simp
  can _ _ := True
  seat _ := .earth
  Ann := LawT
  ann x := x
  owner := ownerS
  owner_member _ := Set.mem_singleton _

@[simp] theorem holderT_def (o : Fin 2) : (instT lam).holder o = (o.val, 0) := rfl
@[simp] theorem badT_iff (s : Fin 3) (b : ℕ × Fin 3) : (CL lam).bad s b ↔ b.2 = 0 ∧ b.1 % 3 = s.val := Iff.rfl

theorem not_sameT_01 : ¬ (instT lam).toControl.Same ((instT lam).holder 0) ((instT lam).holder 1) := fun h => by
  rcases h with h | h
  · simp [linS] at h
  · simp [instT, ownerS] at h

theorem not_sameT_10 : ¬ (instT lam).toControl.Same ((instT lam).holder 1) ((instT lam).holder 0) := fun h => by
  rcases h with h | h
  · simp [linS] at h
  · simp [instT, ownerS] at h

theorem welfareT_right {x : LawT} (hr : (baseT x).right = false) (s : Fin 3) (c : ℕ × Fin 3) :
    (CL lam).welfare (mapT (fun l => {l with right := true}) x) s c = (CL lam).welfare x s c + if c = (0, 0) then 1 else 0 := by
  rw [welfare_mapT (keepsD_right true)]
  have h := welfare_right hr s c
  simp only at h ⊢
  rw [h]
  ring

theorem nonRivalT (r : Unit) : EqualRights.NonRival (CL lam) r := ⟨fun x hf b _ hn => by
  have hn' : ¬ ((baseT x).right = true ∨ linS b ≠ (0, false)) := hn
  have hr : (baseT x).right = false := by
    cases h : (baseT x).right
    · rfl
    · exact absurd (Or.inl h) hn'
  have hb : b = (0, 0) := (linS_eq_ind b 0).1 (by by_contra h; exact hn' (Or.inr h))
  subst hb
  refine ⟨mapT _ x, FeasL.mapT (keepsD_right true) hf, fun s c hc => ?_, fun s => ?_, 0, ?_⟩
  · rw [welfareT_right hr, if_neg hc, add_zero]
  · rw [welfareT_right hr, if_pos rfl]; linarith
  · rw [welfareT_right hr, if_pos rfl]; linarith⟩

theorem premiseAmongT (alike : ℕ × Fin 3 → ℕ × Fin 3 → Prop) : EqualRights.PremiseAmong (CL lam) alike :=
  ⟨fun r => Or.inl (nonRivalT r)⟩

theorem measuresMatterT : Proportionality.MeasuresMatter (CL lam) :=
  ⟨fun x m hm hidle => by
    have h := hidle 0 (0, 0)
    have hm' : (baseT x).measure = true := hm
    rw [show (CL lam).without x m = mapT (fun l => {l with measure := false}) x from rfl,
      welfare_mapT (keepsD_measure false)] at h
    have e := welfare_measure hm' 0 (0, 0)
    simp only at h e
    have h1 : (if True then (1 : ℝ) else 0) = 1 := if_pos trivial
    rw [e, h1] at h
    linarith⟩

alias remedy_eq := JointAllII.remedy_eq

theorem stopsT_iff (s : Fin 3) :
    ((CL lam).bad s ((instT lam).holder 0) ∧ ¬ (CL lam).bad s ((instT lam).holder 1)) ↔ s = 0 := by
  fin_cases s <;> simp [linS]

noncomputable def remedyT (lam : ℝ) (x : LawT) (hl : (baseT x).check = false) :
    Checks.Remedy (CL lam) (instT lam).holder x (mapT (fun l => {l with check := true}) x) where
  acting := 0
  checking := 1
  distinct := by show (1 : Fin 2) ≠ 0; decide
  affected := {(1, 0), (1, 1), (1, 2)}
  harm b := if b = (1, 0) then 8 else 0
  cost _ b := if b.1 = 1 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg _ b := by split_ifs <;> norm_num
  harm_out b hb := by
    have : b ≠ (1, 0) := fun h => hb (by simp [h])
    simp [this]
  cost_out _ b hb := by
    have : b.1 ≠ 1 := fun h => hb (by
      obtain ⟨n, i⟩ := b
      simp only at h
      subst h
      fin_cases i <;> simp)
    simp [this]
  welfare_eq s b := by
    rw [welfare_mapT (keepsD_check true)]
    have h := remedy_eq (baseT x) hl s b
    simp only at h ⊢
    rw [h]
    have hs := stopsT_iff (lam := lam) s
    by_cases h0 : s = 0
    · rw [if_pos (hs.2 h0)]
      subst h0
      by_cases hb : b = (1, 0)
      · subst hb; simp <;> ring
      · simp [hb] <;> ring
    · rw [if_neg (fun h => h0 (hs.1 h))]
      simp [h0] <;> ring

theorem preventedT_eq (x : LawT) (hl : (baseT x).check = false) (s : Fin 3) (b : ℕ × Fin 3) :
    (remedyT lam x hl).prevented s b = if s = 0 ∧ b = (1, 0) then 8 else 0 := by
  unfold Checks.Remedy.prevented
  fin_cases s <;> simp [remedyT, linS]

theorem worthT (x : LawT) (hl : (baseT x).check = false) : (remedyT lam x hl).Worth := by
  unfold Checks.Remedy.Worth Checks.Remedy.burden Checks.Remedy.gain
  simp only [preventedT_eq]
  simp [remedyT, chS, Fin.sum_univ_three]
  norm_num

theorem progressiveT (x : LawT) (hl : (baseT x).check = false) : (remedyT lam x hl).Progressive := by
  intro s b s' b' hp hc
  have hb' : b'.1 = 1 := by
    by_contra h
    have : (remedyT lam x hl).cost s' b' = 0 := by simp [remedyT, h]
    linarith
  have hsb : s = 0 ∧ b = (1, 0) := by
    rw [preventedT_eq] at hp
    by_contra h
    rw [if_neg h] at hp
    exact lt_irrefl _ hp
  have hP := progressive (baseT x) hl s b s' b' (by rw [prevented_eq]; rw [preventedT_eq] at hp; exact hp)
    (by show (0 : ℝ) < if b'.1 = 1 then 1 else 0; rw [if_pos hb']; norm_num)
  have nb : ¬ DB b := by rw [hsb.2]; simp [DB]
  have nb' : ¬ DB b' := fun h => by have := h.2.1; omega
  have e1 : (CL lam).welfare x s b = C₁.welfare (baseT x) s b := welfare_out nb x s
  have e2 : (CL lam).welfare x s' b' = C₁.welfare (baseT x) s' b' := welfare_out nb' x s'
  have e3 : (CL lam).welfare (mapT (fun l => {l with check := true}) x) s' b' =
      C₁.welfare {baseT x with check := true} s' b' := by
    rw [welfare_out nb']; simp
  have p1 : (remedyT lam x hl).prevented s b = (remedyS (baseT x) hl).prevented s b := by
    rw [preventedT_eq, prevented_eq]
  have p2 : (remedyT lam x hl).prevented s' b' = (remedyS (baseT x) hl).prevented s' b' := by
    rw [preventedT_eq, prevented_eq]
  rw [e1, e2, e3, p1, p2]
  exact hP

theorem checkPremiseT : Checks.CheckPremiseC (CL lam) (instT lam).holder (instT lam).toControl where
  holder_actor _ := rfl
  office x hf o hn := by
    fin_cases o
    · have hl : (baseT x).check = false := by
        cases h : (baseT x).check
        · rfl
        · exact absurd ⟨1, not_sameT_10, Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨mapT _ x, FeasL.mapT (keepsD_check true) hf, remedyT lam x hl, rfl, Or.inl ⟨rfl, rfl, by simp⟩,
        worthT x hl, progressiveT x hl⟩
    · exact absurd ⟨0, not_sameT_01, Or.inr ⟨rfl, rfl⟩⟩ hn
  act x hf a _ hn := by
    have hl : (baseT x).check = false := by
      cases h : (baseT x).check
      · rfl
      · exact absurd ⟨0, 1, not_sameT_01, by simp [h], by simp [h]⟩ hn
    exact ⟨mapT _ x, FeasL.mapT (keepsD_check true) hf, remedyT lam x hl, by simp [remedyT], by simp [remedyT],
      worthT x hl, progressiveT x hl⟩

theorem reassignT : Subsidiarity.Reassign (CL lam) (instT lam).move (instT lam).can where
  feasible _ hf _ j _ := FeasL.mapT (keepsD_level j) hf
  assigned x _ j := by simp [instT]
  self x _ _ _ := by rcases x with l | q <;> rfl
  twice x _ _ _ _ _ := by rcases x with l | q <;> rfl

theorem welfareT_level (x : LawT) (s : Fin 3) (c : ℕ × Fin 3) :
    (CL lam).welfare (mapT (fun l => {l with level := 0}) x) s c =
      (CL lam).welfare (mapT (fun l => {l with level := 1}) x) s c + if c = (0, 0) then 1 else 0 := by
  rw [welfare_mapT (keepsD_level 0), welfare_mapT (keepsD_level 1)]
  have h := welfare_level (baseT x) s c
  have e : ({baseT x with level := 1} : LawS) = {{baseT x with level := 1} with level := 1} := rfl
  simp only at h ⊢
  rw [h]
  ring

theorem level_paretoBetterT (x : LawT) (t : Unit) :
    (CL lam).ParetoBetter ((instT lam).move x t 0) ((instT lam).move x t 1) :=
  ⟨fun s c => by
    show (CL lam).welfare (mapT (fun l => {l with level := 1}) x) s c ≤ (CL lam).welfare (mapT (fun l => {l with level := 0}) x) s c
    rw [welfareT_level]; split_ifs <;> norm_num,
  0, (0, 0), by
    show (CL lam).welfare (mapT (fun l => {l with level := 1}) x) 0 (0, 0) <
      (CL lam).welfare (mapT (fun l => {l with level := 0}) x) 0 (0, 0)
    rw [welfareT_level, if_pos rfl]; linarith⟩

theorem capableT_all (j : Fin 2) (t : Unit) : Contract.Capable (CL lam) (instT lam).move (instT lam).can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun x _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
  exact Contract.prefers_of_le (level_paretoBetterT x t).1

theorem devolutionT : Subsidiarity.DevolutionC (CL lam) (instT lam).move (instT lam).can :=
  ⟨fun x _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
    exact (Contract.superior_of_paretoBetter (level_paretoBetterT x t)).2⟩

theorem unableT : Subsidiarity.UnableC (CL lam) (instT lam).move (instT lam).can :=
  ⟨fun _ _ t hn => absurd (capableT_all _ t) hn⟩

theorem sufferingT_star (s : Fin 3) (b : ℕ × Fin 3) : (CL lam).suffering (.inl lStar) s b = 0 := sufS_star s _

theorem not_sparesT (x : LawT) : ¬ Suffering.Spares (CL lam) x (.inl lStar) :=
  Joint.not_spares_of_no_suffering (C := (CL lam)) sufferingT_star x

theorem triageAtT : Suffering.TriageAt (CL lam) (.inl lStar) :=
  Joint.triageAt_of_no_suffering (C := (CL lam)) sufferingT_star

theorem le_libertyT (x : LawT) (s : Fin 3) (c : ℕ × Fin 3) :
    (CL lam).welfare x s c ≤ (CL lam).welfare (mapT (fun l => {l with liberty := true}) x) s c := by
  rw [welfare_mapT (keepsD_liberty true)]
  have h := le_liberty (baseT x) s c
  simp only at h ⊢
  linarith

theorem sovereignT : Freedom.Sovereign (CL lam) (instT lam).competent (instT lam).lift :=
  ⟨fun x b _ s _ _ _ _ => le_libertyT x s b⟩

theorem oneEarthGenT : Environment.OneEarthGen (CL lam) := oneEarthGen_of_chS (CL lam) (fun _ => rfl) ⟨0⟩

theorem presentEnvT : PresentEnv (CL lam) 2 := ⟨fun x _ => by rcases x with l | q <;> rfl⟩

theorem mattersEnoughT : Environment.MattersEnough (CL lam) 2 2 0 1 0 :=
  Joint.mattersEnough_of_amenity (fun _ _ e _ _ => show e ≤ 2 + (e - 2) by linarith) (fun _ _ => le_rfl)

theorem badMinorityT : BadMinority (CL lam) := ⟨badMinority.1⟩

theorem premisesV3T : Derived.PremisesV3 (CL lam) (instT lam) (.inl lStar) where
  equal_rights := premiseAmongT _
  measures_matter := measuresMatterT
  checks := checkPremiseT
  reassign := reassignT
  devolution := devolutionT
  unable := unableT
  triage := triageAtT
  sovereign := sovereignT
  one_earth := oneEarthGenT
  environment := ⟨2, 2, 0, 1, 0, presentEnvT, mattersEnoughT, .inl lStar, star_feasibleT, floor_starT⟩

def permitsT (x : LawT) : Prop := (baseT x).check = false

def killsT (x : LawT) : Prop := (baseT x).measure = false

def bansUseT (x : LawT) : Prop := (baseT x).animal = 2

noncomputable abbrev rulesT (lam : ℝ) : List (Set LawT) :=
  (CL lam).TRulesV5 (instT lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsT killsT

theorem star_freeT : ∀ b y, (CL lam).free (.inl lStar) b y := fun _ _ => Or.inl rfl

theorem star_meets_rulesT : ∀ R ∈ (rulesT lam), (.inl lStar : LawT) ∈ R := by
  intro R hR
  simp only [rulesT, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free (instT lam).toLiberties star_freeT
  · show ¬ permitsT (.inl lStar)
    simp [permitsT, baseT, lStar]
  · show ¬ killsT (.inl lStar)
    simp [killsT, baseT, lStar]

theorem star_mem_orderLT : (.inl lStar : LawT) ∈ (CL lam).OrderL (instT lam) 2 (rulesT lam) := by
  have hP := Derived.justified_principlesV3 (instT lam) justified_star premisesV3T
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rulesT)
    (Derived.justified_veiledV3 (instT lam) justified_star premisesV3T) (Contract.weighedFreedomStrict_of_free star_freeT)
    hP.checks_and_balances hP.equal_rights floor_starT

theorem orderL_meetsT {x : LawT} (hl : x ∈ (CL lam).OrderL (instT lam) 2 (rulesT lam)) : ∀ R ∈ (rulesT lam), x ∈ R :=
  Contract.orderL_mem_rules hl ⟨.inl lStar, star_feasibleT, star_meets_rulesT⟩

theorem orderLT_binds {x : LawT} (hl : x ∈ (CL lam).OrderL (instT lam) 2 (rulesT lam)) :
    x ∈ (CL lam).PaternalismRules (instT lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsT x ∧
      ¬ killsT x :=
  ⟨orderL_meetsT hl ((CL lam).PaternalismRules (instT lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesT, Contract.TRulesV5]),
    orderL_meetsT hl (Contract.TortureRule (CL lam) permitsT) (by simp [rulesT, Contract.TRulesV5]),
    orderL_meetsT hl (Contract.SacrificeRule (CL lam) killsT) (by simp [rulesT, Contract.TRulesV5])⟩

noncomputable def furtherT (lam : ℝ) : Set LawT := (CL lam).TortureRule permitsT ∩ (CL lam).SacrificeRule killsT

theorem star_mem_furtherT : (.inl lStar : LawT) ∈
    (CL lam).PaternalismRules (instT lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩ (furtherT lam) :=
  ⟨Contract.mem_paternalismRules_of_free (instT lam).toLiberties star_freeT,
    by show ¬ permitsT (.inl lStar); simp [permitsT, baseT, lStar],
    by show ¬ killsT (.inl lStar); simp [killsT, baseT, lStar]⟩

theorem star_mem_orderRT :
    (.inl lStar : LawT) ∈ (CL lam).OrderR (instT lam) 2 (fun _ _ _ => False) (fun _ _ _ => False) (furtherT lam) := by
  have hP := Derived.justified_principlesV3 (instT lam) justified_star premisesV3T
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justified_star star_mem_furtherT,
      fun h => absurd ⟨.inl lStar, star_mem_furtherT, star_feasibleT⟩ h⟩
    (Derived.justified_veiledV3 (instT lam) justified_star premisesV3T) (Contract.weighedFreedomStrict_of_free star_freeT)
    hP.checks_and_balances hP.equal_rights floor_starT

theorem orderR_meetsT {x : LawT}
    (hl : x ∈ (CL lam).OrderR (instT lam) 2 (fun _ _ _ => False) (fun _ _ _ => False) (furtherT lam)) : x ∈ (furtherT lam) :=
  Contract.orderR_no_derogation hl ⟨.inl lStar, star_mem_furtherT, star_feasibleT⟩

theorem paternalism_bitesT :
    (.inl lBad : LawT) ∉ (CL lam).PaternalismRules (instT lam).toLiberties (fun _ _ _ => False) (fun _ _ _ => False) := by
  refine fun h => h.1 (0, 0) () (by simp [baseT, lBad, lStar, linS]) (by simp [instT, mapT, FeasL, lBad, lStar]) ?_
  have e : (CL lam).judged (instT lam).competent (.inl lBad) ((instT lam).lift (.inl lBad) (0, 0) ()) (0, 0) =
      (CL lam).welfare (.inl {lBad with liberty := true}) := by
    funext s c
    simp only [Contract.judged]
    split_ifs
    · exact max_eq_left (le_liberty lBad s c)
    · rfl
  rw [e]
  exact (Contract.superior_of_paretoBetter (C := C₁) ⟨le_liberty lBad, 0, (0, 0), by
    rw [welfare_liberty rfl, if_pos rfl]; linarith⟩).1

noncomputable def fundT (lam : ℝ) : Fund (CL lam) where
  victims := {(1, 0)}
  payers := {(2, 0)}
  base x s b := (CL lam).welfare x s b - (if b = (1, 0) then harmS (baseT x).check s (1, false) else 0) +
    (if b = (2, 0) then harmS (baseT x).check s (1, false) else 0)
  fromFines _ _ := 0
  levy x s b := if b = (2, 0) then harmS (baseT x).check s (1, false) else 0
  payout x s b := if b = (1, 0) then harmS (baseT x).check s (1, false) else 0
  fromFines_nonneg _ _ := le_rfl
  levy_nonneg x s b := by
    split_ifs
    · exact harmS_nonneg _ _ _
    · exact le_rfl
  payout_nonneg x s b := by
    split_ifs
    · exact harmS_nonneg _ _ _
    · exact le_rfl
  levy_out x s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  payout_out x s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  balance x s := by simp
  welfare_eq _ _ _ := by ring

theorem fundT_victims : (fundT lam).victims.Nonempty := ⟨(1, 0), Finset.mem_singleton_self _⟩

theorem superior_inl {l l' : LawS} (h : C₁.Superior l l') : (CL lam).Superior (.inl l) (.inl l') := h

theorem paretoBetter_inl {l l' : LawS} (h : C₁.ParetoBetter l l') : (CL lam).ParetoBetter (.inl l) (.inl l') := h

theorem not_justified_inl {l : LawS} (h : ¬ C₁.Justified l) : ¬ (CL lam).Justified (.inl l) :=
  fun hj => h ⟨hj.1, fun l' hl' => hj.2 (.inl l') hl'⟩

noncomputable def recountT (lam : ℝ) : Population.Recount (CL lam) (CL' lam) where
  law := Equiv.refl _
  feasible_iff _ := Iff.rfl
  state := Equiv.refl _
  prob_eq _ := rfl
  lin := Equiv.refl _
  standing_eq _ := rfl
  horizon T L := by
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨linS b, hb, h⟩
    · rintro ⟨b, hb, h⟩
      have hL : b = L := h
      subst hL
      obtain ⟨n, c⟩ := b
      exact ⟨(n, if c then 1 else 0), hb, by cases c <;> simp [linS]⟩
  gen₁ := copiesShareGen
  gen₂ b b' h := by
    have e : b = b' := h
    rw [e]
  u x s L := welT x s L
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

def ncT (lam : ℝ) : Population.NeverCreated (CL lam) 3 where
  created x b := ¬ ((baseT x).sustain = true ∧ (baseT x).animal ≠ 0 ∧ b = (9, 0))
  absent x s b h := by
    obtain ⟨-, -, rfl⟩ := not_not.1 h
    rw [welfare_out (by simp [DB])]
    exact ncS.absent (baseT x) s (9, 0) h

theorem ncT_real : ¬ (ncT lam).created (.inl lStar) (9, 0) ∧ (ncT lam).created (.inl lDeplete) (9, 0) :=
  ⟨by simp [ncT, baseT, lStar], by simp [ncT, baseT, lDeplete, lStar]⟩

theorem not_checkedT : ¬ (CL lam).CheckedC (instT lam).holder (instT lam).toControl (.inl lNoCheck) := by
  intro hc
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · exact absurd h1.2.2 (by simp [baseT, lNoCheck, lStar])
  · exact absurd h1.2 (by show ¬ ((0 : Fin 2) = 1); decide)

theorem not_forGoodT : ¬ (CL lam).ProtectsEnvForGood (.inl lDeplete) := not_forGood rfl

theorem transfersT_one : Contract.Transfers (CL lam) {(0, 0)} := fun l' hl' τ hτ =>
  ⟨l', hl', fun s b => by
    have h0 := hτ s
    rw [Finset.sum_singleton] at h0
    split_ifs with hb
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [h0, add_zero]
    · rw [add_zero]⟩

theorem transfersT_card {G : Finset (ℕ × Fin 3)} (hT : Contract.Transfers (CL lam) G) : G.card ≤ 1 :=
  JointAllBound.premisesV3_transfers_card premisesV3T hT

def G34 : Finset (ℕ × Fin 3) := {(3, 0), (4, 0)}

theorem G34_D : ∀ b ∈ G34, DB b := JointAllII.G34_D

alias welS_deplete_3 := JointAllII.welS_deplete_3

alias welS_deplete_4 := JointAllII.welS_deplete_4

def lDeplete0 : LawS := {lDeplete with animal := 0}

theorem welS_deplete0_4 (s : Fin 3) : welS lDeplete0 s (4, false) = -1 :=
  JointAllII.welS_deplete0_4 s

alias welS_star_3 := JointAllII.welS_star_3

noncomputable def τ34 : Fin 3 → ℕ × Fin 3 → ℝ := fun _ b =>
  if b = (3, 0) then 1 / 2 else if b = (4, 0) then -(1 / 2) else 0

theorem reach34 : ∀ s, ∀ b ∈ G34,
    Contract.WithinReach (CL lam) s b ((CL lam).welfare (.inl lDeplete) s b + τ34 s b) := by
  intro s b hb
  simp only [G34, Finset.mem_insert, Finset.mem_singleton] at hb
  have h3 : linS ((3, 0) : ℕ × Fin 3) = (3, false) := by simp [linS]
  have h4 : linS ((4, 0) : ℕ × Fin 3) = (4, false) := by simp [linS]
  rcases hb with rfl | rfl
  · refine Contract.withinReach_of_between (l₁ := .inl lDeplete) (l₂ := .inl lStar)
      (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar]) star_feasibleT ?_ ?_
    · show welS lDeplete s (linS (3, 0)) ≤ welS lDeplete s (linS (3, 0)) + τ34 s (3, 0)
      simp [τ34]
    · show welS lDeplete s (linS (3, 0)) + τ34 s (3, 0) ≤ welS lStar s (linS (3, 0))
      rw [h3, welS_deplete_3, welS_star_3]; norm_num [τ34]
  · refine Contract.withinReach_of_between (l₁ := .inl lDeplete0) (l₂ := .inl lDeplete)
      (show FeasL lam (.inl lDeplete0) by simp [FeasL, lDeplete0, lDeplete, lStar])
      (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar]) ?_ ?_
    · show welS lDeplete0 s (linS (4, 0)) ≤ welS lDeplete s (linS (4, 0)) + τ34 s (4, 0)
      rw [h4, welS_deplete0_4, welS_deplete_4]; norm_num [τ34]
    · show welS lDeplete s (linS (4, 0)) + τ34 s (4, 0) ≤ welS lDeplete s (linS (4, 0))
      norm_num [τ34]

noncomputable def τc (lam : ℝ) : Fin 3 → ℕ × Fin 3 → ℝ := fun _ b =>
  if b = (3, 0) then 1 / lam else if b = (4, 0) then -1 else 0

theorem paid_τc (hlam : 0 < lam) (s : Fin 3) :
    Contract.paid (CL lam) G34 (τc lam) s = lam * Contract.received (CL lam) G34 (τc lam) s := by
  have hp : 0 ≤ 1 / lam := by positivity
  simp only [Contract.paid, Contract.received, G34, Finset.sum_pair (show ((3, 0) : ℕ × Fin 3) ≠ (4, 0) by decide), τc]
  simp only [if_true, show ((4, 0) : ℕ × Fin 3) ≠ (3, 0) by decide, if_false]
  rw [max_eq_right (by linarith : -(1 / lam) ≤ 0), max_eq_left (by norm_num : (0 : ℝ) ≤ - -1),
    max_eq_left hp, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
  field_simp
  ring

theorem transfer_realisedL (hlam : 1 ≤ lam) :
    ∃ l'' ∈ (CL lam).feasible, Contract.WithTransfers (CL lam) G34 l'' (.inl lDeplete) (τc lam) := by
  have hl0 : 0 < lam := by linarith
  have hinv : 1 / lam ≤ 1 := by rw [div_le_one hl0]; exact hlam
  have hp : 0 ≤ 1 / lam := by positivity
  refine (wastefulTransfers_D hlam G34_D) _ (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar]) _
    (fun s => (paid_τc hl0 s).ge) (fun s b hb => ?_)
  simp only [G34, Finset.mem_insert, Finset.mem_singleton] at hb
  have h3 : linS ((3, 0) : ℕ × Fin 3) = (3, false) := by simp [linS]
  have h4 : linS ((4, 0) : ℕ × Fin 3) = (4, false) := by simp [linS]
  rcases hb with rfl | rfl
  · refine Contract.withinReach_of_between (l₁ := .inl lDeplete) (l₂ := .inl lStar)
      (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar]) star_feasibleT ?_ ?_
    · show welS lDeplete s (linS (3, 0)) ≤ welS lDeplete s (linS (3, 0)) + τc lam s (3, 0)
      simp only [τc, if_true]; linarith
    · show welS lDeplete s (linS (3, 0)) + τc lam s (3, 0) ≤ welS lStar s (linS (3, 0))
      rw [h3, welS_deplete_3, welS_star_3]; simp only [τc, if_true]; linarith
  · refine Contract.withinReach_of_between (l₁ := .inl lDeplete0) (l₂ := .inl lDeplete)
      (show FeasL lam (.inl lDeplete0) by simp [FeasL, lDeplete0, lDeplete, lStar])
      (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar]) ?_ ?_
    · show welS lDeplete0 s (linS (4, 0)) ≤ welS lDeplete s (linS (4, 0)) + τc lam s (4, 0)
      rw [h4, welS_deplete0_4, welS_deplete_4]; norm_num [τc]
    · show welS lDeplete s (linS (4, 0)) + τc lam s (4, 0) ≤ welS lDeplete s (linS (4, 0))
      norm_num [τc]

theorem τc_ne (hlam : 0 < lam) : τc lam 0 (3, 0) ≠ 0 := by
  simp only [τc, if_true]; positivity

theorem welS_ind_le_merged (b : LawS) {n : ℕ} (hn : 2 ≤ n) : welS b 0 (n, false) ≤ welS b 0 (n, true) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp only [welS, sufS, restS, harmS, Prod.mk.injEq, h0, h1, false_and, and_false, if_false, Bool.false_eq_true,
    Bool.true_eq_false, and_true]
  have e : ((0 : Fin 3) = 2) = False := by simp
  simp only [e, false_and, and_false, if_false]
  split_ifs <;> linarith

theorem welS_deplete_merged {n : ℕ} (hn : 2 ≤ n) : welS lDeplete 0 (n, false) = welS lDeplete 0 (n, true) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [welS, sufS, restS, harmS, lDeplete, lStar, h0, h1]

theorem if_G34 (s : Fin 3) (b : ℕ × Fin 3) [Decidable (b ∈ G34)] : (if b ∈ G34 then τ34 s b else 0) = τ34 s b := by
  by_cases h : b ∈ G34
  · rw [if_pos h]
  · rw [if_neg h]
    simp only [G34, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [τ34, h.1, h.2]

theorem phiL_τ34 (lam : ℝ) (n : ℕ) :
    phiL lam (τ34 0 (n, 0)) = (if n = 3 then lam / 2 else 0) + (if n = 4 then -(1 / 2) else 0) := by
  by_cases h3 : n = 3
  · subst h3; simp [τ34, phiL]; ring
  · by_cases h4 : n = 4
    · subst h4; simp [τ34, phiL]
    · simp [τ34, phiL, h3, h4]

theorem noFree_G34 (hlam : 1 < lam) : JointWitness.NoFreeTransfers (CL lam) G34 := by
  refine ⟨.inl lDeplete, (show FeasL lam (.inl lDeplete) by simp [FeasL, lDeplete, lStar]), τ34,
    fun s => by rw [G34, Finset.sum_pair (by decide)]; simp [τ34], reach34, ?_⟩
  rintro ⟨l'', hl'', hw⟩
  rcases l'' with b | q
  · have h3 := hw 0 (3, 0)
    have h3' := hw 0 (3, 1)
    rw [if_G34] at h3 h3'
    have e1 : (CL lam).welfare (.inl b) 0 (3, 1) = welS b 0 (3, true) := rfl
    have e2 : (CL lam).welfare (.inl lDeplete) 0 (3, 1) = welS lDeplete 0 (3, true) := rfl
    have e3 : (CL lam).welfare (.inl b) 0 (3, 0) = welS b 0 (3, false) := rfl
    have e4 : (CL lam).welfare (.inl lDeplete) 0 (3, 0) = welS lDeplete 0 (3, false) := rfl
    have hb3 : welS b 0 (3, false) = welS b 0 (3, true) := by simp [welS, sufS, restS, harmS]
    rw [e1, e2] at h3'
    rw [e3, e4, welS_deplete_merged (by norm_num), hb3] at h3
    have : τ34 0 (3, 1) = 0 := by simp [τ34]
    have h12 : τ34 0 (3, 0) = 1 / 2 := by simp [τ34]
    linarith
  · have hf : FeasL lam (.inr q) := hl''
    obtain ⟨-, -, N, hN⟩ := hf
    have key : ∀ n, InD (n, false) → τ34 0 (n, 0) ≤ q.2 0 n - welS q.1 0 (n, false) := by
      intro n hn
      have hn2 : 2 ≤ n := hn.2.1
      have hD : DB (n, 0) := ⟨rfl, hn.2.1, hn.2.2⟩
      have hnD : ¬ DB (n, 1) := fun h => by simp [DB] at h
      have ha := hw 0 (n, 0)
      have hb := hw 0 (n, 1)
      rw [if_G34] at ha hb
      have hτ1 : τ34 0 (n, 1) = 0 := by simp [τ34]
      have ea : (CL lam).welfare (.inr q) 0 (n, 0) = q.2 0 n := by
        rw [welfare_def, linS_ind]; exact welT_inr_D hl'' 0 n hn
      have eb : (CL lam).welfare (.inr q) 0 (n, 1) = welS q.1 0 (n, true) := by
        rw [welfare_out hnD]; rfl
      have ec : (CL lam).welfare (.inl lDeplete) 0 (n, 0) = welS lDeplete 0 (n, false) := by
        rw [welfare_def, linS_ind]; rfl
      have ed : (CL lam).welfare (.inl lDeplete) 0 (n, 1) = welS lDeplete 0 (n, true) := rfl
      rw [ea, ec] at ha
      rw [eb, ed, hτ1, add_zero, ← welS_deplete_merged hn2] at hb
      have := welS_ind_le_merged q.1 hn2
      linarith
    have hin3 : InD ((3 : ℕ), false) := ⟨rfl, by norm_num, by norm_num⟩
    by_cases hN3 : N ≤ 3
    · have h := (hN 0).1 3 hN3 hin3
      have k := key 3 hin3
      have : τ34 0 (3, 0) = 1 / 2 := by simp [τ34]
      rw [h, sub_self] at k
      linarith
    · have h3mem : 3 ∈ DSet N := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hin3⟩
      have hle : ∑ n ∈ DSet N, phiL lam (τ34 0 (n, 0)) ≤ ∑ n ∈ DSet N, phiL lam (q.2 0 n - welS q.1 0 (n, false)) :=
        Finset.sum_le_sum fun n hn => phiL_mono hlam.le (key n (Finset.mem_filter.1 hn).2)
      have hsum : ∑ n ∈ DSet N, phiL lam (τ34 0 (n, 0)) =
          (if 3 ∈ DSet N then lam / 2 else 0) + (if 4 ∈ DSet N then -(1 / 2) else 0) := by
        simp only [phiL_τ34, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [hsum, if_pos h3mem] at hle
      have h4 : -(1 / 2 : ℝ) ≤ if 4 ∈ DSet N then -(1 / 2) else 0 := by split_ifs <;> norm_num
      have := (hN 0).2
      linarith

theorem τ34_ne : τ34 0 (3, 0) ≠ 0 := by norm_num [τ34]

theorem not_transfers_G34 : ¬ Contract.Transfers (CL lam) G34 := fun hT => by
  have := transfersT_card hT
  rw [G34, Finset.card_pair (by decide)] at this
  omega

alias DB_infinite := JointAllII.DB_infinite

def JointL (W : World) (C : Contract W) (lam : ℝ) : Prop :=
    ∃ (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills bansUse : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ)
      (W₂ : World) (C₂ : Contract W₂) (R : Population.Recount C C₂) (D : Set W.Being),

      (∀ a : W.Being, W.kind a = .human ∨ W.kind a = .merged) ∧ (∀ L L' : W.Lineage, C.standing L = C.standing L') ∧
      (∃ a a' : W.Being, a ≠ a' ∧ W.lineage a = W.lineage a' ∧ W.kind a = .merged ∧ copies a = 2) ∧

      Contract.CopiesShareGen W ∧ (∀ a : W₂.Being, W₂.kind a = .human ∨ W₂.kind a = .merged) ∧
      (∀ a : W₂.Being, copies a = 1) ∧ (∀ l' : C.Law, C₂.Justified (R.law l') ↔ C.Justified l') ∧

      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
        l' ∈ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permits l' ∧
          ¬ kills l') ∧
      (OpenVeil.ofContract C hh).Justified l ∧ ByCapacity C cap w ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') ∧
      Contract.Spares C l₀ l d ∧ ¬ C.Justified l₀ ∧ Contract.SocialCost C G l₀ l κ 1 0 ∧ Contract.Waste C G l₀ l ∧
      Contract.Tenancy C l₀ l host b ∧ Contract.Continues C ∧ Contract.BadTogether C h h ∧
      l ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills) ∧
      (∀ l' ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills),
        ¬ permits l' ∧ ¬ kills l') ∧
      Contract.Unharmed C l₀ l b ∧ C.ParetoBetter l l₀ ∧
      Contract.Alloc C G l₀ Finset.univ base v go₀ ∧ Contract.Alloc C G l Finset.univ base v (fun s i => 0 < v s i) ∧
      Contract.Sorting v (fun s i => 0 < v s i) ∧
      (∃ s, ∃ i ∈ (Finset.univ : Finset (Fin 4)), (go₀ s i ∧ ¬ 0 < v s i ∧ v s i < 0) ∨
        (0 < v s i ∧ ¬ go₀ s i ∧ 0 < v s i)) ∧
      Contract.RegressiveTransfer C G l₀ l 2 ∧
      Contract.Captured C h l l₁ nv gv cv ∧ cv host < gv host ∧
      Contract.Saving C l₀ l b (fun _ => 1) ∧ Contract.Costlier C G l₀ l (fun _ => 1) ∧
      Contract.Burns C G l₀ l (fun _ => 1) ∧ Contract.Transfers C G ∧
      (∃ l₂ : C.Law, Contract.OperatesAs C l₀ l₂ ∧ l₀ ≠ l₂ ∧ C.Superior l l₂) ∧

      Corporations.ControlTogether C I.toControl ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ W.lineage a ≠ W.lineage a') ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ a ≠ a') ∧

      (∃ (N : Population.NeverCreated C 3) (lD : C.Law) (c : W.Being), W.kind c = .human ∧ ¬ N.created l c ∧
        N.created lD c ∧ (∀ s, C.welfare lD s c < 3) ∧ C.Superior l lD ∧ ¬ C.Justified lD) ∧

      (∃ (lN : C.Law) (cost concern : C.State → W.Being → ℝ), AnimalConcern C l lN cost concern ∧
        (∀ s a, cost s a ≤ concern s a) ∧ (∃ s a, cost s a < concern s a) ∧ (∃ s a, 0 < cost s a) ∧
        lN ∈ C.feasible ∧ C.Superior l lN ∧ ¬ C.Justified lN) ∧

      (∀ l' ∈ C.feasible, ¬ bansUse l') ∧ (∃ l', bansUse l' ∧ C.ParetoBetter l l') ∧

      (∃ (lN : C.Law) (Rm : Finset W.Being) (e : ℝ) (base' loss : C.State → W.Being → ℝ),
        Contract.ExitCap C lN l Rm e base' loss ∧ 0 < e ∧ (∃ s, ∃ r ∈ Rm, e < loss s r) ∧ ¬ C.Justified lN) ∧
      (∃ (c v' : W.Being) (lA : C.Law), Profession.FutureHarm C c v' lA l ∧ ¬ C.Justified lA) ∧
      (∃ (cl : W.Being) (lB : C.Law), Profession.OwnerLiability C cl lB l ∧ ¬ C.Justified lB) ∧
      (∃ l' : C.Law, Remedies.Burdens C l l' ∧ ¬ C.Justified l') ∧
      (∃ (k t : W.Being) (lU : C.Law), Contract.GuardianCheck C k t lU l ∧ W.actor k ∧
        (∃ s, ¬ C.bad s k ∧ C.welfare lU s t = C.welfare l s t) ∧ ¬ C.Justified lU) ∧

      (∃ (k t : W.Being) (lA : C.Law), Contract.Harms C k t lA l ∧ W.actor k ∧ ¬ C.Justified lA) ∧
      (∃ (x y : W.Being) (lN : C.Law), Contract.Abuse C x y 0 2 lN l ∧ x ≠ y) ∧
      (∃ (y : W.Being) (err : C.State → Prop) (_ : DecidablePred err) (lW : C.Law),
        Contract.WrongedOnly C y 2 err lW l ∧ ∃ s, err s) ∧
      (∃ (G' : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (y : C.State → ℝ),
        Contract.Regulation C G' l lr base 0 y ∧ ∃ s, y s < 0) ∧
      (∃ (lD : C.Law) (w V c : W.Being → ℝ), International.SureLoss C lD l w V c ∧ (∃ b, 0 < V b) ∧
        ¬ C.Justified lD) ∧
      (∃ (G' : Finset W.Being) (lU : C.Law) (v : W.Being → ℝ), Contract.Fair C G' lU l v ∧
        ∃ s b, C.welfare lU s b < C.welfare l s b) ∧

      D.Infinite ∧ (∀ a ∈ D, W.kind a = .human) ∧
      (∀ G' : Finset W.Being, (∀ a ∈ G', a ∈ D) →
        Contract.CostlyTransfers C G' lam ∧ Contract.WastefulTransfers C G' lam) ∧

      (∃ (G' : Finset W.Being) (lT : C.Law) (τ : C.State → W.Being → ℝ), (∀ a ∈ G', a ∈ D) ∧ G'.card = 2 ∧
        lT ∈ C.feasible ∧ (∃ s a, τ s a ≠ 0) ∧ (∀ s, Contract.paid C G' τ s = lam * Contract.received C G' τ s) ∧
        (∃ l'' ∈ C.feasible, Contract.WithTransfers C G' l'' lT τ) ∧
        JointWitness.NoFreeTransfers C G' ∧ ¬ Contract.BoundedTransfers C G' ∧ ¬ Contract.Transfers C G') ∧

      (∀ G' : Finset W.Being, Contract.Transfers C G' → G'.card ≤ 1)

theorem jointL_CL (hlam : 1 < lam) : JointL socWorld (CL lam) lam :=
  ⟨(instT lam), .inl lStar, (fundT lam), permitsT, killsT, bansUseT, (0, 0), kind_ind 0, fun _ => 1, fun x => x / 2,
    .inl lNoRight, .inl lNoCheck, fun _ c => if c = (0, 0) then 1 else 0, {(0, 0)},
    fun s => (CL lam).welfare (.inl lStar) s (0, 0),
    (1, 0), (0, 0), fun _ => -2, fun _ _ => 1, fun _ i => provS lNoRight i, fun b => (CL lam).welfare (.inl lStar) 0 b,
    fun b => (CL lam).welfare (.inl lNoCheck) 1 b, fun b => (CL lam).welfare (.inl lNoCheck) 0 b, recWorld, (CL' lam), (recountT lam),
    {b | DB b},
    kind_all, fun _ _ => rfl, ⟨(0, 1), (0, 2), by decide, by simp [linS], by simp [kindS], copies_merged⟩,
    copiesShareGen, kind_rec, copies_rec, fun l' => (recountT lam).justified_iff l',
    justified_star, premisesV3T, badMinorityT, fundT_victims, star_mem_orderLT,
    ⟨.inl lBad, by simp [FeasL, lBad, lStar], paternalism_bitesT⟩,
    ⟨.inl lNoCheck, by simp [FeasL, lNoCheck, lStar], rfl⟩,
    ⟨.inl {lStar with measure := false}, by simp [FeasL, lStar], rfl⟩,
    fun _ hl' => orderLT_binds hl', (OpenVeil.justified_ofContract (CL lam) _ (.inl lStar)).2 justified_star,
    { byCapacityS with },
    ⟨.inl lNoCheck, by simp [FeasL, lNoCheck, lStar], not_checkedT⟩,
    ⟨.inl lDeplete, by simp [FeasL, lDeplete, lStar], not_forGoodT⟩,
    { spares with }, not_justified_inl noRight_not_justified, { socialCost with }, { waste with },
    { tenancy with }, continues, Contract.BadTogether.refl _, star_mem_orderRT, fun _ hl' => orderR_meetsT hl',
    unharmed, paretoBetter_one, { alloc_noRight with }, { alloc_star with }, sorting, errs, { regressive with },
    { captured with }, captured_real,
    { saving with }, { costlier with }, { burns with }, transfersT_one,
    ⟨.inl lNoLiberty, operatesAs.1, fun h => operatesAs.2 (Sum.inl.inj h), superior_noLiberty⟩,
    controlTogetherS, ⟨(0, 0), (3, 0), sameS_real.1, sameS_real.2.1⟩,
    ⟨(1, 1), (1, 2), sameS_real.2.2.1, sameS_real.2.2.2⟩,
    ⟨(ncT lam), .inl lDeplete, (9, 0), kind_ind 9, ncT_real.1, ncT_real.2, fun s => by
        show C₁.welfare lDeplete s (9, 0) < 3
        rw [deplete_child]; norm_num,
      nc_rejectsS.1, not_justified_inl nc_rejectsS.2⟩,
    ⟨.inl lNoProt, _, _, { concernS with },
      fun s b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num,
      ⟨0, (0, 0), by norm_num⟩, ⟨0, (2, 0), by norm_num⟩, noProt_feasible, aw_superior,
      not_justified_inl aw_rejects⟩,
    fun _ hl => hl.animal, ⟨.inl lBan, ban_limit.2.1, ban_limit.2.2⟩,
    ⟨.inl lNoExit, {(4, 0)}, 1, _, _, { exitCap with }, one_pos, ⟨0, (4, 0), Finset.mem_singleton_self _, by norm_num⟩,
      not_justified_inl exit_rejected⟩,
    ⟨(5, 0), (5, 1), .inl lNoWarn, { futureHarm with }, not_justified_inl futureHarm_rejected⟩,
    ⟨(6, 0), .inl lNoOwn, { ownerLiability with }, not_justified_inl ownerLiability_rejected⟩,
    ⟨.inl lBurden, { burdens with }, not_justified_inl (burdens.not_justified star_feasible)⟩,
    ⟨(8, 0), (8, 1), .inl lNoGuard, { guardianCheckS with }, rfl, ⟨0, guardian_bite.1, guardian_bite.2⟩,
      not_justified_inl guardian_rejected⟩,
    ⟨(8, 0), (8, 1), .inl lNoGuard, { JointAll.harmsS with }, rfl, not_justified_inl guardian_rejected⟩,
    ⟨(8, 0), (8, 1), .inl lNoGuard, { JointAll.abuseS with }, by decide⟩,
    ⟨(8, 1), fun s => s = 2, inferInstance, .inl lNoGuard, { JointAll.wrongedS with }, 2, rfl⟩,
    ⟨_, .inl lNoGuard, _, _, { JointAll.regulationS with }, 2, by norm_num⟩,
    ⟨.inl lNoGuard, _, _, _, { JointAll.sureLossS with }, ⟨(8, 1), by simp [linS]⟩,
      not_justified_inl guardian_rejected⟩,
    ⟨_, .inl lNoGuard, _, { JointAll.fairS with }, 2, (8, 1), JointAll.ward_loses⟩,
    DB_infinite, fun a ha => by
      obtain ⟨n, i⟩ := a
      obtain ⟨hi, -⟩ := ha
      simp only at hi
      subst hi
      exact kind_ind n,
    fun G' hG' => ⟨costlyTransfers_D hlam.le hG', wastefulTransfers_D hlam.le hG'⟩,
    ⟨G34, .inl lDeplete, τc lam, G34_D, by decide, by simp [FeasL, lDeplete, lStar], ⟨0, (3, 0), τc_ne (by linarith)⟩,
      paid_τc (by linarith), transfer_realisedL hlam.le, noFree_G34 hlam,
      fun hB => JointWitness.clash_free_transfers hB (noFree_G34 hlam), not_transfers_G34⟩,
    fun _ hT => transfersT_card hT⟩

theorem jointL_consistent (lam : ℝ) (hlam : 1 < lam) : ∃ (W : World) (C : Contract W), JointL W C lam :=
  ⟨socWorld, CL lam, jointL_CL hlam⟩

section PartB

open JointWitness Worlds Worlds.Tab3 Contract

theorem sum_phiL_gen {W : World} (C : Contract W) (G : Finset W.Being) (τ : C.State → W.Being → ℝ)
    (s : C.State) : ∑ b ∈ G, phiL lam (τ s b) = lam * received C G τ s - paid C G τ s := by
  simp only [received, paid, phiL_eq, Finset.sum_sub_distrib, Finset.mul_sum]

def adj (d : Fin 3 → Fin 3 → ℝ) (_s b : Fin 3) : ℝ := if b = 2 then 0 else d _s b

abbrev LJK (lam : ℝ) : Type :=
  {x : JL × (Fin 3 → Fin 3 → ℝ) // (∀ s b, wJ x.1 s b + adj x.2 s b ≤ 0) ∧ ∀ s, ∑ b ∈ GK, phiL lam (x.2 s b) ≤ 0}

noncomputable def wJK (lam : ℝ) (x : LJK lam) (s b : Fin 3) : ℝ := wJ x.1.1 s b + adj x.1.2 s b

theorem wJK_nonpos (x : LJK lam) (s b : Fin 3) : wJK lam x s b ≤ 0 := x.2.1 s b

noncomputable abbrev CJK (lam : ℝ) : Contract (Worlds.humans 3) := mk3 (LJK lam) (wJK lam) wJK_nonpos

noncomputable def emb (lam : ℝ) (j : JL) : LJK lam :=
  ⟨(j, fun _ _ => 0), fun s b => by simpa [adj] using wJ_nonpos j s b, fun s => by simp [phiL_zero]⟩

theorem welJK (x : LJK lam) (s b : Fin 3) : (CJK lam).welfare x s b = wJ x.1.1 s b + adj x.1.2 s b :=
  welfare_mk3 x s b

@[simp] theorem wJK_emb (j : JL) (s b : Fin 3) : wJK lam (emb lam j) s b = wJ j s b := by
  simp [wJK, emb, adj]

theorem welE (j : JL) (s b : Fin 3) : (CJK lam).welfare (emb lam j) s b = wJ j s b := by
  rw [welJK]; simp [emb, adj]

theorem sufE (j : JL) (s b : Fin 3) : (CJK lam).suffering (emb lam j) s b = -wJ j s b := by
  rw [show (CJK lam).suffering (emb lam j) s b = -wJK lam (emb lam j) s b from rfl]
  simp [wJK, emb, adj]

theorem states_K : (CJK lam).states = Finset.univ := rfl

theorem feasible_K (l : LJK lam) : l ∈ (CJK lam).feasible := Set.mem_univ l

noncomputable def scK (lam : ℝ) (x : LJK lam) : ℝ := scJ x.1.1

theorem hp_K : ∀ b : (Worlds.humans 3).Being, (Worlds.humans 3).kind b = .human := fun _ => rfl

theorem g3_K : BadMinority (CJK lam) := badMinority_mk3

noncomputable def tortureK (lam : ℝ) : RankedRules.Torture (CJK lam) (emb lam JL.tP) (emb lam JL.tB) where
  info _ _ := 0
  base s b := wJ .tB s b
  avert _ _ _ := 0
  avert_mono _ _ := monotone_const
  pain s b := wJ .tB s b - wJ .tP s b
  pain_nonneg s b := by simp only [wJ]; split_ifs <;> norm_num
  pain_some := ⟨0, 0, by simp [wJ]⟩
  welfare_T s b := by rw [welE]; ring
  welfare_B s b := by rw [welE]; ring

noncomputable def pairK (lam : ℝ) : RulesAbove.PairModel := ⟨_, (CJK lam), (emb lam JL.tP), (emb lam JL.tB)⟩

theorem ut_K : PremiseUT.UT {(pairK lam)} := fun M hM => by
  rw [Set.mem_singleton_iff] at hM
  subst hM
  exact Or.inl ⟨(tortureK lam), fun _ => le_rfl⟩

noncomputable def officeK (lam : ℝ) : ResidueRules.OfficeConsent (CJK lam) (emb lam JL.ocP) (emb lam JL.ocB) where
  u _ _ := 0
  a s b := wJ .ocB s b - wJ .ocP s b
  u_nonpos _ _ := le_rfl
  a_nonneg s b := by simp only [wJ]; split_ifs <;> norm_num
  welfare_eq s b := by rw [welE, welE]; ring

theorem officeK_abused : ∃ s b, 0 < (officeK lam).a s b := ⟨2, 0, by simp [officeK, wJ]⟩

noncomputable def ledgerK (lam : ℝ) : Ledger (CJK lam) where
  out _ _ _ := 0
  burden l s b := -(CJK lam).welfare l s b
  receipt _ _ _ := 0
  welfare_eq _ _ _ := by ring

noncomputable def sanctionK (lam : ℝ) : Sanctions.ErrorSanction (ledgerK lam) (emb lam JL.sR) (emb lam JL.sI) where
  wrong s b := s = 0 ∧ b = 1
  D _ := 3
  served _ _ := 3
  κ := 1 / 2
  same_conduct := rfl
  same_receipt _ _ := rfl
  irr_wrong s b h := by
    obtain ⟨rfl, rfl⟩ := h
    simp [ledgerK, welE, wJK_emb, neg_neg, wJ]
  rev_wrong s b h := by
    obtain ⟨rfl, rfl⟩ := h
    simp [ledgerK, welE, wJK_emb, neg_neg, wJ]; norm_num
  rest s b h := by
    simp only [ledgerK, welE, wJK_emb, neg_neg, wJ]
    rw [if_neg h, if_neg h]
  served_nonneg _ _ := by norm_num
  served_le _ _ := le_rfl
  κ_nonneg := by norm_num
  κ_le := by norm_num

theorem db_floorK (s b : Fin 3) :
    (∑ t ∈ (CJK lam).states, (CJK lam).prob t * (CJK lam).welfare (emb lam JL.dE) t b) / mass (CJK lam) ≤ (CJK lam).welfare (emb lam JL.dN) s b := by
  rw [mass_mk3, states_K]
  simp only [welE, wJK_emb, neg_neg, prob_mk3, one_mul, Fin.sum_univ_three, wJ]
  fin_cases b <;> fin_cases s <;> simp <;> norm_num

theorem db_strictK : (CJK lam).expect id (emb lam JL.dE) 0 < (CJK lam).expect id (emb lam JL.dN) 0 := by
  simp only [Contract.expect, states_K, welE, wJK_emb, neg_neg, prob_mk3, one_mul, id, Fin.sum_univ_three, wJ]
  norm_num

theorem hu_K : (∀ s : Fin 3, s ≠ 0 → (CJK lam).welfare (emb lam JL.hE) s 0 = (CJK lam).welfare (emb lam JL.hN) s 0) ∧
    (CJK lam).welfare (emb lam JL.hE) 0 0 < (CJK lam).welfare (emb lam JL.hN) 0 0 ∧ ∀ s b, b ≠ 0 → (CJK lam).welfare (emb lam JL.hE) s b = (CJK lam).welfare (emb lam JL.hN) s b := by
  refine ⟨fun s hs => ?_, ?_, fun s b hb => ?_⟩
  · simp [welE, wJK_emb, neg_neg, wJ, ResidueRules2.Models.wH, hs]
  · simp [welE, wJK_emb, neg_neg, wJ, ResidueRules2.Models.wH]; norm_num
  · simp [welE, wJK_emb, neg_neg, wJ, ResidueRules2.Models.wH, hb]

theorem hu_superiorK : (CJK lam).Superior (emb lam JL.hN) (emb lam JL.hE) :=
  superior_of_paretoBetter ⟨fun s b => by
      simp only [welE, wJK_emb, neg_neg, wJ, ResidueRules2.Models.wH]; split_ifs <;> norm_num,
    0, 0, hu_K.2.1⟩

theorem awl_K : VeilAnimals.AWL (CJK lam) (emb lam JL.awT) (emb lam JL.awC) awCost awConcern where
  aw := ⟨fun s b => by
    simp only [welE, wJK_emb, neg_neg, wJ, awCost, awConcern]; split_ifs <;> norm_num⟩
  aggregate := Filter.Eventually.of_forall fun T => by
    rw [upto_humans, states_K]
    simp only [prob_mk3, chance_mk3, one_mul, Fin.sum_univ_three, awCost, awConcern]
    norm_num
  bottom s b s' b' h1 h2 := by
    simp only [awCost, awConcern] at h1 h2
    simp only [welE, wJK_emb, neg_neg, wJ]
    split_ifs at h1 h2 ⊢ <;> linarith
  loser := ⟨0, by rw [states_K]; exact mem_univ _, 0, by simp [awCost, awConcern]⟩

theorem awm_K : ResidueRules.AWM (CJK lam) (· = (emb lam JL.awT)) := fun l _ hl => by
  subst hl
  exact ⟨(emb lam JL.awC), feasible_K _, fun h => absurd (congrArg (fun x : LJK lam => x.1.1) h) (by simp [emb]),
    awCost, awConcern, awl_K⟩

theorem gt_K : ResidueMarkets.AddsSuffering (CJK lam) (emb lam JL.gP) (emb lam JL.gB) Finset.univ :=
  ⟨fun _ _ h => absurd (mem_univ _) h, fun s b => by
      simp only [sufE, wJK_emb, neg_neg, wJ]; split_ifs <;> norm_num,
    0, 0, by simp [sufE, wJK_emb, neg_neg, wJ]⟩

theorem ps_K : ResidueMarkets.AddsSuffering (CJK lam) (emb lam JL.pS) (emb lam JL.pB) Finset.univ :=
  ⟨fun _ _ h => absurd (mem_univ _) h, fun s b => by
      simp only [sufE, wJK_emb, neg_neg, wJ]; split_ifs <;> norm_num,
    1, 1, by simp [sufE, wJK_emb, neg_neg, wJ]⟩

theorem cr_K : ResidueMarkets.AddsSuffering (CJK lam) (emb lam JL.cN) (emb lam JL.cR) Finset.univ :=
  ⟨fun _ _ h => absurd (mem_univ _) h, fun s b => by
      simp only [sufE, wJK_emb, neg_neg, wJ]; split_ifs <;> norm_num,
    2, 2, by simp [sufE, wJK_emb, neg_neg, wJ]⟩

theorem gr_K : ∀ b ∈ (Finset.univ : Finset (Fin 3)), ∀ r : Fin 3,
    ∑ s ∈ (CJK lam).states.filter (fun s => role s b = r), (CJK lam).prob s = 1 := by
  intro b _ r
  rw [states_K]
  simp only [prob_mk3, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun s : Fin 3 => role s b = r)) = {r - b} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, role]
    rw [eq_sub_iff_add_eq]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  rw [this]; simp

theorem gr_roleK (m : Bool) (s b : Fin 3) :
    (CJK lam).welfare (if m then (emb lam JL.grM) else (emb lam JL.grN)) s b = uGR m (role s b) := by
  cases m <;> simp [welE, wJK_emb, neg_neg, wJ]

theorem gr_biteK (b : Fin 3) : (CJK lam).expect id (emb lam JL.grN) b < (CJK lam).expect id (emb lam JL.grM) b := by
  simp only [Contract.expect, states_K, welE, wJK_emb, neg_neg, prob_mk3, one_mul, id, Fin.sum_univ_three, wJ, uGR, role]
  fin_cases b <;> simp <;> norm_num

theorem in_K : INOn (CJK lam) {(emb lam JL.shF), (emb lam JL.shE)} (fun _ => 0) (fun _ => 1) (scK lam) := by
  refine ⟨fun _ => one_pos, fun l hl s b => ?_⟩
  rcases hl with rfl | rfl <;> rw [welJK] <;> simp [emb, adj, wJ, scK, scJ]

theorem in_superiorK : (CJK lam).Superior (emb lam JL.shF) (emb lam JL.shE) :=
  superior_of_paretoBetter ⟨fun s b => by simp [welE, wJK_emb, neg_neg, wJ], 0, 0, by simp [welE, wJK_emb, neg_neg, wJ]⟩

theorem clash_IN_GRK {base κ : Fin 3 → ℝ} {SC : LJK lam → ℝ} (h : ResidueCivil.Diversified (CJK lam) base κ SC) : False :=
  clash_IN_crossing h (l := (emb lam JL.grM)) (l' := (emb lam JL.grN)) (s := 0) (s' := 0) (b := 0) (b' := 1)
    (by simp [welE, wJK_emb, neg_neg, wJ, uGR, role]) (by simp [welE, wJK_emb, neg_neg, wJ, uGR, role])

theorem clash_IN_RPK {base κ : Fin 3 → ℝ} {SC : LJK lam → ℝ} (h : ResidueCivil.Diversified (CJK lam) base κ SC) : False := by
  have := diversified_state_free h (emb lam JL.ocP) 2 0 0
  simp [welE, wJK_emb, neg_neg, wJ] at this

theorem clash_IN_uninsuredK {base κ : Fin 3 → ℝ} {SC : LJK lam → ℝ} (h : ResidueCivil.Diversified (CJK lam) base κ SC) :
    False :=
  clash_IN_crossing h (l := (emb lam JL.uE)) (l' := (emb lam JL.uF)) (s := 0) (s' := 0) (b := 0) (b' := 1)
    (by norm_num [welE, wJK_emb, neg_neg, wJ]) (by norm_num [welE, wJK_emb, neg_neg, wJ])

theorem not_IN_globalK : ¬ ∃ (base κ : Fin 3 → ℝ) (SC : LJK lam → ℝ), ResidueCivil.Diversified (CJK lam) base κ SC :=
  fun ⟨_, _, _, h⟩ => clash_IN_GRK h

theorem wasteful_JK (hlam : 1 ≤ lam) : WastefulTransfers (CJK lam) GK lam := by
  intro l' _ τ hτ hreach
  have hsum : ∀ s, ∑ b ∈ GK, phiL lam (τ s b) ≤ 0 := fun s => by
    rw [sum_phiL_gen (CJK lam)]; linarith [hτ s]
  let d' : Fin 3 → Fin 3 → ℝ := fun s b => l'.1.2 s b + τ s b
  have hnp : ∀ s b, wJ l'.1.1 s b + adj d' s b ≤ 0 := by
    intro s b
    by_cases hb : b ∈ GK
    · have hb2 : b ≠ 2 := by intro h; subst h; simp [GK] at hb
      obtain ⟨-, l₂, -, h₂⟩ := hreach s b hb
      have h2 := wJK_nonpos l₂ s b
      rw [welJK, welJK] at h₂
      unfold wJK at h2
      simp only [adj, hb2, if_false] at h₂ h2 ⊢
      linarith
    · have hb2 : b = 2 := by
        fin_cases b <;> simp_all [GK]
      subst hb2
      have := l'.2.1 s 2
      simpa [adj] using this
  have hc : ∀ s, ∑ b ∈ GK, phiL lam (d' s b) ≤ 0 := fun s =>
    calc ∑ b ∈ GK, phiL lam (l'.1.2 s b + τ s b)
        ≤ ∑ b ∈ GK, (phiL lam (l'.1.2 s b) + phiL lam (τ s b)) :=
          Finset.sum_le_sum fun b _ => phiL_add hlam _ _
      _ ≤ 0 := by rw [Finset.sum_add_distrib]; linarith [l'.2.2 s, hsum s]
  refine ⟨⟨(l'.1.1, d'), hnp, hc⟩, Set.mem_univ _, fun s b => ?_⟩
  rw [welJK, welJK]
  by_cases hb : b ∈ GK
  · have hb2 : b ≠ 2 := by intro h; subst h; simp [GK] at hb
    simp only [adj, hb2, if_false, if_pos hb, d']
    ring
  · have hb2 : b = 2 := by
      fin_cases b <;> simp_all [GK]
    subst hb2
    simp [adj, hb]

theorem costly_JK (hlam : 1 ≤ lam) : CostlyTransfers (CJK lam) GK lam := (wasteful_JK hlam).costly

theorem awC_of_two {j : JL} (h : ∀ s, wJ j s 2 = -(1 / 2)) : j = .awC := by
  cases j
  all_goals first
    | rfl
    | (exfalso; have h0 := h 0; norm_num [wJ, uGR, role, ResidueRules2.Models.wH] at h0)

theorem noFree_JK (hlam : 1 < lam) : NoFreeTransfers (CJK lam) GK := by
  refine ⟨emb lam .awC, feasible_K _, fun _ b => if b = 0 then -(1 / 4) else if b = 1 then 1 / 4 else 0,
    fun s => by rw [sum_GK]; norm_num, fun s b hb => ?_, ?_⟩
  · have hb' : b = 0 ∨ b = 1 := by simpa [GK] using hb
    rcases hb' with rfl | rfl
    · refine ⟨⟨emb lam .awT, feasible_K _, ?_⟩, ⟨emb lam .awC, feasible_K _, ?_⟩⟩ <;> simp [welE, wJK_emb, neg_neg, wJ] <;> norm_num
    · refine ⟨⟨emb lam .awC, feasible_K _, ?_⟩, ⟨emb lam .dE, feasible_K _, ?_⟩⟩ <;> simp [welE, wJK_emb, neg_neg, wJ] <;> norm_num
  · rintro ⟨x, -, hw⟩
    have h2 : ∀ s, wJ x.1.1 s 2 = -(1 / 2) := fun s => by
      have := hw s 2
      rw [welJK, welE] at this
      rw [show adj x.1.2 s 2 = 0 by simp [adj], show wJ JL.awC s 2 = -(1 / 2) by norm_num [wJ],
        if_neg (by simp [GK] : (2 : Fin 3) ∉ GK)] at this
      linarith
    have hj : x.1.1 = .awC := awC_of_two h2
    have h0 := hw 0 0
    have h1 := hw 0 1
    rw [welJK, welE, hj] at h0 h1
    simp [adj, GK, wJ] at h0 h1
    have hc := x.2.2 0
    rw [sum_GK] at hc
    have e0 : x.1.2 0 0 = -(1 / 4) := by linarith
    have e1 : x.1.2 0 1 = 1 / 4 := by linarith
    rw [e0, e1] at hc
    simp only [phiL] at hc
    rw [max_eq_right (by norm_num : -(1 / 4 : ℝ) ≤ 0), max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hc
    linarith

theorem costly_world_JK (hlam : 1 < lam) : BadMinority (CJK lam) ∧ CostlyTransfers (CJK lam) GK lam ∧
    WastefulTransfers (CJK lam) GK lam ∧ NoFreeTransfers (CJK lam) GK ∧ ¬ BoundedTransfers (CJK lam) GK :=
  ⟨badMinority_mk3, costly_JK hlam.le, wasteful_JK hlam.le, noFree_JK hlam,
    fun hB => clash_free_transfers hB (noFree_JK hlam)⟩

theorem joint_consistentII (lam : ℝ) (hlam : 1 < lam) :

    (∃ (W : World) (C : Contract W), JointL W C lam) ∧

    (∀ b : (Worlds.humans 3).Being, (Worlds.humans 3).kind b = .human) ∧ BadMinority (CJK lam) ∧

    PremiseUT.UT {(pairK lam)} ∧ (CJK lam).Superior (emb lam JL.tB) (emb lam JL.tP) ∧

    (∃ O : ResidueRules.OfficeConsent (CJK lam) (emb lam JL.ocP) (emb lam JL.ocB), ∃ s b, 0 < O.a s b) ∧ (CJK lam).Superior (emb lam JL.ocB) (emb lam JL.ocP) ∧

    Nonempty (Sanctions.ErrorSanction (ledgerK lam) (emb lam JL.sR) (emb lam JL.sI)) ∧ (CJK lam).Superior (emb lam JL.sR) (emb lam JL.sI) ∧

    (∀ s b, (∑ t ∈ (CJK lam).states, (CJK lam).prob t * (CJK lam).welfare (emb lam JL.dE) t b) / mass (CJK lam) ≤ (CJK lam).welfare (emb lam JL.dN) s b) ∧
      (CJK lam).Superior (emb lam JL.dN) (emb lam JL.dE) ∧

    (CJK lam).Superior (emb lam JL.hN) (emb lam JL.hE) ∧

    ResidueRules.AWM (CJK lam) (· = (emb lam JL.awT)) ∧ RankedRules.Verdict (CJK lam) (emb lam JL.awC) (emb lam JL.awT) ∧

    ResidueMarkets.AddsSuffering (CJK lam) (emb lam JL.gP) (emb lam JL.gB) univ ∧ ResidueMarkets.AddsSuffering (CJK lam) (emb lam JL.pS) (emb lam JL.pB) univ ∧
      ResidueMarkets.AddsSuffering (CJK lam) (emb lam JL.cN) (emb lam JL.cR) univ ∧ ¬ Step1Veiled.VeiledProtects (CJK lam) (emb lam JL.gP) ∧ ¬ Step1Veiled.VeiledProtects (CJK lam) (emb lam JL.pS) ∧
      ¬ Step1Veiled.VeiledProtects (CJK lam) (emb lam JL.cN) ∧

    (∀ b ∈ (univ : Finset (Fin 3)), ∀ r : Fin 3,
      ∑ s ∈ (CJK lam).states.filter (fun s => role s b = r), (CJK lam).prob s = 1) ∧
      (∀ b, (CJK lam).expect id (emb lam JL.grN) b < (CJK lam).expect id (emb lam JL.grM) b) ∧

    INOn (CJK lam) {(emb lam JL.shF), (emb lam JL.shE)} (fun _ => 0) (fun _ => 1) (scK lam) ∧ (CJK lam).Superior (emb lam JL.shF) (emb lam JL.shE) ∧
      (¬ ∃ (base κ : Fin 3 → ℝ) (SC : LJK lam → ℝ), ResidueCivil.Diversified (CJK lam) base κ SC) ∧

    (CostlyTransfers (CJK lam) GK lam ∧ WastefulTransfers (CJK lam) GK lam ∧ NoFreeTransfers (CJK lam) GK ∧
      ¬ BoundedTransfers (CJK lam) GK) ∧

    (slKR.S ≤ slKR.X ∧ 0 < slKR.d ∧ slKR.BanRegion) ∧
    (PaternalismInfo.Garbling (PaternalismInfo.idK (X := Bool)) ∧
      ∀ d : Bool → Bool, PaternalismInfo.valO qPI PaternalismInfo.idK uPI d ≤ PaternalismInfo.val qPI uPI id) :=
  ⟨jointL_consistent lam hlam, hp_K, g3_K, ut_K, PremiseUT.Unreliable.superior (ut_K (pairK lam) rfl),
    ⟨officeK lam, officeK_abused⟩, (officeK lam).superior officeK_abused, ⟨sanctionK lam⟩,
    (ResidueRules.torture_sanction_rejected (sanctionK lam) (feasible_K _)
      ⟨0, 1, ⟨rfl, rfl⟩, Or.inl ⟨by norm_num [sanctionK], by norm_num [sanctionK]⟩⟩).1,
    db_floorK, ResidueRules.pricedDischarge_superior db_floorK db_strictK, hu_superiorK, awm_K,
    ResidueRules.carveout_beats_total awl_K, gt_K, ps_K, cr_K,
    ResidueMarkets.adds_not_protects gt_K (feasible_K _), ResidueMarkets.adds_not_protects ps_K (feasible_K _),
    ResidueMarkets.adds_not_protects cr_K (feasible_K _), gr_K, gr_biteK, in_K, in_superiorK, not_IN_globalK,
    (costly_world_JK hlam).2, sl_model, pi_model⟩

end PartB

end Lex.JointWitnessII
