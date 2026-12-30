import Lex.BareBetter

open Finset

namespace Lex.BareAmounts

open Contract

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem verdicts (h : C.ParetoBetter l' l) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  ⟨superior_of_paretoBetter h, fun hf hj => hj.2 l' hf (superior_of_paretoBetter h)⟩

theorem costs_nothing_bought {d g : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare l s b + d s b ≤ C.welfare l' s b + g s b)
    (hle : ∀ s b, g s b ≤ d s b) (hs : ∃ s b, g s b < d s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => by linarith [h s b, hle s b], ?_⟩
  obtain ⟨s, b, hb⟩ := hs
  exact ⟨s, b, by linarith [h s b]⟩

theorem exit_better {R : Finset W.Being} {base loss e : C.State → W.Being → ℝ}
    (stay : ∀ s, ∀ r ∈ R, C.welfare l s r ≤ base s r - loss s r)
    (leave : ∀ s, ∀ r ∈ R, base s r - min (loss s r) (e s r) ≤ C.welfare l' s r)
    (out : ∀ s b, b ∉ R → C.welfare l s b ≤ C.welfare l' s b) (hs : ∃ s, ∃ r ∈ R, e s r < loss s r) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ R
    · linarith [stay s b hb, leave s b hb, min_le_left (loss s b) (e s b)]
    · exact out s b hb
  · obtain ⟨s, r, hr, h⟩ := hs
    exact ⟨s, r, by linarith [stay s r hr, leave s r hr, min_le_right (loss s r) (e s r)]⟩

theorem invest_better {F : Finset W.Being} {ρ c : C.State → W.Being → ℝ}
    (later : ∀ s, ∀ b ∈ F, C.welfare l s b + ρ s b ≤ C.welfare l' s b + c s b)
    (rest : ∀ s b, b ∉ F → C.welfare l s b ≤ C.welfare l' s b) (hle : ∀ s, ∀ b ∈ F, c s b ≤ ρ s b)
    (hs : ∃ s, ∃ b ∈ F, c s b < ρ s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ F
    · linarith [later s b hb, hle s b hb]
    · exact rest s b hb
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, by linarith [later s b hb]⟩

theorem same_protection_better {base h h' c c' : C.State → W.Being → ℝ} (h1 : ∀ s b, C.welfare l s b ≤ base s b - h s b - c s b)
    (h2 : ∀ s b, base s b - h' s b - c' s b ≤ C.welfare l' s b) (hh : ∀ s b, h' s b ≤ h s b) (hc : ∀ s b, c' s b ≤ c s b)
    (hs : ∃ s b, h' s b < h s b ∨ c' s b < c s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => by linarith [h1 s b, h2 s b, hh s b, hc s b], ?_⟩
  obtain ⟨s, b, hb⟩ := hs
  refine ⟨s, b, ?_⟩
  rcases hb with hb | hb <;> linarith [h1 s b, h2 s b, hh s b, hc s b]

theorem smaller_strike_better {U : Finset W.Being} {w₀ : C.State → W.Being → ℝ} {ε : C.State → ℝ} {k₀ k : ℝ}
    (large : ∀ s, ∀ b ∈ U, C.welfare l s b ≤ w₀ s b - ε s * k) (small : ∀ s, ∀ b ∈ U, w₀ s b - ε s * k₀ ≤ C.welfare l' s b)
    (deters : ∀ s b, b ∉ U → C.welfare l s b ≤ C.welfare l' s b) (hk : k₀ < k) (hε : ∀ s, 0 ≤ ε s) (hU : U.Nonempty)
    (hs : ∃ s, 0 < ε s) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ U
    · linarith [large s b hb, small s b hb, mul_le_mul_of_nonneg_left hk.le (hε s)]
    · exact deters s b hb
  · obtain ⟨s, h⟩ := hs
    obtain ⟨b, hb⟩ := hU
    exact ⟨s, b, by linarith [large s b hb, small s b hb, mul_lt_mul_of_pos_left hk h]⟩

theorem patch_first_better {U : Finset W.Being} {u H : C.State → W.Being → ℝ} {x₀ x : ℝ}
    (early : ∀ s, ∀ b ∈ U, C.welfare l s b ≤ u s b - H s b * x) (ready : ∀ s, ∀ b ∈ U, u s b - H s b * x₀ ≤ C.welfare l' s b)
    (other : ∀ s b, b ∉ U → C.welfare l s b ≤ C.welfare l' s b) (hx : x₀ < x) (hH : ∀ s, ∀ b ∈ U, 0 ≤ H s b)
    (hs : ∃ s, ∃ b ∈ U, 0 < H s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ U
    · linarith [early s b hb, ready s b hb, mul_le_mul_of_nonneg_left hx.le (hH s b hb)]
    · exact other s b hb
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, by linarith [early s b hb, ready s b hb, mul_lt_mul_of_pos_left hx h]⟩

theorem day_of_patch {ρ a P d : ℝ} (hρ : 0 < ρ) (ha : ρ < a) (hd : d ≠ P) :
    Cyberspace.exposure ρ a P P < Cyberspace.exposure ρ a P d := by
  unfold Cyberspace.exposure
  rw [sub_self, max_self, mul_zero, add_zero]
  rcases lt_or_gt_of_ne hd with h | h
  · rw [max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith), mul_zero, add_zero]
    exact mul_lt_mul_of_pos_left h hρ

theorem better_yield_better {T : Finset W.Being} {w₀ y y' : C.State → W.Being → ℝ}
    (h1 : ∀ s, ∀ b ∈ T, C.welfare l s b ≤ w₀ s b + y s b) (h2 : ∀ s, ∀ b ∈ T, w₀ s b + y' s b ≤ C.welfare l' s b)
    (others : ∀ s b, b ∉ T → C.welfare l s b ≤ C.welfare l' s b) (hy : ∀ s, ∀ b ∈ T, y s b ≤ y' s b)
    (hs : ∃ s, ∃ b ∈ T, y s b < y' s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ T
    · linarith [h1 s b hb, h2 s b hb, hy s b hb]
    · exact others s b hb
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, by linarith [h1 s b hb, h2 s b hb]⟩

theorem joint_royalty_better {base : C.State → W.Being → ℝ} {hold use : W.Being → ℝ} {p p' v v' : ℝ}
    (h1 : ∀ s b, C.welfare l s b ≤ base s b + hold b * p + use b * v)
    (h2 : ∀ s b, base s b + hold b * p' + use b * v' ≤ C.welfare l' s b) (hh : ∀ b, 0 ≤ hold b) (hu : ∀ b, 0 ≤ use b) (hp : p ≤ p')
    (hv : v < v') [Nonempty C.State] (hs : ∃ b, 0 < use b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · linarith [h1 s b, h2 s b, mul_le_mul_of_nonneg_left hp (hh b), mul_le_mul_of_nonneg_left hv.le (hu b)]
  · obtain ⟨b, hb⟩ := hs
    obtain ⟨s⟩ := ‹Nonempty C.State›
    exact ⟨s, b, by linarith [h1 s b, h2 s b, mul_le_mul_of_nonneg_left hp (hh b), mul_lt_mul_of_pos_left hv hb]⟩

theorem open_region_better {K : Finset W.Being} {v : C.State → W.Being → ℝ}
    (claimants : ∀ s, ∀ b ∈ K, C.welfare l s b ≤ C.welfare l' s b)
    (others : ∀ s b, b ∉ K → C.welfare l s b + v s b ≤ C.welfare l' s b) (hv : ∀ s b, b ∉ K → 0 ≤ v s b)
    (hs : ∃ s b, b ∉ K ∧ 0 < v s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ K
    · exact claimants s b hb
    · linarith [others s b hb, hv s b hb]
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, by linarith [others s b hb]⟩

theorem clear_marks_better {n σ m : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare l s b + n s b * σ s b ≤ C.welfare l' s b + m s b)
    (hm : ∀ s b, m s b ≤ n s b * σ s b) (hs : ∃ s b, m s b < n s b * σ s b) : C.ParetoBetter l' l :=
  costs_nothing_bought h hm hs

theorem guard_better {holder : W.Being} {base x x' : C.State → ℝ} (h1 : ∀ s, C.welfare l s holder ≤ base s - x s)
    (h2 : ∀ s, base s - x' s ≤ C.welfare l' s holder) (others : ∀ s b, b ≠ holder → C.welfare l s b ≤ C.welfare l' s b)
    (hx : ∀ s, x' s ≤ x s) (hs : ∃ s, x' s < x s) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = holder
    · rw [hb]; linarith [h1 s, h2 s, hx s]
    · exact others s b hb
  · obtain ⟨s, h⟩ := hs
    exact ⟨s, holder, by linarith [h1 s, h2 s]⟩

theorem owners_better {cl : W.Being} {gain fine : C.State → ℝ} {directed : C.State → Prop}
    (client : ∀ s, ¬ directed s → C.welfare l s cl ≤ C.welfare l' s cl)
    (directs : ∀ s, directed s → fine s < gain s) (sanction : ∀ s, gain s ≤ fine s)
    (rest : ∀ s b, b ≠ cl → C.welfare l s b ≤ C.welfare l' s b) (hs : ∃ s b, C.welfare l s b < C.welfare l' s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, hs⟩
  by_cases hb : b = cl
  · rw [hb]
    have hno : ¬ directed s := fun hd => absurd (sanction s) (not_le.2 (directs s hd))
    exact client s hno
  · exact rest s b hb

theorem offers_better {ι : Type*} {B : Finset W.Being} {O : C.State → Set ι} {v : C.State → W.Being → ι → ℝ}
    {one two : C.State → W.Being → ι} (licensed : ∀ s, ∀ b ∈ B, C.welfare l s b ≤ v s b (one s b))
    (certified : ∀ s, ∀ b ∈ B, v s b (two s b) ≤ C.welfare l' s b) (among : ∀ s, ∀ b ∈ B, one s b ∈ O s)
    (best : ∀ s, ∀ b ∈ B, ∀ o ∈ O s, v s b o ≤ v s b (two s b)) (rest : ∀ s b, b ∉ B → C.welfare l s b ≤ C.welfare l' s b)
    (hs : ∃ s, ∃ b ∈ B, ∃ o ∈ O s, v s b (one s b) < v s b o) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ B
    · exact (licensed s b hb).trans ((best s b hb _ (among s b hb)).trans (certified s b hb))
    · exact rest s b hb
  · obtain ⟨s, b, hb, o, ho, h⟩ := hs
    exact ⟨s, b, (licensed s b hb).trans_lt (h.trans_le ((best s b hb o ho).trans (certified s b hb)))⟩

theorem move_better {b : W.Being} {a m : C.State → ℝ} (mover : ∀ s, C.welfare l s b + max (a s - m s) 0 ≤ C.welfare l' s b)
    (others : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) (hs : ∃ s, m s < a s) : C.ParetoBetter l' l := by
  refine ⟨fun s c => ?_, ?_⟩
  · by_cases hc : c = b
    · rw [hc]; linarith [mover s, le_max_right (a s - m s) 0]
    · exact others s c hc
  · obtain ⟨s, h⟩ := hs
    exact ⟨s, b, by linarith [mover s, le_max_left (a s - m s) 0]⟩

theorem credit_better {d : W.Being} {base D i i' : C.State → ℝ} (h1 : ∀ s, C.welfare l s d ≤ base s - D s * i s)
    (h2 : ∀ s, base s - D s * i' s ≤ C.welfare l' s d) (others : ∀ s b, b ≠ d → C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, 0 ≤ D s) (hi : ∀ s, i' s ≤ i s) (hs : ∃ s, 0 < D s ∧ i' s < i s) : C.ParetoBetter l' l := by
  refine guard_better (holder := d) (base := base) (x := fun s => D s * i s) (x' := fun s => D s * i' s) h1 h2 others
    (fun s => mul_le_mul_of_nonneg_left (hi s) (hD s)) ?_
  obtain ⟨s, h3, h4⟩ := hs
  exact ⟨s, mul_lt_mul_of_pos_left h4 h3⟩

theorem union_better (D : Disapproval C) {P : Finset W.Being} {agree : C.State → Prop}
    (made : ∀ s, agree s → ∀ b ∈ P, C.welfare l s b ≤ C.welfare l' s b) (unmade : ∀ s, ¬ agree s → ∀ b ∈ P, C.welfare l s b ≤ C.welfare l' s b)
    (only : ∀ s c, c ∉ P → D.felt l s c - D.felt l' s c ≤ D.disapproval l' s c - D.disapproval l s c)
    (hs : ∃ s, agree s ∧ ∃ b ∈ P, C.welfare l s b < C.welfare l' s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ P
    · by_cases ha : agree s
      · exact made s ha b hb
      · exact unmade s ha b hb
    · rw [D.welfare_eq, D.welfare_eq]; linarith [only s b hb]
  · obtain ⟨s, -, b, -, h⟩ := hs
    exact ⟨s, b, h⟩

theorem free_use_better {user : W.Being} {base q q' : C.State → W.Being → ℝ} {v : C.State → ℝ} {r : ℝ}
    (h1 : ∀ s b, b ≠ user → C.welfare l s b ≤ base s b + q s b * r) (h2 : ∀ s b, b ≠ user → base s b + q' s b * r ≤ C.welfare l' s b)
    (hq : ∀ s b, b ≠ user → q s b ≤ q' s b) (hr : 0 ≤ r) (use : ∀ s, C.welfare l s user + v s ≤ C.welfare l' s user)
    (hv : ∀ s, 0 ≤ v s) (hs : ∃ s, 0 < v s) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = user
    · rw [hb]; linarith [use s, hv s]
    · linarith [h1 s b hb, h2 s b hb, mul_le_mul_of_nonneg_right (hq s b hb) hr]
  · obtain ⟨s, h⟩ := hs
    exact ⟨s, user, by linarith [use s]⟩

theorem work_made_better {maker : W.Being} {base u : C.State → W.Being → ℝ} {own profit cost : C.State → ℝ}
    (without : ∀ s b, C.welfare l s b ≤ base s b) (mk : ∀ s, base s maker + (own s + profit s - cost s) ≤ C.welfare l' s maker)
    (users : ∀ s b, b ≠ maker → base s b + u s b ≤ C.welfare l' s b) (covers : ∀ s, cost s ≤ own s + profit s)
    (hu : ∀ s b, b ≠ maker → 0 ≤ u s b) (hs : ∃ s b, b ≠ maker ∧ 0 < u s b) : C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = maker
    · rw [hb]; linarith [without s maker, mk s, covers s]
    · linarith [without s b, users s b hb, hu s b hb]
  · obtain ⟨s, b, hb, h⟩ := hs
    exact ⟨s, b, by linarith [without s b, users s b hb]⟩

theorem exitCap_case {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ} (h : ExitCap C l l' R e base loss)
    (hx : ∃ s, ∃ r ∈ R, e < loss s r) : C.ParetoBetter l' l :=
  exit_better (e := fun _ _ => e) (fun s r hr => (h.stay s r hr).le) (fun s r hr => (h.leave s r hr).ge) (fun s b hb => (h.out s b hb).ge) hx

theorem invest_case {F : Finset W.Being} {ρ c : ℝ} (h : PublicDebt.Invest C F l l' ρ c) (hF : F.Nonempty) (hρ : c < ρ) [Nonempty C.State] :
    C.ParetoBetter l' l :=
  invest_better (ρ := fun _ _ => ρ) (c := fun _ _ => c) (fun s b hb => by linarith [h.later s b hb]) (fun s b hb => (h.rest s b hb).ge)
    (fun _ _ _ => hρ.le) ⟨Classical.arbitrary _, hF.choose, hF.choose_spec, hρ⟩

theorem doubleCompliance_case {use : W.Being → ℝ} {c₂ : ℝ} (h : TradeII.DoubleCompliance C l l' use c₂) (hc : 0 < c₂)
    (hu : ∃ b, 0 < use b) [Nonempty C.State] : C.ParetoBetter l' l := by
  obtain ⟨b, hb⟩ := hu
  exact same_protection_better (base := C.welfare l') (h := fun _ _ => 0) (h' := fun _ _ => 0) (c := fun _ b => use b * c₂) (c' := fun _ _ => 0)
    (fun s b => by rw [h.double s b]; linarith) (fun s b => by linarith) (fun _ _ => le_rfl) (fun _ b => mul_nonneg (h.use_nonneg b) hc.le)
    ⟨Classical.arbitrary _, b, Or.inr (mul_pos hb hc)⟩

theorem countermeasure_case {law : ℝ → C.Law} {U : Finset W.Being} {kmin ε w₀ k : ℝ} (h : Cyberspace.Countermeasure C law U kmin ε w₀)
    (hk : kmin < k) (hε : 0 < ε) (hU : U.Nonempty) [Nonempty C.State] : C.ParetoBetter (law kmin) (law k) :=
  smaller_strike_better (w₀ := fun _ _ => w₀) (ε := fun _ => ε) (fun s b hb => (h.innocent k s b hk.le hb).le)
    (fun s b hb => (h.innocent kmin s b le_rfl hb).ge) (fun s b hb => (h.other k s b hk.le hb).le) hk (fun _ => hε.le) hU
    ⟨Classical.arbitrary _, hε⟩

theorem disclosure_case {law : ℕ → C.Law} {U : Finset W.Being} {u H ρ a : ℝ} {P d : ℕ} (h : Cyberspace.Disclosure C law U u H ρ a P)
    (hρ : 0 < ρ) (ha : ρ < a) (hd : d ≠ P) (hH : 0 < H) (hU : U.Nonempty) [Nonempty C.State] : C.ParetoBetter (law P) (law d) :=
  patch_first_better (u := fun _ _ => u) (H := fun _ _ => H) (fun s b hb => (h.user d s b hb).le) (fun s b hb => (h.user P s b hb).ge)
    (fun s b hb => (h.other d s b hb).le) (day_of_patch hρ ha (by exact_mod_cast hd)) (fun _ _ _ => hH.le)
    ⟨Classical.arbitrary _, hU.choose, hU.choose_spec, hH⟩

theorem nonRival_case {K : Finset W.Being} {v : ℝ} (h : GlobalGoods.NonRival C l l' K v) (hK : ∃ b, b ∉ K) [Nonempty C.State] :
    C.ParetoBetter l' l :=
  open_region_better (v := fun _ _ => v) (fun s b hb => (h.claimants s b hb).ge) (fun s b hb => (h.others s b hb).ge) (fun _ _ _ => h.pos.le)
    ⟨Classical.arbitrary _, hK.choose, hK.choose_spec, h.pos⟩

theorem war_case {d : C.State → W.Being → ℝ} (h : International.War C l l' d) : C.ParetoBetter l' l :=
  costs_nothing_bought (g := fun _ _ => 0) (fun s b => by rw [h.destroys s b]; linarith) h.nonneg h.somewhere

namespace Models

open Freedom.Small

noncomputable def oneW (x y : ℝ) (l : Bool) (_ : S4) (b : B3) : ℝ := if b = 0 then (if l then y else x) else 5

noncomputable abbrev oneM (x y : ℝ) : Contract world3 := mk Bool Set.univ (oneW x y) (freeR 0)

variable {x y : ℝ}

theorem at0 (s : S4) : (oneM x y).welfare false s 0 = x := rfl

theorem at1 (s : S4) : (oneM x y).welfare true s 0 = y := rfl

theorem rest5 (l : Bool) (s : S4) {b : B3} (h : b ≠ 0) : (oneM x y).welfare l s b = 5 := ite_eq_right h

theorem out5 (s : S4) (b : B3) (h : b ∉ ({0} : Finset B3)) : (oneM x y).welfare false s b ≤ (oneM x y).welfare true s b := by
  have h0 : b ≠ 0 := fun e => h (Finset.mem_singleton.2 e)
  rw [rest5 _ _ h0, rest5 _ _ h0]

theorem out5' (s : S4) (b : B3) (h : b ≠ 0) : (oneM x y).welfare false s b ≤ (oneM x y).welfare true s b := by
  rw [rest5 _ _ h, rest5 _ _ h]

example : (oneM 6 9).ParetoBetter true false :=
  exit_better (R := {0}) (base := fun _ _ => 10) (loss := fun _ _ => 4) (e := fun _ _ => 1)
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at0]; norm_num) (fun s r hr => by rw [Finset.mem_singleton.1 hr, at1]; norm_num) out5
    ⟨(0, 0), 0, Finset.mem_singleton_self _, by norm_num⟩

example : (oneM 6 8).ParetoBetter true false :=
  invest_better (F := {0}) (ρ := fun _ _ => 3) (c := fun _ _ => 1)
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at0, at1]; norm_num) out5 (fun _ _ _ => by norm_num)
    ⟨(0, 0), 0, Finset.mem_singleton_self _, by norm_num⟩

example : (oneM 5 7).ParetoBetter true false :=
  same_protection_better (base := fun _ b => if b = 0 then 10 else 6) (h := fun _ _ => 1) (h' := fun _ _ => 1)
    (c := fun _ b => if b = 0 then 4 else 0) (c' := fun _ b => if b = 0 then 2 else 0)
    (fun s b => by
      by_cases h : b = 0
      · rw [h, at0]; norm_num
      · rw [rest5 _ _ h, ite_eq_right h, ite_eq_right h]; norm_num)
    (fun s b => by
      by_cases h : b = 0
      · rw [h, at1]; norm_num
      · rw [rest5 _ _ h, ite_eq_right h, ite_eq_right h]; norm_num)
    (fun _ _ => le_rfl) (fun _ b => by dsimp only; split_ifs <;> norm_num) ⟨(0, 0), 0, Or.inr (by norm_num)⟩

example : (oneM (17 / 2) (19 / 2)).ParetoBetter true false :=
  smaller_strike_better (U := {0}) (w₀ := fun _ _ => 10) (ε := fun _ => 1 / 2) (k₀ := 1) (k := 3)
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at0]; norm_num) (fun s r hr => by rw [Finset.mem_singleton.1 hr, at1]; norm_num) out5
    (by norm_num) (fun _ => by norm_num) ⟨0, Finset.mem_singleton_self _⟩ ⟨(0, 0), by norm_num⟩

example : (oneM 5 9).ParetoBetter true false :=
  patch_first_better (U := {0}) (u := fun _ _ => 10) (H := fun _ _ => 1) (x₀ := Cyberspace.exposure (1 / 10) (1 / 2) 10 10)
    (x := Cyberspace.exposure (1 / 10) (1 / 2) 10 0)
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at0]; norm_num [Cyberspace.exposure])
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at1]; norm_num [Cyberspace.exposure]) out5
    (day_of_patch (by norm_num) (by norm_num) (by norm_num)) (fun _ _ _ => by norm_num) ⟨(0, 0), 0, Finset.mem_singleton_self _, by norm_num⟩

example : (oneM 4 7).ParetoBetter true false :=
  better_yield_better (T := {0}) (w₀ := fun _ _ => 4) (y := fun _ _ => 0) (y' := fun _ _ => 3)
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at0]; norm_num) (fun s r hr => by rw [Finset.mem_singleton.1 hr, at1]; norm_num) out5
    (fun _ _ _ => by norm_num) ⟨(0, 0), 0, Finset.mem_singleton_self _, by norm_num⟩

example : (oneM (1 / 6) (1 / 4)).ParetoBetter true false := by
  have : Nonempty (oneM (1 / 6) (1 / 4)).State := ⟨((0 : Fin 2), (0 : Fin 2))⟩
  refine joint_royalty_better (base := fun _ b => if b = 0 then 0 else 5) (hold := fun b => if b = 0 then 1 else 0)
    (use := fun b => if b = 0 then 1 else 0) (p := IPII.stackProfit 2) (p' := IPII.poolShare 2) (v := IPII.stackUsers 2) (v' := IPII.poolUsers)
    (fun s b => ?_) (fun s b => ?_) (fun b => ?_) (fun b => ?_) (by norm_num [IPII.stackProfit, IPII.poolShare])
    (by norm_num [IPII.stackUsers, IPII.poolUsers]) ⟨0, by norm_num⟩
  · by_cases h : b = 0
    · rw [h, at0]; norm_num [IPII.stackProfit, IPII.stackUsers]
    · rw [rest5 _ _ h]; simp [h]
  · by_cases h : b = 0
    · rw [h, at1]; norm_num [IPII.poolShare, IPII.poolUsers]
    · rw [rest5 _ _ h]; simp [h]
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num

example : (oneM 4 6).ParetoBetter true false :=
  open_region_better (K := {1, 2}) (v := fun _ _ => 2)
    (fun s b hb => out5' s b fun e => by rw [e] at hb; exact absurd hb (by decide))
    (fun s b hb => by
      have e : b = 0 := by revert hb; revert b; decide
      rw [e, at0, at1]; norm_num) (fun _ _ _ => by norm_num) ⟨(0, 0), 0, by decide, by norm_num⟩

example : (oneM 4 6).ParetoBetter true false :=
  clear_marks_better (n := fun _ b => if b = 0 then 4 else 0) (σ := fun _ _ => 1 / 2) (m := fun _ _ => 0)
    (fun s b => by
      by_cases h : b = 0
      · rw [h, at0, at1]; norm_num
      · rw [rest5 _ _ h, rest5 _ _ h, ite_eq_right h]; norm_num)
    (fun _ b => by dsimp only; split_ifs <;> norm_num) ⟨(0, 0), 0, by norm_num⟩

example : (oneM 7 9).ParetoBetter true false :=
  guard_better (holder := 0) (base := fun _ => 10) (x := fun _ => 3) (x' := fun _ => 1) (fun s => by rw [at0]; norm_num)
    (fun s => by rw [at1]; norm_num) out5' (fun _ => by norm_num) ⟨(0, 0), by norm_num⟩

example : (oneM 6 7).ParetoBetter true false :=
  owners_better (cl := 1) (gain := fun _ => 2) (fine := fun _ => 3) (directed := fun _ => False)
    (fun s _ => out5' s 1 (by decide)) (fun _ h => h.elim) (fun _ => by norm_num)
    (fun s b _ => by
      by_cases h : b = 0
      · rw [h, at0, at1]; norm_num
      · exact out5' s b h) ⟨(0, 0), 0, by rw [at0, at1]; norm_num⟩

example : (oneM 6 8).ParetoBetter true false :=
  offers_better (B := {0}) (O := fun _ => Set.univ) (v := fun _ _ o => if o then 8 else 6) (one := fun _ _ => false) (two := fun _ _ => true)
    (fun s r hr => by rw [Finset.mem_singleton.1 hr, at0]; norm_num) (fun s r hr => by rw [Finset.mem_singleton.1 hr, at1]; norm_num)
    (fun _ _ _ => trivial) (fun _ _ _ o _ => by cases o <;> norm_num) out5 ⟨(0, 0), 0, Finset.mem_singleton_self _, true, trivial, by norm_num⟩

example : (oneM 6 9).ParetoBetter true false :=
  move_better (b := 0) (a := fun _ => 5) (m := fun _ => 2) (fun s => by rw [at0, at1]; norm_num) out5' ⟨(0, 0), by norm_num⟩

example : (oneM 6 8).ParetoBetter true false :=
  credit_better (d := 0) (base := fun _ => 10) (D := fun _ => 20) (i := fun _ => 1 / 5) (i' := fun _ => 1 / 10) (fun s => by rw [at0]; norm_num)
    (fun s => by rw [at1]; norm_num) out5' (fun _ => by norm_num) (fun _ => by norm_num) ⟨(0, 0), by norm_num, by norm_num⟩

example : (oneM 6 7).ParetoBetter true false := by
  let D : Disapproval (oneM 6 7) :=
    { felt := fun l s b => (oneM 6 7).welfare l s b - if l = true ∧ b = 2 then 3 else 0
      disapproval := fun l _ b => if l = true ∧ b = 2 then 3 else 0
      disapproval_nonneg := fun l _ b => by split_ifs <;> norm_num
      welfare_eq := fun l s b => by ring }
  have hP : ∀ s : S4, ∀ b ∈ ({0, 1} : Finset B3), (oneM 6 7).welfare false s b ≤ (oneM 6 7).welfare true s b := fun s b _ => by
    by_cases h : b = 0
    · rw [h, at0, at1]; norm_num
    · exact out5' s b h
  refine union_better D (P := {0, 1}) (agree := fun _ => True) (fun s _ => hP s) (fun s h => (h trivial).elim) (fun s c hc => ?_)
    ⟨(0, 0), trivial, 0, by decide, by rw [at0, at1]; norm_num⟩
  have e : c = 2 := by revert hc; revert c; decide
  show ((oneM 6 7).welfare false s c - _) - ((oneM 6 7).welfare true s c - _) ≤ _ - _
  rw [e, rest5 _ _ (by decide : (2 : B3) ≠ 0), rest5 _ _ (by decide : (2 : B3) ≠ 0)]
  norm_num [D]

example : (oneM 4 6).ParetoBetter true false :=
  free_use_better (user := 0) (base := fun _ _ => 0) (q := fun _ _ => 1) (q' := fun _ _ => 1) (v := fun _ => 2) (r := 5)
    (fun s b h => by rw [rest5 _ _ h]; norm_num) (fun s b h => by rw [rest5 _ _ h]; norm_num) (fun _ _ _ => le_rfl) (by norm_num)
    (fun s => by rw [at0, at1]; norm_num) (fun _ => by norm_num) ⟨(0, 0), by norm_num⟩

example : (oneM 4 6).ParetoBetter true false :=
  work_made_better (maker := 1) (base := fun _ b => if b = 0 then 4 else 5) (u := fun _ b => if b = 0 then 2 else 0) (own := fun _ => 1)
    (profit := fun _ => 3) (cost := fun _ => 4)
    (fun s b => by
      by_cases h : b = 0
      · rw [h, at0]; norm_num
      · rw [rest5 _ _ h, ite_eq_right h])
    (fun s => by rw [rest5 _ _ (by decide : (1 : B3) ≠ 0)]; norm_num)
    (fun s b _ => by
      by_cases h : b = 0
      · rw [h, at1]; norm_num
      · rw [rest5 _ _ h, ite_eq_right h, ite_eq_right h]; norm_num)
    (fun _ => by norm_num) (fun _ b _ => by dsimp only; split_ifs <;> norm_num) ⟨(0, 0), 0, by decide, by norm_num⟩

example : (oneM 4 6).ParetoBetter true false ∧ (oneM 4 6).Superior true false := by
  have h : (oneM 4 6).ParetoBetter true false :=
    costs_nothing_bought (d := fun _ b => if b = 0 then 3 else 0) (g := fun _ b => if b = 0 then 1 else 0)
      (fun s b => by
        by_cases h : b = 0
        · rw [h, at0, at1]; norm_num
        · rw [rest5 _ _ h, rest5 _ _ h, ite_eq_right h, ite_eq_right h])
      (fun _ b => by dsimp only; split_ifs <;> norm_num) ⟨(0, 0), 0, by norm_num⟩
  exact ⟨h, (verdicts h).1⟩

end Models

end Lex.BareAmounts
