import Lex.BareRiskCases
import Lex.Finance
import Lex.SmallTable

namespace Lex.BareFinanceCases

open Finset Contract Filter FiniteLots BareAnyTwo BareEnds BareRiskCases

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

theorem chanceOf_le {E E' : C.State → Prop} (h : ∀ s, E s → E' s) : chanceOf C E ≤ chanceOf C E' := by
  classical
  unfold chanceOf
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => (C.prob_pos s).le
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, h s hs.2⟩

theorem risk_taken_chance {k : W.Being} (hk : W.actor k) {safe risky : C.Action} (two : ∀ s, C.act l s k = safe ∨ C.act l s k = risky)
    {E : C.State → Prop} (pays : ∀ s, E s → C.selfish s k ∧ C.payoffIf l s k safe < C.payoffIf l s k risky) :
    chanceOf C E ≤ chanceOf C (fun s => C.act l s k = risky) :=
  chanceOf_le fun s hs => (two s).resolve_left (act_ne_of_lt hk (pays s hs).1 (pays s hs).2)

theorem capital_superior {k : W.Being} {risky : C.Action} {lG lK : C.Law} {base κ L L' : W.Being → ℝ} {p p' : ℝ}
    (alone : ∀ s b, C.act lG s k = risky ∧ C.welfare lG s b = base b - L b ∨ C.act lG s k ≠ risky ∧ C.welfare lG s b = base b)
    (capital : ∀ s b, C.act lK s k = risky ∧ C.welfare lK s b = base b - L' b ∨ C.act lK s k ≠ risky ∧ C.welfare lK s b = base b - κ b)
    (hκ : ∀ b, 0 ≤ κ b) (hκL : ∀ b, κ b ≤ L' b) (hLL : ∀ b, L' b ≤ L b)
    (hp : p ≤ chanceOf C (fun s => C.act lG s k = risky)) (hp' : chanceOf C (fun s => C.act lK s k = risky) ≤ p')
    (hle : ∀ b, (Contract.mass C - p') * κ b + p' * L' b ≤ p * L b)
    (hlt : ∃ b, (Contract.mass C - p') * κ b + p' * L' b < p * L b) : C.Superior lK lG ∧ (lK ∈ C.feasible → ¬ C.Justified lG) := by
  have k1 : ∀ b, (Contract.mass C - chanceOf C (fun s => C.act lK s k = risky)) * κ b + chanceOf C (fun s => C.act lK s k = risky) * L' b ≤
      (Contract.mass C - p') * κ b + p' * L' b := fun b => by nlinarith [mul_nonneg (sub_nonneg.2 hp') (sub_nonneg.2 (hκL b))]
  have k2 : ∀ b, p * L b ≤ chanceOf C (fun s => C.act lG s k = risky) * L b := fun b =>
    mul_le_mul_of_nonneg_right hp ((hκ b).trans ((hκL b).trans (hLL b)))
  have hS : C.Superior lK lG := by
    refine own_event_superior (E := fun _ s => C.act lG s k = risky) (E' := fun _ s => C.act lK s k = risky) (m := base) (c := κ) (D := L) (D' := L')
      hκ (fun b => (hκ b).trans (hκL b)) (fun b => (hκL b).trans (hLL b)) hLL alone capital (fun b => ?_) ?_
    · exact (k1 b).trans ((hle b).trans (k2 b))
    · obtain ⟨b, hb⟩ := hlt
      exact ⟨b, (k1 b).trans_lt (hb.trans_le (k2 b))⟩
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem deposit_contract_exists {early : C.State → W.Being → Prop} [∀ s b, Decidable (early s b)]
    (some : ∃ s, ∃ b ∈ G, early s b) (other : ∃ s, ∃ b ∈ G, ¬ early s b) {u : ℝ → ℝ} (hu : Monotone u) {d₁ dR R : ℝ} (hd₁ : HasDerivAt u d₁ 1)
    (hdR : HasDerivAt u dR R) (hdd : R * dR < d₁) (hR : 1 < R) {la : C.Law}
    (ha : ∀ s, ∀ b ∈ G, C.welfare la s b = if early s b then u 1 else u R) :
    ∃ c₁ c₂, 1 < c₁ ∧ c₁ < c₂ ∧ c₂ < R ∧
      (∑ i ∈ (C.states ×ˢ G).filter (fun i => early i.1 i.2), C.prob i.1 * C.chance i.2) * c₁ +
          (∑ i ∈ (C.states ×ˢ G).filter (fun i => ¬ early i.1 i.2), C.prob i.1 * C.chance i.2) * (c₂ / R) =
        ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 ∧
      ∀ lb, (∀ s, ∀ b ∈ G, C.welfare lb s b = if early s b then u c₁ else u c₂) →
        (∀ s b, b ∉ G → C.welfare lb s b = C.welfare la s b) → C.Superior lb la := by
  classical
  set A := ∑ i ∈ (C.states ×ˢ G).filter (fun i => early i.1 i.2), C.prob i.1 * C.chance i.2 with hA
  set B := ∑ i ∈ (C.states ×ˢ G).filter (fun i => ¬ early i.1 i.2), C.prob i.1 * C.chance i.2 with hB
  have hAB : A + B = ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 := Finset.sum_filter_add_sum_filter_not _ _ _
  have hA0 : 0 < A := by
    obtain ⟨s, b, hb, he⟩ := some
    exact Finset.sum_pos (fun i _ => C.weight_pos i.1 i.2) ⟨(s, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, hb⟩, he⟩⟩
  have hB0 : 0 < B := by
    obtain ⟨s, b, hb, he⟩ := other
    exact Finset.sum_pos (fun i _ => C.weight_pos i.1 i.2) ⟨(s, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨C.mem_states s, hb⟩, he⟩⟩
  have hT : 0 < A + B := by linarith
  have h0 : 0 < A / (A + B) := div_pos hA0 hT
  have h1 : A / (A + B) < 1 := (div_lt_one hT).2 (by linarith)
  have hR0 : 0 < R := by linarith
  obtain ⟨c₁, g1, g2, g3, g4⟩ := Finance.insurance_gain hd₁ hdR hdd h0 h1 hR
  have e1 : 1 - A / (A + B) = B / (A + B) := by field_simp; ring
  refine ⟨c₁, Finance.latePay R (A / (A + B)) c₁, g1, g2, g3, ?_, fun lb hb hout => ?_⟩
  · rw [← hAB]
    unfold Finance.latePay
    rw [e1]
    field_simp
    ring
  · unfold Finance.ddValue at g4
    rw [Finance.latePay_one h1.ne, e1] at g4
    have g5 : A * u 1 + B * u R < A * u c₁ + B * u (Finance.latePay R (A / (A + B)) c₁) := by
      have := mul_lt_mul_of_pos_left g4 hT
      have k : ∀ x y : ℝ, (A + B) * (A / (A + B) * x + B / (A + B) * y) = A * x + B * y := fun x y => by field_simp
      rwa [k, k] at this
    set c₂ := Finance.latePay R (A / (A + B)) c₁
    have m1 : u 1 ≤ u c₂ := hu (by linarith)
    have m2 : u c₁ ≤ u R := hu (by linarith)
    have m3 : u 1 ≤ u c₁ := hu g1.le
    have m4 : u c₂ ≤ u R := hu g3.le
    refine superior_of_net (S := G) hout (fun s b s' b' h2 h3 => ?_) ?_
    · have hbG : b ∈ G := by by_contra h; exact h2.ne (hout s b h).symm
      have hbG' : b' ∈ G := by by_contra h; exact h3.ne (hout s' b' h)
      rw [ha s b hbG, hb s b hbG] at h2
      rw [ha s' b' hbG', hb s' b' hbG'] at h3
      rw [ha s b hbG, hb s b hbG, ha s' b' hbG', hb s' b' hbG']
      split_ifs at h2 h3 ⊢ <;> first | exact ⟨m1, m2⟩ | linarith
    · have : net C G (C.welfare lb) (C.welfare la) = A * (u c₁ - u 1) + B * (u c₂ - u R) := by
        unfold net
        rw [← Finset.sum_filter_add_sum_filter_not (C.states ×ˢ G) (fun i => early i.1 i.2), hA, hB, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
          rw [ha _ _ (Finset.mem_product.1 h4).2, hb _ _ (Finset.mem_product.1 h4).2, ite_eq_left h5, ite_eq_left h5]
        · refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
          rw [ha _ _ (Finset.mem_product.1 h4).2, hb _ _ (Finset.mem_product.1 h4).2, ite_eq_right h5, ite_eq_right h5]
      rw [this]; linarith

section Numbers

open SmallTable

noncomputable def moneyTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  20 - if l then (if s = 0 then (if b.val < 3 then 4 else 6) else 1) else (if b.val < 3 then 4 else 6)

example : (mk moneyTab).Superior true false := by
  classical
  have h1 : chanceOf (mk moneyTab) (fun s => s = (0 : Fin 3)) = 1 := by
    rw [chance_eq (fun s : Fin 3 => if s = 0 then 1 else 0) fun s => by by_cases h : s = 0 <;> simp [h]]; simp
  have h3 : chanceOf (mk moneyTab) (fun _ => True) = 3 := by
    rw [chance_eq (fun _ : Fin 3 => 1) fun s => Or.inl ⟨trivial, rfl⟩]; norm_num
  refine own_event_superior (C := mk moneyTab) (E := fun _ _ => True) (E' := fun _ s => s = (0 : Fin 3)) (m := fun _ => 20) (c := fun _ => 1)
    (D := fun b : Fin 5 => if b.val < 3 then 4 else 6) (D' := fun b : Fin 5 => if b.val < 3 then 4 else 6) (fun _ => by norm_num)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num) (fun _ => le_rfl)
    (fun s b => Or.inl ⟨trivial, ?_⟩) (fun s b => ?_) (fun b => ?_) ⟨(0 : Fin 5), ?_⟩
  · show moneyTab false s b = _
    simp [moneyTab]
  · show s = (0 : Fin 3) ∧ moneyTab true s b = _ ∨ ¬ s = (0 : Fin 3) ∧ moneyTab true s b = _
    by_cases h : s = 0 <;> simp [moneyTab, h]
  · rw [h1, h3, mass_three]; split_ifs <;> norm_num
  · rw [h1, h3, mass_three]; norm_num

noncomputable def capitalTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ := 20 - if l then (if s = 2 then 5 else 1) else 6

def bankerAct (l : Bool) (s : Fin 3) (b : Fin 5) : Bool := decide (b = 1) && (!l || decide (s = 2))

noncomputable abbrev bankLaws : Contract Checks.TwoOffices.world :=
  let V : Assemble.Veil Checks.TwoOffices.world :=
    { State := Fin 3, states := Finset.univ, bad := GroupLift.Example.badE
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [Checks.TwoOffices.kindT] at hb }
  Assemble.assemble Bool Set.univ V (Assemble.Economy.table capitalTab fun _ _ _ h => absurd trivial h)
    (I := Assemble.Incentives.best V _ bankerAct (fun l s b a => capitalTab l s b - if a = bankerAct l s b then 0 else 1) (fun l s b => by simp)
      fun l s b a => by rw [ite_eq_left (rfl : bankerAct l s b = bankerAct l s b)]; split_ifs <;> norm_num)

theorem chance_bank {E : Fin 3 → Prop} (a : Fin 3 → ℝ) (h : ∀ s, (E s ∧ a s = 1) ∨ (¬ E s ∧ a s = 0)) : chanceOf bankLaws E = a 0 + a 1 + a 2 := by
  classical
  unfold chanceOf
  rw [Finset.sum_filter]
  show ∑ s : Fin 3, (if E s then (1 : ℝ) else 0) = _
  rw [Finset.sum_congr rfl fun s _ => show (if E s then (1 : ℝ) else 0) = a s by rcases h s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2],
    Fin.sum_univ_three]

example : bankLaws.Superior true false ∧ ¬ bankLaws.Justified false := by
  have hm : Contract.mass bankLaws = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    norm_num
  have e1 : chanceOf bankLaws (fun s => bankerAct false s 1 = true) = 3 := by
    rw [chance_bank (fun _ => 1) fun s => Or.inl ⟨by simp [bankerAct], rfl⟩]; norm_num
  have e2 : chanceOf bankLaws (fun s => bankerAct true s 1 = true) = 1 := by
    rw [chance_bank (fun s => if s = 2 then 1 else 0) fun s => by by_cases h : s = 2 <;> simp [bankerAct, h]]; simp
  have h := capital_superior (C := bankLaws) (k := (1 : Fin 5)) (risky := true) (lG := false) (lK := true) (base := fun _ => 20) (κ := fun _ => 1)
    (L := fun _ => 6) (L' := fun _ => 5) (p := 3) (p' := 1)
    (fun s b => Or.inl ⟨show bankerAct false s 1 = true by simp [bankerAct], show capitalTab false s b = 20 - 6 by simp [capitalTab]⟩)
    (fun s b => by
      show bankerAct true s 1 = true ∧ capitalTab true s b = 20 - 5 ∨ bankerAct true s 1 ≠ true ∧ capitalTab true s b = 20 - 1
      by_cases h : s = 2 <;> simp [bankerAct, capitalTab, h])
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) e1.ge e2.le (fun _ => by rw [hm]; norm_num) ⟨(0 : Fin 5), by rw [hm]; norm_num⟩
  exact ⟨h.1, h.2 (Set.mem_univ _)⟩

noncomputable def worthOf (x : ℝ) : ℝ := min x (27 / 20 + x / 10)

noncomputable def contractTab (l : Option (ℝ × ℝ)) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b.val < 2 then (match l with
    | none => if s.val ≤ b.val then worthOf 1 else worthOf 4
    | some c => if s.val ≤ b.val then worthOf c.1 else worthOf c.2) else 0

example : ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ c₁ < c₂ ∧ c₂ < 4 ∧ (mk contractTab).Superior (some (c₁, c₂)) none := by
  have hm : ∀ b : Fin 5, b ∈ ({0, 1} : Finset (Fin 5)) ↔ b.val < 2 := by decide
  have mono : Monotone worthOf := fun x y h => min_le_min h (by linarith)
  have d1 : HasDerivAt worthOf 1 1 := by
    refine (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num)] with x hx
    exact min_eq_left (by have := Set.mem_Iio.1 hx; linarith)
  have d2 : HasDerivAt worthOf (1 / 10) 4 := by
    have h : HasDerivAt (fun x : ℝ => 27 / 20 + x / 10) (1 / 10) 4 := ((hasDerivAt_id (4 : ℝ)).div_const 10).const_add _
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (3 / 2 : ℝ) < 4 by norm_num)] with x hx
    exact min_eq_right (by have := Set.mem_Ioi.1 hx; linarith)
  obtain ⟨c₁, c₂, h1, h2, h3, -, h4⟩ := deposit_contract_exists (C := mk contractTab) (G := ({0, 1} : Finset (Fin 5))) (early := fun s b => s.val ≤ b.val)
    ⟨(0 : Fin 3), (0 : Fin 5), by decide, le_rfl⟩ ⟨(2 : Fin 3), (0 : Fin 5), by decide, by decide⟩ mono d1 d2 (by norm_num) (by norm_num) (la := none)
    (fun s b hb => by show contractTab none s b = _; simp only [contractTab, (hm b).1 hb, ite_true])
  exact ⟨c₁, c₂, h1, h2, h3, h4 (some (c₁, c₂)) (fun s b hb => by show contractTab (some (c₁, c₂)) s b = _; simp only [contractTab, (hm b).1 hb, ite_true])
    fun s b hb => by
      show contractTab (some (c₁, c₂)) s b = contractTab none s b
      have h5 : ¬ b.val < 2 := fun h => hb ((hm b).2 h)
      simp only [contractTab, h5, ite_false]⟩

end Numbers

end Lex.BareFinanceCases
