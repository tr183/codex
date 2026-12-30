import Lex.BareTaxOfCourts
import Lex.BareCaseFacts

namespace Lex.BareCourtMenu

open Finset Contract Filter FiniteLots BareAnyTwo BareReform BareVerdicts BareTaxByClass BareTaxOfCourts BareCaseFacts

variable {W : World} {C : Contract W} {l l' : C.Law} {K : Type*} [DecidableEq K]

structure EvenlyPaid (C : Contract W) (S : Finset W.Being) (l l' : C.Law) (κ : W.Being → K) (h d : K → ℝ) (wr wr' ex : W.Being → C.State → Prop) (θ : ℝ) : Prop where
  part_nonneg : 0 ≤ θ
  loss_nonneg : ∀ n, 0 ≤ d n
  without : ∀ s, ∀ x ∈ S, (wr x s → C.welfare l s x = h (κ x) - d (κ x)) ∧ (¬ wr x s → C.welfare l s x = h (κ x))
  with_it : ∀ s, ∀ x ∈ S, (wr' x s → C.welfare l' s x = h (κ x) - d (κ x)) ∧
    (¬ wr' x s → C.welfare l' s x = h (κ x) - evenLevy C S κ d wr wr' ex θ s x)
  exempt : ∀ x s, wr' x s → ex x s
  others : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x
  no_class_worse : ∀ n, 0 ≤ averted C S κ d wr wr' n
  fit : ∀ n, 0 < averted C S κ d wr wr' n → averted C S κ d wr wr' n < d n * paying C S κ ex n
  some_better : ∃ n, 0 < averted C S κ d wr wr' n

namespace EvenlyPaid

variable {S : Finset W.Being} {κ : W.Being → K} {h d : K → ℝ} {wr wr' ex : W.Being → C.State → Prop} {θ : ℝ}

theorem fit' (H : EvenlyPaid C S l l' κ h d wr wr' ex θ) (n : K) : averted C S κ d wr wr' n ≤ d n * paying C S κ ex n := by
  rcases (H.no_class_worse n).eq_or_lt with e | e
  · rw [← e]; exact mul_nonneg (H.loss_nonneg n) (paying_nonneg ex n)
  · exact (H.fit n e).le

theorem below (H : EvenlyPaid C S l l' κ h d wr wr' ex θ) (h1 : θ ≤ 1) (s : C.State) (x : W.Being) (hx : 0 < evenLevy C S κ d wr wr' ex θ s x) :
    evenLevy C S κ d wr wr' ex θ s x < d (κ x) := by
  unfold evenLevy at hx ⊢
  split_ifs at hx ⊢ with he
  · exact absurd hx (lt_irrefl _)
  · have ha : 0 < averted C S κ d wr wr' (κ x) := by
      rcases (H.no_class_worse (κ x)).eq_or_lt with e | e
      · rw [← e, zero_div, mul_zero] at hx; exact absurd hx (lt_irrefl _)
      · exact e
    have hf := H.fit (κ x) ha
    have hp : 0 < paying C S κ ex (κ x) := by
      rcases (paying_nonneg (C := C) (S := S) (κ := κ) ex (κ x)).eq_or_lt with e | e
      · rw [← e, mul_zero] at hf; exact absurd (ha.trans hf) (lt_irrefl _)
      · exact e
    exact (mul_le_of_le_one_left (div_pos ha hp).le h1).trans_lt (by rwa [div_lt_iff₀ hp])

theorem superior_iff (H : EvenlyPaid C S l l' κ h d wr wr' ex θ) : C.Superior l' l ↔ θ ≤ 1 := by
  constructor
  · exact fun hs => (worth_iff H.part_nonneg H.loss_nonneg H.without H.with_it H.exempt H.others H.no_class_worse H.fit' H.some_better).1 hs.1
  · intro h1
    refine (levy_within_class (laid_even H.part_nonneg h1 H.loss_nonneg H.without H.with_it H.exempt (fun s x hx => (H.others s x hx).ge) H.no_class_worse H.fit')
      (fun s x _ => H.below h1 s x) (fun n => ?_) H.some_better).1
    rw [(evenLevy_spec H.no_class_worse H.fit' H.part_nonneg).2.2.2 n]
    exact mul_le_of_le_one_left (H.no_class_worse n) h1

end EvenlyPaid

theorem key_superior_iff {S : Finset W.Being} {lo hi : K → ℝ} {κ : W.Being → K} {γ ρ : C.State → W.Being → K} {a r : C.State → W.Being → ℝ}
    (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) (h : Within C S lo hi κ γ ρ (C.welfare l) a r (C.welfare l'))
    {T : Finset K} (hT : ∀ x ∈ S, κ x ∈ T ∧ ∀ s, γ s x ∈ T ∧ ρ s x ∈ T) {B G : ℝ} (hG : 0 < G)
    (hB : ∑ n ∈ T, paid C S ρ r (C.welfare l') n = B) (hG' : ∑ n ∈ T, spared C S κ γ (C.welfare l) a r n = G)
    (hpos : ∀ n, 0 ≤ spared C S κ γ (C.welfare l) a r n)
    (hkey : ∀ n, paid C S ρ r (C.welfare l') n = B * (spared C S κ γ (C.welfare l) a r n / G))
    (hs : ∃ m, (∀ s, ∀ x ∈ S, C.welfare l' s x < r s x → m ≤ C.welfare l' s x) ∧
      0 < ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) m - min (C.welfare l i.1 i.2) m)) : C.Superior l' l ↔ B ≤ G := by
  refine ⟨fun h1 => (key_iff ho h hT hG hB hG' hpos hkey).1 h1.1, fun hle => ?_⟩
  refine (superior_of_each_class (fun s x hx => (ho s x hx).ge) h (fun n => ?_) (Or.inr hs)).1
  rw [hkey n, ← mul_div_assoc, div_le_iff₀ hG]
  linarith [mul_le_mul_of_nonneg_right hle (hpos n)]

open Classical in

def Spares (C : Contract W) (l k : C.Law) : Prop :=
  ∃ (P : Finset W.Being) (q L : W.Being → ℝ) (wr wr' : W.Being → C.State → Prop), (∀ b ∈ P, 0 < L b) ∧
    (∀ b ∈ P, ∀ s, C.welfare k s b = q b - if wr b s then L b else 0) ∧ (∀ b ∈ P, ∀ s, C.welfare l s b = q b - if wr' b s then L b else 0) ∧
      (∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b)) ∧ ∃ b ∈ P, pr C (wr' b) < pr C (wr b) ∧ ∃ m, q b - L b < m ∧
        ∀ s x, x ∉ P → C.welfare l s x < C.welfare k s x → m ≤ C.welfare l s x

theorem Spares.not_superior {k : C.Law} (h : Spares C l k) : ¬ C.Superior k l := by
  obtain ⟨P, q, L, wr, wr', h1, h2, h3, h4, b, hb, h5, m, hm, h6⟩ := h
  exact (undoing_not_superior h1 h2 h3 h4 hb h5 hm h6).2.2

theorem menu_from_facts (hl : l ∈ C.feasible) {B : Set C.Law} {S : C.Law → Finset W.Being} {κ : C.Law → W.Being → K} {h d : C.Law → K → ℝ}
    {wr wr' ex : C.Law → W.Being → C.State → Prop} {θ : C.Law → ℝ}
    (hB : ∀ k ∈ C.feasible, k ∈ B → EvenlyPaid C (S k) l k (κ k) (h k) (d k) (wr k) (wr' k) (ex k) (θ k))
    (hN : ∀ k ∈ C.feasible, k ∉ B → k = l ∨ Spares C l k) : C.Justified l ↔ ∀ k ∈ C.feasible, k ∈ B → 1 < θ k := by
  constructor
  · exact fun hj k hk hkB => not_le.1 fun hle => hj.2 k hk ((hB k hk hkB).superior_iff.2 hle)
  · refine fun hall => ⟨hl, fun k hk hs => ?_⟩
    by_cases hkB : k ∈ B
    · exact absurd ((hB k hk hkB).superior_iff.1 hs) (not_le.2 (hall k hk hkB))
    · rcases hN k hk hkB with rfl | h
      · exact superior_irrefl _ hs
      · exact h.not_superior hs

section Numbers

open SmallTable

noncomputable abbrev part (θ : ℝ) : Fin 3 → Fin 5 → ℝ := evenLevy (mk (tbl due)) four cls loss (wrongs false) (wrongs true) (wrongs true) θ

theorem paying_tbl (n : Bool) : paying (mk (tbl due)) four cls (wrongs true) n = 5 := by
  have e : ∀ x : Fin 5, pr (mk (tbl due)) (fun s => ¬ wrongs true x s) = if x = 0 ∨ x = 2 then 2 else 3 := fun x => by
    unfold pr
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    rw [Fin.sum_univ_three]
    by_cases hx : x = 0 ∨ x = 2 <;> simp [wrongs, hx] <;> norm_num
  show ∑ x ∈ four with cls x = n, (1 : ℝ) * pr (mk (tbl due)) (fun s => ¬ wrongs true x s) = 5
  rw [Finset.sum_congr rfl fun x _ => by rw [e]]
  cases n
  · rw [f0, Finset.sum_pair (by decide)]; simp; norm_num
  · rw [f1, Finset.sum_pair (by decide)]; simp; norm_num

theorem tbl_even {θ : ℝ} (h0 : 0 ≤ θ) : EvenlyPaid (mk (tbl (part θ))) four false true cls full loss (wrongs false) (wrongs true) (wrongs true) θ := by
  have hl : ∀ n, 0 < loss n := fun n => by unfold loss; split_ifs <;> norm_num
  have g := evenLevy_spec (C := mk (tbl due)) (S := four) (κ := cls) (d := loss) (wr := wrongs false) (wr' := wrongs true) (ex := wrongs true)
    (θ := θ) (fun n => by rw [tbl_averted]; exact (hl n).le) (fun n => fits (fun m => (hl m).le) n) h0
  refine ⟨h0, fun n => (hl n).le, fun s x hx => ?_, fun s x hx => ?_, fun _ _ h => h, fun s x hx => ?_, fun n => ?_, fun n _ => ?_, ⟨true, ?_⟩⟩
  · show (wrongs false x s → tbl (part θ) false s x = _) ∧ (¬ wrongs false x s → tbl (part θ) false s x = _)
    unfold tbl
    rw [ite_eq_left hx]
    exact ⟨fun h => by rw [ite_eq_left h]; simp, fun h => by rw [ite_eq_right h]; simp⟩
  · show (wrongs true x s → tbl (part θ) true s x = full (cls x) - loss (cls x)) ∧
      (¬ wrongs true x s → tbl (part θ) true s x = full (cls x) - part θ s x)
    unfold tbl
    rw [ite_eq_left hx]
    have z : wrongs true x s → part θ s x = 0 := fun h => g.2.1 s x h
    exact ⟨fun h => by rw [ite_eq_left h, z h]; simp, fun h => by rw [ite_eq_right h]; simp⟩
  · show tbl (part θ) true s x = tbl (part θ) false s x
    unfold tbl; rw [ite_eq_right hx, ite_eq_right hx]
  · rw [tbl_averted]; exact (hl n).le
  · rw [tbl_averted, show paying (mk (tbl (part θ))) four cls (wrongs true) n = 5 from paying_tbl n]; linarith [hl n]
  · rw [tbl_averted]; exact hl _

example : (mk (tbl (part 1))).Superior true false ∧ ¬ (mk (tbl (part (14 / 13)))).Superior true false :=
  ⟨(tbl_even (by norm_num)).superior_iff.2 le_rfl, fun h => absurd ((tbl_even (by norm_num)).superior_iff.1 h) (by norm_num)⟩

example {θ : ℝ} (h0 : 0 ≤ θ) : (mk (tbl (part θ))).Justified false ↔ 1 < θ := by
  rw [menu_from_facts (C := mk (tbl (part θ))) (l := false) (by trivial) (B := {k | k = true}) (S := fun _ => four) (κ := fun _ => cls) (h := fun _ => full)
    (d := fun _ => loss) (wr := fun _ => wrongs false) (wr' := fun _ => wrongs true) (ex := fun _ => wrongs true) (θ := fun _ => θ)
    (fun k _ hk => by rw [show k = true from hk]; exact tbl_even h0) fun k _ hk => Or.inl (by
      rcases Bool.eq_false_or_eq_true k with e | e
      · exact absurd e hk
      · exact e)]
  exact ⟨fun h => h true (by trivial) rfl, fun h _ _ _ => h⟩

noncomputable def paidCounsel (c : ℝ) (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 2 then (if l then 7 else 4) else if b = 3 then (if l then 20 - c else 20) else 9

noncomputable def beforeTax (_ : Fin 3) (b : Fin 5) : ℝ := if b = 2 then 7 else if b = 3 then 20 else 9

theorem two_three (g : Fin 3 → Fin 5 → ℝ) : ∑ i ∈ (Finset.univ : Finset (Fin 3)) ×ˢ ({2, 3} : Finset (Fin 5)), g i.1 i.2 =
    (g 0 2 + g 1 2 + g 2 2) + (g 0 3 + g 1 3 + g 2 3) := by
  rw [Finset.sum_product_right, Finset.sum_pair (by decide), Fin.sum_univ_three, Fin.sum_univ_three]

theorem counsel_two (c : ℝ) (s : Fin 3) : paidCounsel c true s 2 = 7 ∧ paidCounsel c false s 2 = 4 ∧ beforeTax s 2 = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [paidCounsel, beforeTax]

theorem counsel_three (c : ℝ) (s : Fin 3) : paidCounsel c true s 3 = 20 - c ∧ paidCounsel c false s 3 = 20 ∧ beforeTax s 3 = 20 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [paidCounsel, beforeTax]

example {c : ℝ} (h0 : 0 < c) (hc : c ≤ 13) : (mk (paidCounsel c)).Superior true false ↔ 3 * c ≤ 9 := by
  classical
  have e2 : ∀ s, (mk (paidCounsel c)).welfare true s (2 : Fin 5) = 7 ∧ (mk (paidCounsel c)).welfare false s (2 : Fin 5) = 4 ∧ beforeTax s 2 = 7 := counsel_two c
  have e3 : ∀ s, (mk (paidCounsel c)).welfare true s (3 : Fin 5) = 20 - c ∧ (mk (paidCounsel c)).welfare false s (3 : Fin 5) = 20 ∧ beforeTax s 3 = 20 := counsel_three c
  have pd : paid (mk (paidCounsel c)) ({2, 3} : Finset (Fin 5)) (fun _ _ => ()) beforeTax ((mk (paidCounsel c)).welfare true) () = 3 * c := by
    unfold paid
    rw [Finset.filter_true_of_mem fun _ _ => rfl]
    refine (two_three fun s b => (1 : ℝ) * 1 * (beforeTax s b - paidCounsel c true s b)).trans ?_
    simp only [(counsel_two c _).1, (counsel_two c _).2.2, (counsel_three c _).1, (counsel_three c _).2.2]; ring
  have sp : spared (mk (paidCounsel c)) ({2, 3} : Finset (Fin 5)) (fun _ => ()) (fun _ _ => ()) ((mk (paidCounsel c)).welfare false)
      ((mk (paidCounsel c)).welfare false) beforeTax () = 9 := by
    unfold spared
    rw [Finset.sum_eq_zero (s := ({2, 3} : Finset (Fin 5)).filter _) fun x _ => by unfold own; simp, zero_add, Finset.filter_true_of_mem fun _ _ => rfl]
    refine (two_three fun s b => (1 : ℝ) * 1 * (beforeTax s b - paidCounsel c false s b)).trans ?_
    simp only [(counsel_two c _).2.1, (counsel_two c _).2.2, (counsel_three c _).2.1, (counsel_three c _).2.2]; norm_num
  refine key_superior_iff (C := mk (paidCounsel c)) (S := ({2, 3} : Finset (Fin 5))) (lo := fun _ : Unit => 4) (hi := fun _ => 7) (κ := fun _ => ()) (γ := fun _ _ => ())
    (ρ := fun _ _ => ()) (a := (mk (paidCounsel c)).welfare false) (r := beforeTax) (fun s x hx => ?_) ⟨fun x _ => Or.inl fun s => ⟨fun h => absurd h (lt_irrefl _), fun h =>
      absurd h (lt_irrefl _)⟩, fun s x hx => ?_, fun s x hx => ?_⟩ (T := Finset.univ) (fun _ _ => ⟨Finset.mem_univ _, fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
    (B := 3 * c) (G := 9) (by norm_num) ?_ ?_ (fun n => by rw [sp]; norm_num) (fun n => by rw [sp, pd]; norm_num) ⟨7, fun s x hx h => ?_, ?_⟩
  · have h2 : x ≠ (2 : Fin 5) := fun h => hx (by rw [h]; decide)
    have h3 : x ≠ (3 : Fin 5) := fun h => hx (by rw [h]; decide)
    show paidCounsel c true s x = paidCounsel c false s x
    unfold paidCounsel; rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h2, ite_eq_right h3]
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [(e2 s).2.1, (e2 s).2.2]; norm_num
    · rw [Finset.mem_singleton.1 hx, (e3 s).2.1, (e3 s).2.2]; norm_num
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [(e2 s).1, (e2 s).2.2]; norm_num
    · rw [Finset.mem_singleton.1 hx, (e3 s).1, (e3 s).2.2]; exact ⟨by linarith, fun _ => ⟨by linarith, by norm_num⟩⟩
  · rw [Finset.univ_unique, Finset.sum_singleton]; exact pd
  · rw [Finset.univ_unique, Finset.sum_singleton]; exact sp
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [(e2 s).1]
    · rw [Finset.mem_singleton.1 hx, (e3 s).1]; linarith
  · refine lt_of_lt_of_eq ?_ (two_three fun s b => (1 : ℝ) * 1 * (min (beforeTax s b) 7 - min (paidCounsel c false s b) 7)).symm
    simp only [(counsel_two c _).2.1, (counsel_two c _).2.2, (counsel_three c _).2.1, (counsel_three c _).2.2]; norm_num

end Numbers

end Lex.BareCourtMenu

#print axioms Lex.BareCourtMenu.EvenlyPaid.below
#print axioms Lex.BareCourtMenu.EvenlyPaid.superior_iff
#print axioms Lex.BareCourtMenu.key_superior_iff
#print axioms Lex.BareCourtMenu.Spares.not_superior
#print axioms Lex.BareCourtMenu.menu_from_facts
