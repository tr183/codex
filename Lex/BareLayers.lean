import Lex.BareTaxByClass
import Lex.BareCaseFacts
import Lex.BareRungs

namespace Lex.BareLayers

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts BareCaseFacts BareTaxByClass

variable {W : World} {C : Contract W}

def PaidByClass (C : Contract W) (l l' : C.Law) : Prop :=
  ∃ (S : Finset W.Being) (lo hi : ℕ → ℝ) (κ : W.Being → ℕ) (γ ρ : C.State → W.Being → ℕ) (a r : C.State → W.Being → ℝ),
    (∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) ∧ Within C S lo hi κ γ ρ (C.welfare l) a r (C.welfare l') ∧
      (∀ n, paid C S ρ r (C.welfare l') n ≤ spared C S κ γ (C.welfare l) a r n) ∧ Gains C S (C.welfare l) r (C.welfare l')

theorem PaidByClass.superior {l l' : C.Law} (h : PaidByClass C l l') : C.Superior l' l := by
  obtain ⟨S, lo, hi, κ, γ, ρ, a, r, h1, h2, h3, h4⟩ := h
  exact (superior_of_each_class h1 h2 h3 h4).1

theorem PaidByClass.of_moves {S : Finset W.Being} {l l' : C.Law} {lo hi : ℝ} (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x)
    (h : ∀ x ∈ S, Move C lo hi (C.welfare l') (C.welfare l) x) (hlt : 0 < net C S (C.welfare l') (C.welfare l)) : PaidByClass C l l' := by
  refine ⟨S, fun _ => lo, fun _ => hi, fun _ => 0, fun _ _ => 0, fun _ _ => 0, C.welfare l', C.welfare l', ho,
    ⟨h, fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩⟩, fun n => ?_, Or.inl hlt⟩
  have e : paid C S (fun _ _ => 0) (C.welfare l') (C.welfare l') n = 0 := by unfold paid; exact Finset.sum_eq_zero fun i _ => by simp
  have e' : spared C S (fun _ => 0) (fun _ _ => 0) (C.welfare l) (C.welfare l') (C.welfare l') n =
      if n = 0 then net C S (C.welfare l') (C.welfare l) else 0 := by
    unfold spared
    rw [Finset.sum_eq_zero (s := (C.states ×ˢ S).filter _) fun i _ => by simp, add_zero, net_eq_sum]
    split_ifs with hn
    · rw [Finset.filter_true_of_mem fun _ _ => hn.symm]
    · rw [Finset.filter_false_of_mem fun _ _ h => hn h.symm, Finset.sum_empty]
  rw [e, e']; split_ifs <;> linarith

open Classical in

theorem layers_from_facts {lay : ℕ → C.Law} {K k n : ℕ} (hn : n ≤ K) (hk : k ≤ K) (hf : ∀ j, j ∈ C.feasible ↔ ∃ m ≤ K, j = lay m)
    {P : Finset W.Being} {q L : W.Being → ℝ} {wr : ℕ → W.Being → C.State → Prop} (hL : ∀ b ∈ P, 0 < L b)
    (h1 : ∀ m ≤ K, ∀ b ∈ P, ∀ s, C.welfare (lay m) s b = q b - if wr m b s then L b else 0)
    (hfall : ∀ i j, i < j → j ≤ K → ∀ b ∈ P, pr C (wr j b) ≤ pr C (wr i b))
    (hsome : ∀ i j, i < j → j ≤ K → ∃ b ∈ P, pr C (wr j b) < pr C (wr i b) ∧ ∃ m₀, q b - L b < m₀ ∧
      ∀ s x, x ∉ P → C.welfare (lay j) s x < C.welfare (lay i) s x → m₀ ≤ C.welfare (lay j) s x)
    (hworth : ∀ m < k, PaidByClass C (lay m) (lay (m + 1))) {S : ℕ → Finset W.Being}
    (ho : ∀ i j, k ≤ i → i < j → j ≤ K → ∀ s x, x ∉ S j → C.welfare (lay j) s x = C.welfare (lay i) s x)
    (hdear : ∀ i j, k ≤ i → i < j → j ≤ K → net C (S j) (C.welfare (lay j)) (C.welfare (lay i)) < 0) :
    C.Justified (lay n) ↔ k ≤ n := by
  constructor
  · intro hj
    by_contra hlt
    push Not at hlt
    exact hj.2 (lay (n + 1)) ((hf _).2 ⟨n + 1, by omega, rfl⟩) (hworth n hlt).superior
  · refine fun hkn => ⟨(hf _).2 ⟨n, hn, rfl⟩, fun l hl hs => ?_⟩
    obtain ⟨m, hm, rfl⟩ := (hf l).1 hl
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · obtain ⟨b, hb, h0, m₀, hm₀, hpay⟩ := hsome m n hmn hn
      exact (undoing_not_superior hL (h1 m hm) (h1 n hn) (hfall m n hmn hn) hb h0 hm₀ hpay).2.2 hs
    · exact superior_irrefl _ hs
    · exact not_superior_of_net_neg (ho n m hkn hmn hm) (hdear n m hkn hmn hm) hs

section Suffering

variable {P : Finset W.Being} {σ L : W.Being → ℝ} {l l' : C.Law} {wr wr' : W.Being → C.State → Prop}

open Classical in

def Hurts (C : Contract W) (P : Finset W.Being) (σ L : W.Being → ℝ) (l l' : C.Law) (wr wr' : W.Being → C.State → Prop) : Prop :=
  (∀ b ∈ P, 0 < L b) ∧ (∀ b ∈ P, ∀ s, C.suffering l s b = σ b + if wr b s then L b else 0) ∧
    (∀ b ∈ P, ∀ s, C.suffering l' s b = σ b + if wr' b s then L b else 0) ∧ ∀ b, b ∉ P → ∀ s, C.suffering l' s b = C.suffering l s b

theorem Hurts.swap (h : Hurts C P σ L l l' wr wr') : Hurts C P σ L l' l wr' wr :=
  ⟨h.1, h.2.2.1, h.2.1, fun b hb s => (h.2.2.2 b hb s).symm⟩

theorem Hurts.each (h : Hurts C P σ L l l' wr wr') {b : W.Being} (hb : b ∈ P) (φ : ℝ → ℝ) :
    ∑ s ∈ C.states, C.prob s * (φ (negS C l' s b) - φ (negS C l s b)) =
      (φ (-σ b) - φ (-σ b - L b)) * (pr C (wr b) - pr C (wr' b)) := by
  classical
  unfold pr
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold negS
  rw [h.2.1 b hb s, h.2.2.1 b hb s]
  by_cases h1 : wr b s <;> by_cases h2 : wr' b s <;> simp [h1, h2, sub_eq_add_neg, add_comm] <;> ring

theorem suffering_prefers (h : Hurts C P σ L l l' wr wr') (hle : ∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b)) : VPrefers C l' l :=
  Eventually.of_forall fun T φ hφ => by
    have e := valueP_sub_eq (C := C) (u := negS C l') (v := negS C l) T φ
    refine sub_nonneg.1 (e ▸ Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le ?_)
    by_cases hb : b ∈ P
    · rw [h.each hb φ]
      exact mul_nonneg (sub_nonneg.2 (hφ.1 (by linarith [h.1 b hb]))) (sub_nonneg.2 (hle b hb))
    · refine (Finset.sum_eq_zero fun s _ => ?_).ge
      unfold negS; rw [h.2.2.2 b hb s, sub_self, mul_zero]

theorem suffering_superior (h : Hurts C P σ L l l' wr wr') (hle : ∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b))
    (hlt : ∃ b ∈ P, pr C (wr' b) < pr C (wr b)) : VSuperior C l' l := by
  obtain ⟨b₀, hb₀, h0⟩ := hlt
  refine ⟨suffering_prefers h hle, id, chooser_id, (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
  have e := valueP_sub_eq (C := C) (u := negS C l') (v := negS C l) T id
  refine sub_pos.1 (e ▸ Finset.sum_pos' (fun b _ => mul_nonneg (C.chance_pos b).le ?_) ⟨b₀, W.mem_upto.2 hT, mul_pos (C.chance_pos b₀) ?_⟩)
  · by_cases hb : b ∈ P
    · rw [h.each hb id]
      exact mul_nonneg (by simp only [id]; linarith [h.1 b hb]) (sub_nonneg.2 (hle b hb))
    · refine (Finset.sum_eq_zero fun s _ => ?_).ge
      unfold negS; rw [h.2.2.2 b hb s, sub_self, mul_zero]
  · rw [h.each hb₀ id]
    exact mul_pos (by simp only [id]; linarith [h.1 b₀ hb₀]) (sub_pos.2 h0)

theorem not_vSuperior (h : VPrefers C l l') : ¬ VSuperior C l' l := fun ⟨_, φ, hφ, hlt⟩ => by
  obtain ⟨T, h1, h2⟩ := (h.and hlt).exists
  exact absurd (h1 φ hφ) (not_le.2 h2)

variable {we : C.Law → W.Being → C.State → Prop}

theorem fewest_errors_protects (h : ∀ k ∈ C.feasible, Hurts C P σ L k l (we k) (we l) ∧ ∀ b ∈ P, pr C (we l b) ≤ pr C (we k b)) :
    VeiledProtects C l :=
  veiledProtects_of_not fun k hk => not_vSuperior (suffering_prefers (h k hk).1 (h k hk).2)

theorem errors_fail (hk : l' ∈ C.feasible) (h : Hurts C P σ L l l' wr wr') (hle : ∀ b ∈ P, pr C (wr' b) ≤ pr C (wr b)) {b₀ : W.Being} (hb₀ : b₀ ∈ P)
    (h0 : pr C (wr' b₀) < pr C (wr b₀)) (hcons : ∀ s, ¬ C.consents l s b₀) : ¬ VeiledProtects C l := fun hP => by
  obtain ⟨s, h1, h2⟩ := BareRungs.exists_state h0
  refine hcons s (hP l' hk (suffering_superior h hle ⟨b₀, hb₀, h0⟩) s b₀ ?_)
  rw [h.2.1 b₀ hb₀, h.2.2.1 b₀ hb₀]
  simp only [h1, h2, ite_true, ite_false]
  linarith [h.1 b₀ hb₀]

theorem top_alone (hl : C.Justified l) (h : ∀ k ∈ C.feasible, Hurts C P σ L k l (we k) (we l) ∧ ∀ b ∈ P, pr C (we l b) ≤ pr C (we k b))
    (hs : ∀ k, C.Justified k → k ≠ l → ∃ b ∈ P, pr C (we l b) < pr C (we k b) ∧ ∀ s, ¬ C.consents k s b) : cascadeSuffering C = {l} :=
  BareRungs.keeps_one hl (fewest_errors_protects h) fun k hk hne => by
    obtain ⟨b, hb, h0, hc⟩ := hs k hk hne
    exact errors_fail hl.1 (h k hk.1).1 (h k hk.1).2 hb h0 hc

theorem all_kept (h : ∀ j ∈ C.feasible, ∀ k ∈ C.feasible, Hurts C P σ L j k (we j) (we k) ∧ ∀ b ∈ P, pr C (we k b) = pr C (we j b)) :
    cascadeSuffering C = {l | C.Justified l} :=
  BareRungs.keeps_all fun a ha b hb => not_vSuperior (suffering_prefers (h b hb a ha.1).1 fun x hx => ((h b hb a ha.1).2 x hx).le)

end Suffering

section Numbers

open SmallTable

noncomputable def oneLayer (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then 10 - (if s = 0 ∨ (s = 1 ∧ l = false) then 4 else 0) else if b = 3 then 20 - (if l then 1 else 0) else 9

theorem numbers_layers : ∀ n ≤ 1, ((mk oneLayer).Justified (decide (n = 1)) ↔ 1 ≤ n) := by
  classical
  intro n hn
  have hP : ∀ s (b : Fin 5), b ∉ ({2, 3} : Finset (Fin 5)) → ∀ l l', oneLayer l s b = oneLayer l' s b := fun s b hb l l' => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [oneLayer, hb.1, hb.2]
  have t0 : oneLayer true 0 2 = 6 ∧ oneLayer true 1 2 = 10 ∧ oneLayer true 2 2 = 10 := by norm_num [oneLayer]
  have t1 : oneLayer false 0 2 = 6 ∧ oneLayer false 1 2 = 6 ∧ oneLayer false 2 2 = 10 := by norm_num [oneLayer]
  have t3 : ∀ s, oneLayer true s 3 = 19 ∧ oneLayer false s 3 = 20 := fun s => by norm_num [oneLayer]
  have hnet : net (mk oneLayer) ({2, 3} : Finset (Fin 5)) ((mk oneLayer).welfare true) ((mk oneLayer).welfare false) = 1 := by
    unfold net
    rw [Finset.sum_product]
    show ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (oneLayer true s b - oneLayer false s b) = _
    rw [Fin.sum_univ_three, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      t0.1, t0.2.1, t0.2.2, t1.1, t1.2.1, t1.2.2, (t3 0).1, (t3 0).2, (t3 1).1, (t3 1).2, (t3 2).1, (t3 2).2]
    norm_num
  have prc : ∀ A : Fin 3 → Prop, pr (mk oneLayer) A = (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    rw [Fin.sum_univ_three]; simp only [one_mul]
  have two : ∀ {m : ℕ}, m ≤ 1 → m = 0 ∨ m = 1 := fun h => by omega
  refine layers_from_facts (C := mk oneLayer) (lay := fun n => decide (n = 1)) (K := 1) (k := 1) (P := ({2} : Finset (Fin 5))) (q := fun _ => 10) (L := fun _ => 4)
    (wr := fun n _ (s : Fin 3) => s = 0 ∨ (s = 1 ∧ n = 0)) (S := fun _ => ∅) hn le_rfl (fun j => ⟨fun _ => ?_, fun _ => trivial⟩)
    (fun _ _ => by norm_num) (fun m hm b hb s => ?_) (fun i j hij hj b _ => ?_) (fun i j hij hj => ?_) (fun m hm => ?_) (fun i j hi hij hj => by omega) fun i j hi hij hj => by omega
  · cases j
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, le_rfl, rfl⟩
  · rw [Finset.mem_singleton.1 hb]
    show oneLayer (decide (m = 1)) s 2 = _
    rcases two hm with rfl | rfl <;> norm_num [oneLayer]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    rw [prc, prc]; norm_num
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine ⟨(2 : Fin 5), Finset.mem_singleton_self _, by rw [prc, prc]; norm_num, 19, by norm_num, fun s x hx hlt => ?_⟩
    change oneLayer true s x < oneLayer false s x at hlt
    show 19 ≤ oneLayer true s x
    by_cases h3 : x = (3 : Fin 5)
    · rw [h3, (t3 s).1]
    · rw [hP s x (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hx (Finset.mem_singleton.2 h), h3⟩) true false] at hlt
      exact absurd hlt (lt_irrefl _)
  · obtain rfl : m = 0 := by omega
    refine PaidByClass.of_moves (S := ({2, 3} : Finset (Fin 5))) (lo := 6) (hi := 10) (fun s x hx => (hP s x hx _ _).le) (fun x hx => Or.inl fun s => ?_) (by
      show 0 < net (mk oneLayer) ({2, 3} : Finset (Fin 5)) ((mk oneLayer).welfare true) ((mk oneLayer).welfare false)
      rw [hnet]; norm_num)
    show (oneLayer false s x < oneLayer true s x → oneLayer false s x ≤ 6 ∧ oneLayer true s x ≤ 10) ∧
      (oneLayer true s x < oneLayer false s x → 6 ≤ oneLayer true s x ∧ 10 ≤ oneLayer false s x)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · obtain rfl | rfl | rfl : s = (0 : Fin 3) ∨ s = (1 : Fin 3) ∨ s = (2 : Fin 3) := by revert s; decide
      · rw [t0.1, t1.1]; norm_num
      · rw [t0.2.1, t1.2.1]; norm_num
      · rw [t0.2.2, t1.2.2]; norm_num
    · rw [Finset.mem_singleton.1 hx, (t3 s).1, (t3 s).2]; norm_num

end Numbers

end Lex.BareLayers

#print axioms Lex.BareLayers.layers_from_facts
#print axioms Lex.BareLayers.PaidByClass.of_moves
#print axioms Lex.BareLayers.fewest_errors_protects
#print axioms Lex.BareLayers.errors_fail
#print axioms Lex.BareLayers.top_alone
#print axioms Lex.BareLayers.all_kept
#print axioms Lex.BareLayers.numbers_layers
