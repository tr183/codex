import Lex.ThresholdPolicies

namespace Lex.TrialLots

open Finset Contract ThresholdPolicies

noncomputable section

def kind4 : Fin 4 → Kind := ![.ai, .ai, .human, .human]
def subst4 : Fin 4 → Substrate := ![.cyber, .robot, .body, .body]
def lin4 : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def chance4 : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1, 1]

abbrev world4 (E : Type) : World where
  Being := Fin 4
  Entity := Empty
  kind := kind4
  substrate := subst4
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := E
  Lineage := Fin 3
  lineage := lin4
  lives b := by fin_cases b <;> simp [kind4, subst4, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kind4]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [lin4, kind4]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [lin4, kind4]

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ}

abbrev Rule (E : Type) (n : ℕ) := (E → Fin (n + 2)) × Finset E

def Conv (l : Rule E n) (e : E) (u : Fin (n + 1)) : Prop := e ∉ l.2 ∧ u.val < (l.1 e).val

instance (l : Rule E n) (e : E) (u : Fin (n + 1)) : Decidable (Conv l e u) := by unfold Conv; infer_instance

def lev (wA pen wV harm : ℝ) (l : Rule E n) (s : Fin 3 × E × Fin (n + 1)) (b : Fin 4) : ℝ :=
  if b = 0 then wA - (if Conv l s.2.1 s.2.2 then pen else 0)
  else if b = 2 then wV - (if s.1 = 0 ∧ ¬ Conv l s.2.1 s.2.2 then harm else 0) else 0

theorem lin4_split (L : Fin 3) : ∑ b ∈ univ.filter (fun b => lin4 b = L), chance4 b = 1 := by
  rw [sum_filter, Fin.sum_univ_four]
  fin_cases L <;> norm_num [lin4, chance4]

abbrev con (n : ℕ) (q : Fin 3 × E → ℝ) (hq : ∀ s, 0 < q s) (wA pen wV harm : ℝ) : Contract (world4 E) :=
  Assemble.assemble (Rule E n) Set.univ
    { State := Fin 3 × E × Fin (n + 1), states := univ, prob := fun s => q (s.1, s.2.1) / (n + 1)
      prob_pos := fun s => div_pos (hq _) (by positivity)
      bad := fun s b => lin4 b = s.1
      some_bad := fun s => by
        obtain ⟨k, e, u⟩ := s
        fin_cases k
        exacts [⟨0, by simp [lin4]⟩, ⟨2, by simp [lin4]⟩, ⟨3, by simp [lin4]⟩]
      some_good := fun s => by
        obtain ⟨k, e, u⟩ := s
        fin_cases k
        exacts [⟨2, trivial, by simp [lin4]⟩, ⟨0, trivial, by simp [lin4]⟩, ⟨0, trivial, by simp [lin4]⟩]
      bad_possible := fun b _ => by
        obtain ⟨e⟩ := (inferInstance : Nonempty E)
        refine ⟨⟨(lin4 b, e, 0), rfl⟩, ⟨(lin4 b + 1, e, 0), ?_⟩⟩
        fin_cases b <;> simp [lin4]
      chance := chance4, chance_pos := fun b => by fin_cases b <;> norm_num [chance4]
      standing_split := fun L => by
        rw [show ((world4 E).finite_lineage L).toFinset = univ.filter (fun b => lin4 b = L) by ext b; simp]
        exact lin4_split L
      copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [lin4, chance4]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kind4] }
    (Assemble.Economy.table (lev wA pen wV harm) fun _ _ _ h => absurd trivial h)
    (N :=
      { free := fun l b e => b = 0 → e ∈ l.2
        Measure := E × Fin (n + 2)
        inForce := fun l m => l.1 m.1 = m.2 ∧ m.2 ≠ 0
        without := fun l m => (Function.update l.1 m.1 0, l.2)
        without_feasible := fun _ _ _ _ => Set.mem_univ _ })

def pG (q : Fin 3 × E → ℝ) (e : E) : ℝ := q (0, e)
def pR (q : Fin 3 × E → ℝ) (e : E) : ℝ := ∑ k, q (k, e)

def lossA (wA pen : ℝ) (φ : ℝ → ℝ) : ℝ := 1 / 2 * (φ wA - φ (wA - pen))
def lossV (wV harm : ℝ) (φ : ℝ → ℝ) : ℝ := φ wV - φ (wV - harm)

def net (q : Fin 3 × E → ℝ) (wA pen wV harm : ℝ) (φ : ℝ → ℝ) (e : E) : ℝ := lossV wV harm φ * pG q e - lossA wA pen φ * pR q e

def eff (l : Rule E n) (e : E) : ℝ := if e ∈ l.2 then 0 else ((l.1 e).val : ℝ) / (n + 1)

variable {q : Fin 3 × E → ℝ} {hq : ∀ s, 0 < q s} {wA pen wV harm : ℝ}

omit [Fintype E] [Nonempty E] in
theorem count (l : Rule E n) (e : E) (x : ℝ) :
    ∑ u : Fin (n + 1), (if Conv l e u then x / (n + 1) else 0) = eff l e * x := by
  unfold Conv eff
  by_cases he : e ∈ l.2
  · simp [he]
  · simp only [he, not_false_eq_true, true_and, ite_false]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < (l.1 e).val then x / ((n : ℝ) + 1) else 0) (n + 1), ← sum_filter]
    have hf : (range (n + 1)).filter (· < (l.1 e).val) = range (l.1 e).val := by
      ext i; simp only [mem_filter, mem_range]
      have := (l.1 e).isLt
      omega
    rw [hf, sum_const, card_range, nsmul_eq_mul]; ring

def rest (n : ℕ) (q : Fin 3 × E → ℝ) (wA wV harm : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ k, ∑ e : E, ∑ _u : Fin (n + 1), q (k, e) / (n + 1) * (1 / 2 * φ wA + 3 / 2 * φ 0 + φ (wV - if k = 0 then harm else 0))

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : Rule E n) :
    (con n q hq wA pen wV harm).value T φ l = rest n q wA wV harm φ + ∑ e, eff l e * net q wA pen wV harm φ e := by
  have hu : (world4 E).upto T = (univ : Finset (Fin 4)) := by
    ext b; exact ⟨fun _ => mem_univ _, fun _ => (World.mem_upto _).2 (Nat.zero_le _)⟩
  have state : ∀ s : Fin 3 × E × Fin (n + 1), ∑ b : Fin 4, q (s.1, s.2.1) / (n + 1) * chance4 b * φ (lev wA pen wV harm l s b) =
      q (s.1, s.2.1) / (n + 1) * (1 / 2 * φ wA + 3 / 2 * φ 0 + φ (wV - if s.1 = 0 then harm else 0)) +
        if Conv l s.2.1 s.2.2 then q (s.1, s.2.1) * ((if s.1 = 0 then lossV wV harm φ else 0) - lossA wA pen φ) / (n + 1) else 0 := by
    rintro ⟨k, e, u⟩
    rw [Fin.sum_univ_four]
    by_cases h : Conv l e u <;> by_cases hk : k = 0 <;> simp [lev, chance4, h, hk, lossA, lossV] <;> ring
  have h0 : (con n q hq wA pen wV harm).value T φ l =
      ∑ s : Fin 3 × E × Fin (n + 1), ∑ b : Fin 4, q (s.1, s.2.1) / (n + 1) * chance4 b * φ (lev wA pen wV harm l s b) := by
    unfold Contract.value; rw [hu]
  rw [h0, sum_congr rfl fun s _ => state s, sum_add_distrib]
  congr 1
  · simp only [Fintype.sum_prod_type]; rfl
  · have hc : ∀ (k : Fin 3) (e : E), ∑ u : Fin (n + 1),
        (if Conv l e u then q (k, e) * ((if k = 0 then lossV wV harm φ else 0) - lossA wA pen φ) / ((n : ℝ) + 1) else 0) =
          eff l e * (q (k, e) * ((if k = 0 then lossV wV harm φ else 0) - lossA wA pen φ)) := fun k e => count l e _
    simp only [Fintype.sum_prod_type, hc]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum]
    congr 1
    have h3 : ∀ k : Fin 3, q (k, e) * ((if k = 0 then lossV wV harm φ else 0) - lossA wA pen φ) =
        (if k = 0 then q (k, e) * lossV wV harm φ else 0) - q (k, e) * lossA wA pen φ := fun k => by split_ifs <;> ring
    simp only [h3, sum_sub_distrib, ← sum_mul, sum_ite_eq', mem_univ, ite_true, net, pG, pR]
    ring

omit [Fintype E] [DecidableEq E] [Nonempty E] in
theorem same_chances {r r' : E → Fin (n + 2)} (h : ∀ m : E × Fin (n + 2), (r m.1 = m.2 ∧ m.2 ≠ 0) ↔ (r' m.1 = m.2 ∧ m.2 ≠ 0)) : r = r' := by
  funext e
  by_cases h0 : r e = 0
  · by_contra hne
    have h1 : r' e ≠ 0 := fun h' => hne (h0.trans h'.symm)
    exact h1 ((((h (e, r' e)).2 ⟨rfl, h1⟩).1).symm.trans h0)
  · exact (((h (e, r e)).1 ⟨rfl, h0⟩).1).symm

theorem provisions : ProvisionsComplete (con n q hq wA pen wV harm) := by
  rintro ⟨r, F⟩ - ⟨r', F'⟩ - h
  have h1 : r = r' := same_chances fun m => h.inForce_eq m
  have h2 : F = F' := by
    ext e
    have := h.free_eq (0 : Fin 4) e
    simpa using this
  rw [h1, h2]

theorem lift_iff {l l' : Rule E n} {e : E} :
    ExactLift (con n q hq wA pen wV harm) l (0 : Fin 4) e l' ↔ l' = (l.1, insert e l.2) := by
  constructor
  · intro h
    have h1 : l'.1 = l.1 := same_chances fun m => h.inForce_eq m
    have h2 : l'.2 = insert e l.2 := by
      ext y
      rw [mem_insert]
      by_cases hy : y = e
      · subst hy; simpa using h.frees rfl
      · have := h.free_else (0 : Fin 4) y fun hc => hy hc.2
        simpa [hy] using this
    exact Prod.ext h1 h2
  · rintro rfl
    refine ⟨fun _ => mem_insert_self _ _, fun c y hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
    refine forall_congr' fun hc => ?_
    rw [mem_insert]
    exact or_iff_right fun hy => hn ⟨hc, hy⟩

omit [Fintype E] [Nonempty E] in
theorem eff_lift (l : Rule E n) (e e' : E) : eff (l.1, insert e l.2) e' = if e' = e then 0 else eff l e' := by
  unfold eff
  by_cases h : e' = e <;> simp [h]

omit [Fintype E] [Nonempty E] in
theorem conv_lift {l : Rule E n} {e e' : E} {u : Fin (n + 1)} (h : Conv (l.1, insert e l.2) e' u) : Conv l e' u :=
  ⟨fun hc => h.1 (mem_insert_of_mem hc), h.2⟩

theorem freedom_iff (hpen : 0 ≤ pen) {compt : Fin 3 × E × Fin (n + 1) → Fin 4 → Prop} (l : Rule E n) :
    FreedomTest (con n q hq wA pen wV harm) compt l ↔ ∀ e, e ∉ l.2 → (l.1 e) ≠ 0 ∧ 0 < net q wA pen wV harm id e := by
  have hj : ∀ e, judged (con n q hq wA pen wV harm) compt l (l.1, insert e l.2) (0 : Fin 4) =
      (con n q hq wA pen wV harm).welfare (l.1, insert e l.2) := fun e => by
    funext s c
    unfold judged
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      refine max_eq_left ?_
      show lev wA pen wV harm l s 0 ≤ lev wA pen wV harm (l.1, insert e l.2) s 0
      simp only [lev, ite_true]
      by_cases h1 : Conv (l.1, insert e l.2) s.2.1 s.2.2
      · simp [h1, conv_lift h1]
      · simp only [h1, ite_false]; split_ifs <;> linarith
    · rfl
  have diff : ∀ T e, e ∉ l.2 → ((con n q hq wA pen wV harm).value T id (l.1, insert e l.2) < (con n q hq wA pen wV harm).value T id l ↔
      0 < eff l e * net q wA pen wV harm id e) := fun T e he => by
    rw [value_eq, value_eq, add_lt_add_iff_left, ← add_sum_erase _ _ (mem_univ e), ← add_sum_erase _ _ (mem_univ e)]
    have hs : ∑ x ∈ univ.erase e, eff (l.1, insert e l.2) x * net q wA pen wV harm id x =
        ∑ x ∈ univ.erase e, eff l x * net q wA pen wV harm id x :=
      sum_congr rfl fun x hx => by rw [eff_lift, ite_eq_right (ne_of_mem_erase hx)]
    rw [hs, eff_lift, ite_eq_left rfl, zero_mul, zero_add]
    constructor <;> intro h <;> linarith
  have pos : ∀ e, e ∉ l.2 → (0 < eff l e * net q wA pen wV harm id e ↔ (l.1 e) ≠ 0 ∧ 0 < net q wA pen wV harm id e) := fun e he => by
    have he' : eff l e = ((l.1 e).val : ℝ) / (n + 1) := ite_eq_right he
    rw [he']
    by_cases h0 : l.1 e = 0
    · simp [h0]
    · have h1 : 0 < ((l.1 e).val : ℝ) / (n + 1) := by
        have : 0 < (l.1 e).val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
        positivity
      rw [mul_pos_iff_of_pos_left h1]
      exact (and_iff_right h0).symm
  constructor
  · intro h e he
    have h1 := h (0 : Fin 4) e (fun hc => he (hc rfl)) (l.1, insert e l.2) (Set.mem_univ _) (lift_iff.2 rfl)
    rw [hj e] at h1
    obtain ⟨T, hT⟩ := h1.exists
    exact (pos e he).1 ((diff T e he).1 hT)
  · intro h b e hx l' _ hl'
    have hb : b = 0 := by
      by_contra hb; exact hx fun h0 => absurd h0 hb
    subst hb
    have he : e ∉ l.2 := fun hc => hx fun _ => hc
    obtain rfl := lift_iff.1 hl'
    rw [hj e]
    exact Filter.Eventually.of_forall fun T => (diff T e he).2 ((pos e he).2 (h e he))

omit [Fintype E] [DecidableEq E] [Nonempty E] in

theorem net_id_pos_iff (hq : ∀ s, 0 < q s) (hh : 0 < harm) (e : E) :
    0 < net q wA pen wV harm id e ↔ (1 / 2 * pen) / harm < pG q e / pR q e := by
  have hR : 0 < pR q e := sum_pos (fun k _ => hq _) univ_nonempty
  rw [div_lt_div_iff₀ hh hR]
  simp only [net, lossV, lossA, id]
  constructor <;> intro h <;> linarith

theorem freedom_lot_iff (hpen : 0 ≤ pen) {compt : Fin 3 × E × Fin (n + 1) → Fin 4 → Prop} {l l' : Rule E n} (hF : l.2 = l'.2)
    (h : ∀ e, l.1 e = 0 ↔ l'.1 e = 0) :
    FreedomTest (con n q hq wA pen wV harm) compt l ↔ FreedomTest (con n q hq wA pen wV harm) compt l' := by
  rw [freedom_iff hpen, freedom_iff hpen, hF]
  exact forall₂_congr fun e _ => and_congr_left' (not_congr (h e))

omit [Fintype E] [DecidableEq E] [Nonempty E] in
theorem lossV_nonneg (hh : 0 ≤ harm) {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ lossV wV harm φ :=
  sub_nonneg.2 (hφ.1 (by linarith))

theorem superior_iff (l l' : Rule E n) : (con n q hq wA pen wV harm).Superior l l' ↔
    (∀ φ, Chooser φ → ∑ e, eff l' e * net q wA pen wV harm φ e ≤ ∑ e, eff l e * net q wA pen wV harm φ e) ∧
      ∃ φ, Chooser φ ∧ ∑ e, eff l' e * net q wA pen wV harm φ e < ∑ e, eff l e * net q wA pen wV harm φ e := by
  unfold Contract.Superior Contract.Prefers
  simp only [value_eq, add_le_add_iff_left, add_lt_add_iff_left, Filter.eventually_const]

theorem shift_sup (hh : 0 < harm) {l l' : Rule E n} (same : ∑ e, eff l e * pR q e = ∑ e, eff l' e * pR q e)
    (more : ∑ e, eff l' e * pG q e < ∑ e, eff l e * pG q e) : (con n q hq wA pen wV harm).Superior l l' := by
  have g : ∀ (x : Rule E n) (φ : ℝ → ℝ), ∑ e, eff x e * net q wA pen wV harm φ e =
      lossV wV harm φ * ∑ e, eff x e * pG q e - lossA wA pen φ * ∑ e, eff x e * pR q e := fun x φ => by
    simp only [net, mul_sub, sum_sub_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun e _ => by ring
  rw [superior_iff]
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [g, g, same]
    linarith [mul_le_mul_of_nonneg_left more.le (lossV_nonneg (wV := wV) hh.le hφ)]
  · rw [g, g, same]
    have h1 : lossV wV harm id = harm := by simp [lossV]
    rw [h1]
    linarith [mul_lt_mul_of_pos_left more hh]

theorem stronger_first (hh : 0 < harm) {l : Rule E n} {e e' : E} {i j : ℕ} (hj : 0 < j) (he : e ∉ l.2) (hi : i ≤ (l.1 e).val)
    (spare : (if e' ∈ l.2 then 0 else (l.1 e').val) + j ≤ n + 1) (cases : (i : ℝ) * pR q e = j * pR q e')
    (stronger : pG q e / pR q e < pG q e' / pR q e') : ¬ (con n q hq wA pen wV harm).Justified l := by
  have hR : ∀ x, 0 < pR q x := fun x => sum_pos (fun k _ => hq _) univ_nonempty
  have hne : e' ≠ e := fun h => by subst h; exact lt_irrefl _ stronger
  intro hJ

  let r : E → Fin (n + 2) := fun x => if x = e then ⟨(l.1 e).val - i, by have := (l.1 e).isLt; omega⟩
    else if x = e' then ⟨(if e' ∈ l.2 then 0 else (l.1 e').val) + j, by omega⟩ else l.1 x
  let l' : Rule E n := (r, l.2.erase e')
  have e1 : eff l' e = eff l e - (i : ℝ) / (n + 1) := by
    have h1 : e ∉ l.2.erase e' := fun h => he (mem_of_mem_erase h)
    simp only [eff, l', h1, he, ite_false, r, ite_true]
    rw [Nat.cast_sub hi]; ring
  have e2 : eff l' e' = eff l e' + (j : ℝ) / (n + 1) := by
    have h1 : e' ∉ l.2.erase e' := notMem_erase _ _
    simp only [eff, l', h1, ite_false, r, hne, ite_true]
    split_ifs with h <;> push_cast <;> ring
  have e3 : ∀ x, x ≠ e → x ≠ e' → eff l' x = eff l x := fun x h1 h2 => by
    simp [eff, l', r, h1, h2]
  have total : ∀ p : E → ℝ, ∑ x, eff l' x * p x = ∑ x, eff l x * p x + (j * p e' - i * p e) / (n + 1) := fun p => by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    have h1 : ∀ x ∈ univ, x ∉ ({e, e'} : Finset E) → eff l' x * p x - eff l x * p x = 0 := fun x _ hx => by
      simp only [mem_insert, mem_singleton, not_or] at hx
      rw [e3 x hx.1 hx.2, sub_self]
    rw [← sum_subset (subset_univ _) h1, sum_pair hne.symm, e1, e2]; ring
  refine hJ.2 l' (Set.mem_univ _) (shift_sup hh ?_ ?_)
  · rw [total, cases, sub_self, zero_div, add_zero]
  · rw [total]
    refine lt_add_of_pos_right _ (div_pos ?_ (by positivity))
    rw [div_lt_div_iff₀ (hR e) (hR e')] at stronger
    have hjp : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : (i : ℝ) * pG q e * pR q e' < j * pG q e' * pR q e' := by
      have h2 := mul_lt_mul_of_pos_left stronger hjp
      have h3 : (i : ℝ) * pG q e * pR q e = (i * pR q e) * pG q e := by ring
      have h4 : (0 : ℝ) < pR q e := hR e
      refine lt_of_mul_lt_mul_right ?_ h4.le
      calc (i : ℝ) * pG q e * pR q e' * pR q e = (i * pR q e) * (pG q e * pR q e') := by ring
        _ = (j * pR q e') * (pG q e * pR q e') := by rw [cases]
        _ = pR q e' * (j * (pG q e * pR q e')) := by ring
        _ < pR q e' * (j * (pG q e' * pR q e)) := mul_lt_mul_of_pos_left h2 (hR e')
        _ = j * pG q e' * pR q e' * pR q e := by ring
    linarith [lt_of_mul_lt_mul_right h1 (hR e').le]

def q₃ : Fin 3 × Fin 3 → ℝ := fun s => ![![1 / 10, 1 / 4, 11 / 2000], ![1 / 40, 1 / 40, 1089 / 4000], ![1 / 40, 1 / 40, 1089 / 4000]] s.1 s.2

theorem q₃_pos (s : Fin 3 × Fin 3) : 0 < q₃ s := by
  obtain ⟨k, e⟩ := s
  fin_cases k <;> fin_cases e <;> norm_num [q₃]

abbrev C₃ (n : ℕ) : Contract (world4 (Fin 3)) := con n q₃ q₃_pos (-2) 2 0 3

theorem mostly_good (n : ℕ) (b : Fin 4) : ∑ s ∈ (C₃ n).states, (if lin4 b = s.1 then (C₃ n).prob s else 0) < 1 / 2 := by
  have h : ∀ k : Fin 3, ∑ s : Fin 3 × Fin 3 × Fin (n + 1), (if k = s.1 then q₃ (s.1, s.2.1) / ((n : ℝ) + 1) else 0) = ∑ e, q₃ (k, e) := fun k => by
    rw [Fintype.sum_prod_type]
    have : ∀ k' : Fin 3, ∑ s : Fin 3 × Fin (n + 1), (if k = k' then q₃ (k', s.1) / ((n : ℝ) + 1) else 0) = if k = k' then ∑ e, q₃ (k', e) else 0 := fun k' => by
      split_ifs with hk
      · rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun e _ => ?_
        show ∑ _y : Fin (n + 1), q₃ (k', e) / ((n : ℝ) + 1) = q₃ (k', e)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
      · simp
    simp only [this, sum_ite_eq, mem_univ, ite_true]
  refine (h (lin4 b)).trans_lt ?_
  generalize lin4 b = k
  fin_cases k <;> norm_num [q₃, Fin.sum_univ_three]

theorem net₃ (φ : ℝ → ℝ) : net q₃ (-2) 2 0 3 φ = ![(φ 0 - φ (-3)) / 10 - 3 / 40 * (φ (-2) - φ (-4)), (φ 0 - φ (-3)) / 4 - 3 / 20 * (φ (-2) - φ (-4)),
    11 / 2000 * (φ 0 - φ (-3)) - 11 / 40 * (φ (-2) - φ (-4))] := by
  funext e
  have h1 : (0 : ℝ) - 3 = -3 := by norm_num
  have h2 : (-2 : ℝ) - 2 = -4 := by norm_num
  fin_cases e <;> simp [net, lossV, lossA, pG, pR, q₃, Fin.sum_univ_three, h1, h2] <;> ring

def weakOnly (n : ℕ) : Rule (Fin 3) n := (![Fin.last _, 0, 0], ∅)

theorem weak_only_justified : (C₃ 0).Justified (weakOnly 0) := by
  refine ⟨Set.mem_univ _, fun l _ hs => ?_⟩
  obtain ⟨hle, φ, hφ, hlt⟩ := (superior_iff l (weakOnly 0)).1 hs
  have hid := hle id chooser_id
  have hmn := hle (fun x => min x (-3)) (chooser_min _)
  have hv : ∀ e, eff l e = 0 ∨ eff l e = 1 := fun e => by
    unfold eff
    split_ifs
    · exact Or.inl rfl
    · have := (l.1 e).isLt
      have h2 : (l.1 e).val = 0 ∨ (l.1 e).val = 1 := by omega
      rcases h2 with h2 | h2 <;> simp [h2]
  have w : eff (weakOnly 0) = ![1, 0, 0] := by
    funext e; fin_cases e <;> simp [eff, weakOnly]
  rw [w] at hid hmn hlt
  simp only [net₃, Fin.sum_univ_three, id] at hid hmn hlt
  norm_num [min_def] at hid hmn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val] at hid hmn hlt
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;> rw [h0, h1, h2] at hid hmn hlt <;>
    first | (exfalso; norm_num at hid; done) | (exfalso; norm_num at hmn; done) | (norm_num at hlt)

theorem weak_only_beaten : ¬ (C₃ 1).Justified (weakOnly 1) := by
  refine stronger_first (e := 0) (e' := 1) (i := 2) (j := 1) (by norm_num) one_pos (by simp [weakOnly]) (by simp [weakOnly]) (by simp [weakOnly]) ?_ ?_ <;>
    norm_num [pR, pG, q₃, Fin.sum_univ_three]

example {compt : Fin 3 × Fin 3 × Fin 2 → Fin 4 → Prop} :
    FreedomTest (C₃ 1) compt (![0, 1, 0], {0, 2}) ∧ ¬ FreedomTest (C₃ 1) compt (![0, 1, 1], {0}) := by
  constructor
  · refine (freedom_iff (by norm_num) _).2 fun e he => ?_
    fin_cases e
    · simp at he
    · rw [net₃]; refine ⟨by simp, ?_⟩; norm_num
    · simp at he
  · intro h
    have := ((freedom_iff (by norm_num) _).1 h 2 (by simp)).2
    rw [net₃] at this
    norm_num at this

end

end Lex.TrialLots
