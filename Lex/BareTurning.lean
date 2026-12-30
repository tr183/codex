import Lex.BareLifeBans

namespace Lex.BareTurning

open Finset Filter Contract BareAnyTwo
open BareLifeBans (massOf massOf_nonneg ban_iff)

variable {W : World} {C : Contract W}

section Animals

variable {lP lN : C.Law} {G : Finset W.Being} {animal payer : C.State → W.Being → Prop} {d k m : ℝ}

open Classical in
theorem net_two (hd : ∀ s b, animal s b → C.welfare lP s b = C.welfare lN s b + d)
    (hk : ∀ s b, payer s b → C.welfare lP s b = C.welfare lN s b - k) (hdis : ∀ s b, animal s b → ¬ payer s b)
    (ho : ∀ s b, ¬ animal s b → ¬ payer s b → C.welfare lP s b = C.welfare lN s b) :
    net C G (C.welfare lP) (C.welfare lN) = massOf C G animal * d - massOf C G payer * k := by
  unfold net BareLifeBans.massOf
  rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : animal s b
  · rw [ite_eq_left ha, ite_eq_right (hdis s b ha), hd s b ha]; ring
  · by_cases hp : payer s b
    · rw [ite_eq_right ha, ite_eq_left hp, hk s b hp]; ring
    · rw [ite_eq_right ha, ite_eq_right hp, ho s b ha hp]; ring

theorem animals_iff (hd0 : 0 ≤ d) (hk0 : 0 ≤ k) (hG : ∀ s b, animal s b ∨ payer s b → b ∈ G)
    (hd : ∀ s b, animal s b → C.welfare lP s b = C.welfare lN s b + d ∧ C.welfare lP s b ≤ m)
    (hk : ∀ s b, payer s b → C.welfare lP s b = C.welfare lN s b - k ∧ m ≤ C.welfare lP s b)
    (hdis : ∀ s b, animal s b → ¬ payer s b)
    (ho : ∀ s b, ¬ animal s b → ¬ payer s b → C.welfare lP s b = C.welfare lN s b) :
    C.Prefers lP lN ↔ massOf C G payer * k ≤ massOf C G animal * d := by
  have hout : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lN s b := fun s b hb =>
    ho s b (fun h => hb (hG s b (Or.inl h))) fun h => hb (hG s b (Or.inr h))
  have hb : Borne (C := C) (C.welfare lP) (C.welfare lN) := by
    intro s b s' b' h1 h2
    have ha : animal s b := by
      by_contra hn
      by_cases hp : payer s b
      · linarith [(hk s b hp).1]
      · exact absurd (ho s b hn hp) h1.ne'
    have hp : payer s' b' := by
      by_contra hn
      by_cases ha' : animal s' b'
      · linarith [(hd s' b' ha').1]
      · exact absurd (ho s' b' ha' hn) h2.ne
    have e1 := hd s b ha
    have e2 := hk s' b' hp
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  rw [prefers_iff_net hout hb, net_two (fun s b h => (hd s b h).1) (fun s b h => (hk s b h).1) hdis ho, sub_nonneg]

theorem animals_fail (hG : ∀ s b, animal s b ∨ payer s b → b ∈ G)
    (hd : ∀ s b, animal s b → C.welfare lP s b = C.welfare lN s b + d)
    (hk : ∀ s b, payer s b → C.welfare lP s b = C.welfare lN s b - k) (hdis : ∀ s b, animal s b → ¬ payer s b)
    (ho : ∀ s b, ¬ animal s b → ¬ payer s b → C.welfare lP s b = C.welfare lN s b)
    (hlt : massOf C G animal * d < massOf C G payer * k) : ¬ C.Superior lP lN :=
  not_superior_of_net_neg (S := G) (fun s b hb =>
    ho s b (fun h => hb (hG s b (Or.inl h))) fun h => hb (hG s b (Or.inr h))) (by rw [net_two hd hk hdis ho]; linarith)

end Animals

section Trait

variable {lT lN : C.Law} {G : Finset W.Being} {burdened saved : C.State → W.Being → Prop} {c H z : ℝ}

theorem blind_iff (hc : 0 ≤ c) (hH : 0 ≤ H) (hG : ∀ s b, burdened s b ∨ saved s b → b ∈ G)
    (hb : ∀ s b, burdened s b → C.welfare lN s b = z ∧ C.welfare lT s b = z - c)
    (hs : ∀ s b, saved s b → C.welfare lN s b = z - H ∧ C.welfare lT s b = z)
    (ho : ∀ s b, ¬ burdened s b → ¬ saved s b → C.welfare lN s b = C.welfare lT s b) :
    C.Prefers lN lT ↔ massOf C G saved * H ≤ massOf C G burdened * c ∧ (0 < massOf C G saved → H ≤ c) :=
  ban_iff hc hH hG hb hs ho

theorem aimed_iff (hc : 0 ≤ c) (hH : 0 ≤ H) (hG : ∀ s b, burdened s b ∨ saved s b → b ∈ G)
    (hb : ∀ s b, burdened s b → C.welfare lN s b = z ∧ C.welfare lT s b = z - c)
    (hs : ∀ s b, saved s b → C.welfare lN s b = z - H ∧ C.welfare lT s b = z)
    (ho : ∀ s b, ¬ burdened s b → ¬ saved s b → C.welfare lN s b = C.welfare lT s b) :
    C.Prefers lT lN ↔ massOf C G burdened * c ≤ massOf C G saved * H ∧ (0 < massOf C G burdened → c ≤ H) :=
  ban_iff hH hc (fun s b h => hG s b h.symm) (fun s b h => (hs s b h).symm) (fun s b h => (hb s b h).symm)
    fun s b h1 h2 => (ho s b h2 h1).symm

end Trait

theorem no_abuse {lR lE : C.Law} {G : Finset W.Being} {spared : C.State → W.Being → Prop} {z D : ℝ} (hD : 0 < D)
    (hG : ∀ s b, spared s b → b ∈ G) (hs : ∀ s b, spared s b → C.welfare lR s b = z - D ∧ C.welfare lE s b = z)
    (ho : ∀ s b, ¬ spared s b → C.welfare lR s b = C.welfare lE s b) (hK : 0 < massOf C G spared) :
    ¬ C.Prefers lR lE := by
  intro h
  have := ((ban_iff (victim := fun _ _ => False) (h := 0) le_rfl hD.le (fun s b x => hG s b (x.resolve_left id))
    (fun _ _ x => x.elim) hs (fun s b _ => ho s b)).1 h).2 hK
  linarith

open Classical in

theorem exchange_net (l : C.Law) {b b' : W.Being} (hne : b ≠ b') :
    net C {b, b'} (C.welfare l) (fun s c => C.welfare l s (Equiv.swap b b' c)) =
      (C.chance b - C.chance b') * (C.expWelfare l b - C.expWelfare l b') := by
  unfold net Contract.expWelfare
  rw [Finset.sum_product, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_pair hne]
  dsimp only
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

section Numbers

open SmallTable

def farm (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 3 then (if l then 2 else 0) else if b = 0 then (if l then 9 else 10) else 5

example : (mk farm).Prefers true false := by
  classical
  refine (animals_iff (C := mk farm) (lP := true) (lN := false) (G := ({0, 3} : Finset (Fin 5)))
    (animal := fun _ b => b = (3 : Fin 5)) (payer := fun _ b => b = (0 : Fin 5)) (d := 2) (k := 1) (m := 5)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_).2 ?_
  · rintro s b (rfl | rfl)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Finset.mem_insert_self _ _
  · rintro s b rfl
    show farm true s 3 = farm false s 3 + 2 ∧ farm true s 3 ≤ 5
    norm_num [farm]
  · rintro s b rfl
    show farm true s 0 = farm false s 0 - 1 ∧ 5 ≤ farm true s 0
    norm_num [farm]
  · rintro s b rfl h
    exact absurd h (by decide)
  · intro s b h1 h2
    have h1 : ¬ b = (3 : Fin 5) := h1
    have h2 : ¬ b = (0 : Fin 5) := h2
    show farm true s b = farm false s b
    simp [farm, h1, h2]
  · have m : ∀ c : Fin 5, c = 0 ∨ c = 3 →
        massOf (mk farm) ({0, 3} : Finset (Fin 5)) (fun _ b => b = c) = 3 := by
      intro c hc
      have e : massOf (mk farm) ({0, 3} : Finset (Fin 5)) (fun _ b => b = c) =
          ∑ s : Fin 3, ∑ b ∈ ({0, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (if b = c then 1 else 0) := by
        unfold BareLifeBans.massOf
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by congr 1; congr
      rw [e]
      rcases hc with rfl | rfl <;> simp
    rw [m 0 (Or.inl rfl), m 3 (Or.inr rfl)]
    norm_num

end Numbers

end Lex.BareTurning
