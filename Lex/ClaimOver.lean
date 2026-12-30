import Lex.Torts

namespace Lex.ClaimOver

variable {X : Type*} {u : ℝ → ℝ} {c H ρ : X → ℝ} {r : ℝ}

def gainAll (u : ℝ → ℝ) (c H : X → ℝ) (s : ℝ) (x : X) : ℝ := u s - s * (c x + H x)

def gainOwn (u : ℝ → ℝ) (c H ρ : X → ℝ) (r s : ℝ) (x : X) : ℝ := u s - s * (c x + H x - ρ x + r)

def gainProducer (ρ : X → ℝ) (r s : ℝ) (x : X) : ℝ := s * (r - ρ x)

theorem both (s : ℝ) (x : X) : gainOwn u c H ρ r s x + gainProducer ρ r s x = gainAll u c H s x := by
  unfold gainOwn gainProducer gainAll; ring

theorem payoff_iff : (∀ s, 0 ≤ s → ∀ x, gainOwn u c H ρ r s x = gainAll u c H s x) ↔ ∀ x, ρ x = r := by
  constructor
  · intro h x
    have := h 1 zero_le_one x
    unfold gainOwn gainAll at this; linarith
  · intro h s _ x
    unfold gainOwn gainAll; rw [h x]; ring

theorem same_choices (h : ∀ x, ρ x = r) {s : ℝ} {x : X} : (∀ s', 0 ≤ s' → ∀ x', gainOwn u c H ρ r s' x' ≤ gainOwn u c H ρ r s x) ↔
    ∀ s', 0 ≤ s' → ∀ x', gainAll u c H s' x' ≤ gainAll u c H s x := by
  have e : ∀ s x, gainOwn u c H ρ r s x = gainAll u c H s x := fun s x => by unfold gainOwn gainAll; rw [h x]; ring
  simp only [e]

theorem care_iff {k s : ℝ} (h : ∀ x, ρ x = k) (hs : 0 < s) {x : X} : (∀ x', gainOwn u c H ρ r s x' ≤ gainOwn u c H ρ r s x) ↔ ∀ x', c x + H x ≤ c x' + H x' := by
  refine forall_congr' fun x' => ?_
  unfold gainOwn; rw [h x, h x']
  constructor
  · intro h1
    have : s * (c x + H x) ≤ s * (c x' + H x') := by linarith
    exact le_of_mul_le_mul_left this hs
  · intro h1
    have := mul_le_mul_of_nonneg_left h1 hs.le
    linarith

theorem too_much_use {x : X} (h : r < ρ x) {s₀ s₁ : ℝ} (h₀ : 0 ≤ s₀) (h₁ : 0 ≤ s₁) (own : ∀ s, 0 ≤ s → gainOwn u c H ρ r s x ≤ gainOwn u c H ρ r s₀ x)
    (all : ∀ s, 0 ≤ s → gainAll u c H s x ≤ gainAll u c H s₁ x) : s₁ ≤ s₀ :=
  Torts.activity_excess (S := Set.Ici 0) (a := c x + H x - ρ x + r) (b := c x + H x) (by linarith) h₀ h₁ (fun s hs => own s hs) fun s hs => all s hs

namespace Example

theorem use_lost : gainOwn (fun s : ℝ => 4 * s) (fun _ : Unit => 1) (fun _ => 5) (fun _ => 4) 0 1 () = 2 ∧ gainAll (fun s : ℝ => 4 * s) (fun _ : Unit => 1) (fun _ => 5) 1 () = -2 ∧
    gainOwn (fun s : ℝ => 4 * s) (fun _ : Unit => 1) (fun _ => 5) (fun _ => 4) 4 1 () = -2 := by
  unfold gainOwn gainAll; norm_num

theorem care_lost (r : ℝ) : let c : Bool → ℝ := fun x => if x then 4 else 0; let H : Bool → ℝ := fun x => if x then 4 else 10
    c true + H true < c false + H false ∧ gainOwn (fun s : ℝ => 20 * s) c H (fun x => H x / 2) r 1 true < gainOwn (fun s : ℝ => 20 * s) c H (fun x => H x / 2) r 1 false := by
  unfold gainOwn; constructor <;> norm_num

end Example

end Lex.ClaimOver
