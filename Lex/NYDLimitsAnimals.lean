import Lex.AnimalsII

namespace Lex.NYDLimitsAnimals

open Lex.AnimalsII

def ContractBans (a b c L e : ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → permV a b c e φ ≤ banV a b c L φ) ∧
    ∃ φ : ℝ → ℝ, Chooser φ ∧ permV a b c e φ < banV a b c L φ

def Split (a b c L e : ℝ) : Prop :=
  (∃ φ : ℝ → ℝ, Chooser φ ∧ banV a b c L φ < permV a b c e φ) ∧
    ∃ φ : ℝ → ℝ, Chooser φ ∧ permV a b c e φ < banV a b c L φ

def Step2Bans (a b c L e : ℝ) : Prop := permV a b c e id < banV a b c L id

def OrderBans (a b c L e : ℝ) : Prop := ContractBans a b c L e ∨ (Split a b c L e ∧ Step2Bans a b c L e)

theorem linear_iff {a b c L e : ℝ} : permV a b c e id < banV a b c L id ↔ a * L < b * e := by
  simp only [permV, banV, id]; constructor <;> intro h <;> linarith

theorem cautious_bans {a b c L e : ℝ} (hb : 0 < b) (hL : 0 ≤ L) (hLe : L < e) :
    permV a b c e (fun x => min x (c - L)) < banV a b c L (fun x => min x (c - L)) := by
  simp only [permV, banV]
  have e1 : min c (c - L) = c - L := min_eq_right (by linarith)
  have e2 : min (c - e) (c - L) = c - e := min_eq_left (by linarith)
  have e3 : min (c - L) (c - L) = c - L := min_self _
  rw [e1, e2, e3]
  nlinarith

theorem contract_bans_iff {a b c L e : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (he : 0 < e) :
    ContractBans a b c L e ↔ (L ≤ e ∧ a * L ≤ b * e) ∧ (a * L < b * e ∨ L < e) := by
  constructor
  · rintro ⟨hall, φ, hφ, hlt⟩
    have h := (ban_iff ha hb hL he (c := c)).1 hall
    refine ⟨h, ?_⟩
    by_contra hn
    push Not at hn
    have hLe : L = e := le_antisymm h.1 hn.2
    have hw : a * L = b * e := le_antisymm h.2 hn.1
    rw [← hLe] at hlt hw
    have hab : a = b := by
      have : (a - b) * L = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · linarith
    rw [hab] at hlt
    simp only [permV, banV] at hlt
    linarith
  · rintro ⟨h, hs⟩
    refine ⟨(ban_iff ha hb hL he (c := c)).2 h, ?_⟩
    rcases hs with hs | hs
    · exact ⟨id, chooser_id, linear_iff.2 hs⟩
    · exact ⟨_, chooser_min _, cautious_bans hb hL.le hs⟩

theorem order_bans_iff {a b c L e : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (he : 0 < e) :
    OrderBans a b c L e ↔ a * L < b * e ∨ (a * L = b * e ∧ L < e) := by
  constructor
  · rintro (hc | ⟨_, h2⟩)
    · obtain ⟨⟨_, hw⟩, hs⟩ := (contract_bans_iff ha hb hL he).1 hc
      rcases hs with hs | hs
      · exact Or.inl hs
      · rcases lt_or_eq_of_le hw with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hs⟩
    · exact Or.inl (linear_iff.1 h2)
  · rintro (h | ⟨h, hLe⟩)
    · rcases le_or_gt L e with hLe | heL
      · exact Or.inl ((contract_bans_iff ha hb hL he).2 ⟨⟨hLe, h.le⟩, Or.inl h⟩)
      ·
        have hsplit := (split_iff ha hb hL he (c := c)).2 (Or.inl ⟨heL, h⟩)
        have hnp := hsplit.1
        have hnb := hsplit.2
        push Not at hnp hnb
        obtain ⟨φ1, hφ1, h1⟩ := hnp
        obtain ⟨φ2, hφ2, h2⟩ := hnb
        exact Or.inr ⟨⟨⟨φ2, hφ2, h2⟩, φ1, hφ1, h1⟩, linear_iff.2 h⟩
    · exact Or.inl ((contract_bans_iff ha hb hL he).2 ⟨⟨hLe.le, h.le⟩, Or.inr hLe⟩)

theorem order_bans_iff_alpha {Nh Na α c L e : ℝ} (hNh : 0 < Nh) (hNa : 0 < Na) (hα : 0 < α) (hL : 0 < L)
    (he : 0 < e) :
    OrderBans Nh (α * Na) c L e ↔ Nh * L < α * Na * e ∨ (Nh * L = α * Na * e ∧ L < e) :=
  order_bans_iff hNh (mul_pos hα hNa) hL he

theorem idle_inside_carveout {W : World} {C : Contract W} {totalBan : C.Law → Prop} (h : AWMV C totalBan)
    {l : C.Law} : C.JustifiedWithin {l | ¬ totalBan l} l ↔ C.Justified l ∧ ¬ totalBan l :=
  limit_b_idle_veiled h

end Lex.NYDLimitsAnimals
