import Lex.BareLifeBans
import Lex.CriminalGeneral
import Lex.RetreatRegion
import Lex.Defence
import Lex.Suffering
import Lex.HumanRights
import Lex.Family
import Lex.RescueRefusal
import Lex.AlikeSwap

namespace Lex.BareRescue

open Finset Filter Contract
open BareLosses (Pays lost superior_of_losses)
open BareLifeBans (massOf ban_iff)

variable {W : World} {C : Contract W}

theorem easyRescue_pays {lN lD : C.Law} {x y : W.Being} (h : CriminalGeneral.EasyRescue C lN lD x y) (s : C.State) :
    (C.welfare lN s x ≤ C.welfare lD s x ∧ C.welfare lN s y ≤ C.welfare lD s y) ∨
      Pays C lD lN s x y ∨ Pays C lD lN s y x := by
  have key : ∀ r v, C.chance r = C.chance v → CriminalGeneral.RescueAt C lN lD s r v → Pays C lD lN s r v := by
    rintro r v hc ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [hc]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos v).le
    rcases min_choice (C.welfare lD s v) (C.welfare lN s r) with e | e <;> rw [e] <;> linarith
  rcases h.each s with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl (key x y h.chance_eq h1))
  · exact Or.inr (Or.inr (key y x h.chance_eq.symm h1))

theorem lastResort_pays {lN lR : C.Law} {captured : C.State → Prop} {u v : C.State → W.Being}
    (h : Defence.LastResort C lN lR captured u v) (s : C.State) :
    (C.welfare lN s (u s) ≤ C.welfare lR s (u s) ∧ C.welfare lN s (v s) ≤ C.welfare lR s (v s)) ∨
      Pays C lR lN s (u s) (v s) ∨ Pays C lR lN s (v s) (u s) := by
  by_cases hc : captured s
  · obtain ⟨h1, h2, h3⟩ := h.inside s hc
    refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
    rw [h.alike s]
    refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos _).le
    rcases min_choice (C.welfare lR s (v s)) (C.welfare lN s (u s)) with e | e <;> rw [e] <;> linarith
  · exact Or.inl ⟨(h.outside s _ hc).ge, (h.outside s _ hc).ge⟩

section Retreat

open Classical

variable {lS lR : C.Law} {G : Finset W.Being} {A D : C.State → W.Being → Prop} {c f w : ℝ}

theorem retreat_iff (hf : 0 ≤ f) (hc : 0 ≤ c) (hG : ∀ s b, A s b ∨ D s b → b ∈ G)
    (hA : ∀ s b, A s b → C.welfare lR s b = w ∧ C.welfare lS s b = w - f)
    (hD : ∀ s b, D s b → C.welfare lR s b = w - c ∧ C.welfare lS s b = w)
    (ho : ∀ s b, ¬ A s b → ¬ D s b → C.welfare lR s b = C.welfare lS s b) :
    C.Prefers lR lS ↔ massOf C G D * c ≤ massOf C G A * f ∧ (0 < massOf C G D → c ≤ f) :=
  ban_iff hf hc hG hA hD ho

theorem stand_iff (hf : 0 ≤ f) (hc : 0 ≤ c) (hG : ∀ s b, A s b ∨ D s b → b ∈ G)
    (hA : ∀ s b, A s b → C.welfare lR s b = w ∧ C.welfare lS s b = w - f)
    (hD : ∀ s b, D s b → C.welfare lR s b = w - c ∧ C.welfare lS s b = w)
    (ho : ∀ s b, ¬ A s b → ¬ D s b → C.welfare lR s b = C.welfare lS s b) :
    C.Prefers lS lR ↔ massOf C G A * f ≤ massOf C G D * c ∧ (0 < massOf C G A → f ≤ c) :=
  ban_iff hc hf (fun s b h => hG s b h.symm) (fun s b h => (hD s b h).symm) (fun s b h => (hA s b h).symm)
    fun s b h1 h2 => (ho s b h2 h1).symm

theorem retreat_split (hf : 0 ≤ f) (hc : 0 ≤ c) (hG : ∀ s b, A s b ∨ D s b → b ∈ G)
    (hA : ∀ s b, A s b → C.welfare lR s b = w ∧ C.welfare lS s b = w - f)
    (hD : ∀ s b, D s b → C.welfare lR s b = w - c ∧ C.welfare lS s b = w)
    (ho : ∀ s b, ¬ A s b → ¬ D s b → C.welfare lR s b = C.welfare lS s b)
    (h1 : c < f) (h2 : massOf C G A * f < massOf C G D * c) (h3 : 0 < massOf C G A) :
    ¬ C.Prefers lR lS ∧ ¬ C.Prefers lS lR :=
  ⟨fun h => absurd ((retreat_iff hf hc hG hA hD ho).1 h).1 (not_le.2 h2),
    fun h => absurd (((stand_iff hf hc hG hA hD ho).1 h).2 h3) (not_le.2 h1)⟩

end Retreat

open Classical in

theorem refuge_iff {l l' : C.Law} {b : W.Being} : (∃ H, HumanRights.Refuge C l l' b H) ↔
    (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∀ᶠ T in atTop,
      ∑ c ∈ (W.upto T).erase b, C.chance c * (C.expWelfare l c - C.expWelfare l' c) ≤
        C.chance b * (C.expWelfare l' b - C.expWelfare l b) :=
  ⟨fun ⟨_, h⟩ => ⟨h.sov, h.bounded.mono fun _ hT => hT.trans (mul_le_mul_of_nonneg_left h.escapes (C.chance_pos b).le)⟩,
    fun ⟨h1, h2⟩ => ⟨_, h1, le_rfl, h2⟩⟩

theorem protects_of_losses {l : C.Law} (hj : C.Justified l)
    (H : ∀ s b, ∀ l' ∈ C.feasible, C.suffering l' s b < C.suffering l s b → ¬ C.consents l s b →
      C.expWelfare l b < C.expWelfare l' b →
      (∀ b', Contract.expSuffering C l b' < Contract.expSuffering C l' b' →
        Contract.expSuffering C l' b' < Contract.expSuffering C l b) →
      (∀ᶠ T in atTop, ∀ k, lost C l l' T k ≤ lost C l' l T k) ∧ ∃ k, ∀ᶠ T in atTop, lost C l l' T k < lost C l' l T k) :
    Contract.ProtectsExAnte C l := by
  intro s b l' hl' hlt
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := hn
  obtain ⟨h4, k, h5⟩ := H s b l' hl' hlt h1 h2 h3
  exact hj.2 l' hl' (superior_of_losses h4 h5)

theorem divorce_rejected [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} (h : Family.DivorceRules C x y lM lU)
    (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lM lU) : ∃ l ∈ C.feasible, C.ParetoBetter l lM := by
  obtain ⟨l, hl, hout, htot, hge⟩ := Contract.sharesGain_iff.1 hS
  obtain ⟨s, -, hs⟩ := h.holdout
  have pair : ∀ (k : C.Law) s, Contract.total C {x, y} k s = C.welfare k s x + C.welfare k s y := fun k s => by
    unfold Contract.total; exact Finset.sum_pair hxy
  refine ⟨l, hl, fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ ({x, y} : Finset W.Being)
    · exact hge s b hb
    · rw [hout s b hb]
      exact h.rest s b (fun e => hb (by simp [e])) fun e => hb (by simp [e])
  · have h1 := htot s
    rw [pair, pair] at h1
    rcases lt_or_ge (C.welfare lM s x) (C.welfare l s x) with h2 | h2
    · exact ⟨s, x, h2⟩
    · exact ⟨s, y, by linarith⟩

theorem binds_of_share {t π g ℓ b ℓp δ a : ℝ} (ht : t ≤ π) (hg : 0 ≤ g) (hℓ : 0 ≤ ℓ) (h : π * g ≤ (1 - π) * ℓ)
    (hb : 0 ≤ b) (hp : 0 ≤ ℓp) (hδ : 0 ≤ δ) (ha : 0 ≤ a) : RescueRefusal.net t g ℓ b ℓp δ a ≤ 0 := by
  unfold RescueRefusal.net
  have h1 := mul_le_mul_of_nonneg_right ht hg
  have h2 := mul_le_mul_of_nonneg_right ht hℓ
  nlinarith [mul_nonneg hb hp, mul_nonneg hδ (by linarith : (0 : ℝ) ≤ 1 + b)]

theorem no_pick {act : C.Law ≃ C.Law} {S : Set C.Law} (hS : act '' S = S) (f : Set C.Law → C.Law)
    (hf : f (act '' S) = act (f S)) : act (f S) = f S := by rw [← hf, hS]

theorem same_chance {act : C.Law ≃ C.Law} {S : Set C.Law} (hS : act '' S = S) (μ : Set C.Law → C.Law → ℝ)
    (hμ : ∀ l, μ (act '' S) (act l) = μ S l) (l : C.Law) : μ S (act l) = μ S l := by rw [← hμ l, hS]

section Numbers

open SmallTable

def flee (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l then 5 else 1) else if s = 0 ∧ b = 3 then (if l then 4 else 5) else 5

example : (mk flee).Prefers true false := by
  classical
  refine (retreat_iff (C := mk flee) (lS := false) (lR := true) (G := ({2, 3} : Finset (Fin 5)))
    (A := fun s b => s = (0 : Fin 3) ∧ b = (2 : Fin 5)) (D := fun s b => s = (0 : Fin 3) ∧ b = (3 : Fin 5))
    (c := 1) (f := 4) (w := 5) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_).2 ⟨?_, fun _ => by norm_num⟩
  · rintro s b (⟨-, rfl⟩ | ⟨-, rfl⟩)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rintro s b ⟨rfl, rfl⟩
    show flee true 0 2 = 5 ∧ flee false 0 2 = 5 - 4
    norm_num [flee]
  · rintro s b ⟨rfl, rfl⟩
    show flee true 0 3 = 5 - 1 ∧ flee false 0 3 = 5
    norm_num [flee]
  · intro s b h1 h2
    show flee true s b = flee false s b
    have h1 : ¬ (s = (0 : Fin 3) ∧ b = (2 : Fin 5)) := h1
    have h2 : ¬ (s = (0 : Fin 3) ∧ b = (3 : Fin 5)) := h2
    simp [flee, h1, h2]
  · have m : ∀ c : Fin 5, c = 2 ∨ c = 3 →
        massOf (mk flee) ({2, 3} : Finset (Fin 5)) (fun s b => s = (0 : Fin 3) ∧ b = c) = 1 := by
      intro c hc
      have e : massOf (mk flee) ({2, 3} : Finset (Fin 5)) (fun s b => s = (0 : Fin 3) ∧ b = c) =
          ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (if s = 0 ∧ b = c then 1 else 0) := by
        unfold BareLifeBans.massOf
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by congr 1; congr
      rw [e]
      rcases hc with rfl | rfl <;> simp [Fin.sum_univ_three] <;> rfl
    rw [m 3 (Or.inr rfl), m 2 (Or.inl rfl)]
    norm_num

end Numbers

end Lex.BareRescue
