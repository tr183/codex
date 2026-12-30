import Lex.CopyDivision
import Lex.BareRelieved

namespace Lex.ClaimsAndCopies

open Finset Contract BareRelieved

section Estate

variable {E L c m k : ℝ}

theorem share_higher (hE : 0 < E) (hc : 0 < c) (hk : 0 < k) (hd : 0 < m * L + k * (L - c)) (hs : E < (m + k) * L) :
    E / ((m + k) * L) < min 1 (E / (m * L + k * (L - c))) := by
  have hn : 0 < (m + k) * L := hE.trans hs
  exact lt_min ((div_lt_one hn).2 hs) (div_lt_div_of_pos_left hE hd (by nlinarith [mul_pos hk hc]))

theorem insured_no_lower {ρ w : ℝ} (hc : 0 ≤ c) (hρ : ρ ≤ 1) : w - L + L * ρ ≤ w - L + c + (L - c) * ρ := by nlinarith

variable {W : World} {C : Contract W} {first rata : C.Law} {compt : C.State → W.Being → Prop} {w ρ ρ' : ℝ} {S : ℝ → ℝ}

theorem first_kept (hL : 0 < L) (hρ : ρ < ρ') {s₀ : C.State} {x₀ : W.Being} (h0 : C.welfare rata s₀ x₀ = w - L + L * ρ)
    (h1 : w - L + L * ρ' ≤ C.welfare first s₀ x₀)
    (h2 : ∀ s x, C.welfare first s x < C.welfare rata s x → w - L + L * ρ' ≤ C.welfare first s x)
    (hS0 : ∀ y, 0 ≤ S y) (hS : Antitone S) (hS' : ∀ x y, x < y → 0 < S x → S y < S x)
    (hs : ∀ s x, C.suffering first s x = S (C.welfare first s x) ∧ C.suffering rata s x = S (C.welfare rata s x))
    (hF : FreedomTest C compt rata → FreedomTest C compt first) (hR : RightsTest C rata → RightsTest C first) (t : ℝ) :
    first ∈ OrderOfDecision C id {first, rata} compt t := by
  have h3 : w - L + L * ρ < w - L + L * ρ' := by linarith [mul_lt_mul_of_pos_left hρ hL]
  have hr : Raised C first rata := ⟨s₀, x₀, by rw [h0]; exact h3.trans_le h1, fun s x h => by rw [h0]; exact h3.trans_le (h2 s x h)⟩
  exact kept hr (relieved_of_like_needs hS0 hS hS' (fun s x _ => hs s x) hr) hF hR t

theorem all_drop {y z : ℝ} (hm : 0 ≤ m) (hk : 0 < k) (h : z < y) : FiniteLots.Sup univ ![m, k] ![z, y] ![z, z] := by
  refine FiniteLots.sup_of_le (fun i _ => ?_) (fun i _ => ?_) (mem_univ 1) hk h
  · fin_cases i
    · exact hm
    · exact hk.le
  · fin_cases i
    · exact le_rfl
    · exact h.le

theorem all_drop_share (hL : 0 < L) (hn : 0 < m) (hs : E < m * L) : min 1 (E / (m * L + 0 * (L - c))) = E / (m * L) := by
  rw [zero_mul, add_zero]; exact min_eq_right ((div_le_one (mul_pos hn hL)).2 hs.le)

end Estate

section Copies

open EvenDivision CopyDivision

variable {W : World} {C : Contract W} {k : ℕ} {H : ℝ → ℝ} {g : ℝ} {σ : Fin k → ℝ} {lE lU : C.Law} {who : C.State → Finset (Fin k)}
  {compt : C.State → W.Being → Prop} {S : ℝ → ℝ}

theorem who_of_chance {T : Finset (Fin k)} (h : 0 < chanceOf C who T) : ∃ s, who s = T := by
  by_contra hn
  push Not at hn
  refine lt_irrefl _ (h.trans_le (le_of_eq (sum_eq_zero fun s hs => ?_)))
  exact absurd (mem_filter.1 hs).2 (hn s)

theorem even_raised (b₀ : W.Being) (hP : Exchangeable (chanceOf C who)) (hH : StrictMonoOn H (Set.Ici 0)) (hσ : ∀ i, 0 ≤ σ i)
    (hne : σ ≠ even σ) (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < chanceOf C who S)
    (h : ∀ s b, C.welfare lE s b = held H g (even σ) (who s)) (h' : ∀ s b, C.welfare lU s b = held H g σ (who s)) :
    Raised C lE lU := by
  obtain ⟨T, hTu, hT, key⟩ := exists_worse hP hσ hne hj
  obtain ⟨s₀, e⟩ := who_of_chance hT
  have hk : 0 < k := by
    obtain ⟨S₁, ⟨i, -⟩, -⟩ := hj
    exact i.pos
  have up : ∀ s, who s ≠ univ → held H g σ T < held H g (even σ) (who s) := fun s hs => by
    refine sub_lt_sub_left (hH ?_ ?_ (key _ hs ?_)) g
    · exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun i _ => hσ i) (Nat.cast_nonneg _)
    · exact sum_nonneg fun i _ => hσ i
    · exact sum_pos' (fun x _ => (C.prob_pos x).le) ⟨s, mem_filter.2 ⟨C.mem_states s, rfl⟩, C.prob_pos s⟩
  have same : ∀ s, who s = univ → held H g (even σ) (who s) = held H g σ (who s) := fun s hs => by
    unfold held; rw [hs, bad_univ, bad_univ, sum_even hk]
  refine ⟨s₀, b₀, ?_, fun s x hlt => ?_⟩
  · rw [h, h', e]; have := up s₀ (e ▸ hTu); rwa [e] at this
  · rw [h, h'] at hlt
    rw [h, h', e]
    exact up s fun hs => absurd hlt (by rw [same s hs]; exact lt_irrefl _)

theorem even_kept {A : Set C.Law} {div : C.Law → Fin k → ℝ} (b₀ : W.Being) (hE : lE ∈ A) (hP : Exchangeable (chanceOf C who))
    (hH : StrictMonoOn H (Set.Ici 0)) (hdiv : ∀ l ∈ A, ∀ i, 0 ≤ div l i) (heven : ∀ l ∈ A, div lE = even (div l))
    (hne : ∀ l ∈ A, l ≠ lE → div l ≠ div lE)
    (hj : ∃ S : Finset (Fin k), S.Nonempty ∧ S ≠ univ ∧ 0 < chanceOf C who S)
    (h : ∀ l ∈ A, ∀ s b, C.welfare l s b = held H g (div l) (who s))
    (hS0 : ∀ y, 0 ≤ S y) (hS : Antitone S) (hS' : ∀ x y, x < y → 0 < S x → S y < S x)
    (hs : ∀ l ∈ A, ∀ s x, C.suffering l s x = S (C.welfare l s x))
    (hF : ∀ l ∈ A, FreedomTest C compt l → FreedomTest C compt lE) (hR : ∀ l ∈ A, RightsTest C l → RightsTest C lE) (t : ℝ) :
    lE ∈ OrderOfDecision C id A compt t := by
  refine kept_menu hE (fun l hl hn => ?_) t
  have hr : Raised C lE l := even_raised b₀ hP hH (hdiv l hl) (fun e => hne l hl hn (e.trans (heven l hl).symm)) hj
    (fun s b => by rw [h lE hE, heven l hl]) (h l hl)
  exact ⟨hr, relieved_of_like_needs hS0 hS hS' (fun s x _ => ⟨hs lE hE s x, hs l hl s x⟩) hr, hF l hl, hR l hl⟩

end Copies

end Lex.ClaimsAndCopies
