/-
Lex.KernelChoice: should the veil pool the risk of states and the lottery of identities (Constitution Article 1(2))?

The contract values a law at `∑ s, ∑ b, p s * c b * φ (w s b)` (`pooled`): one lottery. The alternative adds choosers
who also care how the two are nested: `VSP` applies a second concave function to each being's prospects, `VPS` to each
state's average. For finitely many states and beings:

1. The wider family contains the present one, so a law superior under it is superior now, or every present chooser is
   exactly indifferent (`wide_gains_only_at_ties`). It derives nothing new except at exact ties.
2. It loses results: a law superior now need not be superior under it (`wide_loses`).
3. At exact ties it does prefer a fair draw to a fixed hierarchy (`draw_over_caste`) and independent offices to one
   ruler (`dispersed_over_ruler`); any cost of the draw, however small, undoes it (`costly_draw_loses`).
4. Used only at ties (`Refined`), it keeps every present rejection and has every gain of the wider family
   (`now_refined`, `wide_refined`), and it is a strict order (`refined_irrefl`, `refined_trans`).
-/
import Lex.Basic

open Finset

namespace KernelChoice

open Lex

variable {S B : Type*} [Fintype S] [Fintype B]

def pooled (p : S → ℝ) (c : B → ℝ) (φ : ℝ → ℝ) (w : S → B → ℝ) : ℝ := ∑ s, ∑ b, p s * c b * φ (w s b)

def VSP (p : S → ℝ) (c : B → ℝ) (ψ φ : ℝ → ℝ) (w : S → B → ℝ) : ℝ := ∑ b, c b * ψ (∑ s, p s * φ (w s b))

def VPS (p : S → ℝ) (c : B → ℝ) (η φ : ℝ → ℝ) (w : S → B → ℝ) : ℝ := ∑ s, p s * η (∑ b, c b * φ (w s b))

theorem VSP_id (p : S → ℝ) (c : B → ℝ) (φ : ℝ → ℝ) (w : S → B → ℝ) : VSP p c id φ w = pooled p c φ w := by
  simp only [VSP, pooled, id, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun b _ => by ring

variable (p : S → ℝ) (c : B → ℝ)

/-- Superior now: one lottery over states and beings. -/
def Now (a b : S → B → ℝ) : Prop :=
  (∀ φ, Chooser φ → pooled p c φ b ≤ pooled p c φ a) ∧ ∃ φ, Chooser φ ∧ pooled p c φ b < pooled p c φ a

/-- Every present chooser is indifferent. -/
def Tie (a b : S → B → ℝ) : Prop := ∀ φ, Chooser φ → pooled p c φ a = pooled p c φ b

/-- Superior under the wider family: both nestings, weakly for every pair of choosers, strictly for some. -/
def Wide (a b : S → B → ℝ) : Prop :=
  (∀ ψ φ, Chooser ψ → Chooser φ → VSP p c ψ φ b ≤ VSP p c ψ φ a ∧ VPS p c ψ φ b ≤ VPS p c ψ φ a) ∧
    ∃ ψ φ, Chooser ψ ∧ Chooser φ ∧ (VSP p c ψ φ b < VSP p c ψ φ a ∨ VPS p c ψ φ b < VPS p c ψ φ a)

variable {p c}

/-- **The wider family derives nothing new except where every present chooser is exactly indifferent.** -/
theorem wide_gains_only_at_ties {a b : S → B → ℝ} (h : Wide p c a b) : Now p c a b ∨ Tie p c a b := by
  have hw : ∀ φ, Chooser φ → pooled p c φ b ≤ pooled p c φ a := fun φ hφ => by
    simpa only [VSP_id] using (h.1 id φ chooser_id hφ).1
  by_cases hs : ∃ φ, Chooser φ ∧ pooled p c φ b < pooled p c φ a
  · exact Or.inl ⟨hw, hs⟩
  · push Not at hs
    exact Or.inr fun φ hφ => le_antisymm (hs φ hφ) (hw φ hφ)

/-- The wider family used only where every present chooser is indifferent. -/
def Refined (p : S → ℝ) (c : B → ℝ) (a b : S → B → ℝ) : Prop := Now p c a b ∨ (Tie p c a b ∧ Wide p c a b)

theorem now_refined {a b : S → B → ℝ} (h : Now p c a b) : Refined p c a b := Or.inl h

theorem wide_refined {a b : S → B → ℝ} (h : Wide p c a b) : Refined p c a b :=
  (wide_gains_only_at_ties h).imp id fun t => ⟨t, h⟩

theorem refined_irrefl (a : S → B → ℝ) : ¬ Refined p c a a := by
  rintro (⟨-, φ, -, h⟩ | ⟨-, -, ψ, φ, -, -, h | h⟩) <;> exact lt_irrefl _ h

theorem wide_trans {a b d : S → B → ℝ} (h : Wide p c a b) (k : Wide p c b d) : Wide p c a d := by
  refine ⟨fun ψ φ hψ hφ => ⟨(k.1 ψ φ hψ hφ).1.trans (h.1 ψ φ hψ hφ).1,
    (k.1 ψ φ hψ hφ).2.trans (h.1 ψ φ hψ hφ).2⟩, ?_⟩
  obtain ⟨ψ, φ, hψ, hφ, hs⟩ := h.2
  exact ⟨ψ, φ, hψ, hφ, hs.imp (fun x => (k.1 ψ φ hψ hφ).1.trans_lt x) fun x => (k.1 ψ φ hψ hφ).2.trans_lt x⟩

theorem refined_trans {a b d : S → B → ℝ} (h : Refined p c a b) (k : Refined p c b d) : Refined p c a d := by
  rcases h with ⟨h1, φ, hφ, hs⟩ | ⟨t, h⟩ <;> rcases k with ⟨k1, χ, hχ, ks⟩ | ⟨u, k⟩
  · exact Or.inl ⟨fun ξ hξ => (k1 ξ hξ).trans (h1 ξ hξ), φ, hφ, (k1 φ hφ).trans_lt hs⟩
  · exact Or.inl ⟨fun ξ hξ => (u ξ hξ).symm.le.trans (h1 ξ hξ), φ, hφ, (u φ hφ).symm.le.trans_lt hs⟩
  · exact Or.inl ⟨fun ξ hξ => (k1 ξ hξ).trans (t ξ hξ).symm.le, χ, hχ, ks.trans_le (t χ hχ).symm.le⟩
  · exact Or.inr ⟨fun ξ hξ => (t ξ hξ).trans (u ξ hξ), wide_trans h k⟩

/-! ## Examples -/

/-- Even chances over two states, or over two beings. -/
noncomputable def h2 : Fin 2 → ℝ := fun _ => 1 / 2

noncomputable def q4 : Fin 4 → ℝ := fun _ => 1 / 4

/-- A fixed hierarchy; a fair draw; a fair draw that costs the winner `e`. -/
def caste : Fin 2 → Fin 2 → ℝ := ![![10, 0], ![10, 0]]
def draw (e : ℝ) : Fin 2 → Fin 2 → ℝ := ![![10 - e, 0], ![0, 10 - e]]

theorem midpoint_le {f : ℝ → ℝ} (hf : Chooser f) (x y : ℝ) : 1 / 2 * f x + 1 / 2 * f y ≤ f (1 / 2 * x + 1 / 2 * y) := by
  have := hf.2.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa [smul_eq_mul] using this

theorem vsp_caste (ψ φ : ℝ → ℝ) : VSP h2 h2 ψ φ caste = 1 / 2 * ψ (φ 10) + 1 / 2 * ψ (φ 0) := by
  have e1 : 1 / 2 * φ 10 + 1 / 2 * φ 10 = φ 10 := by ring
  have e2 : 1 / 2 * φ 0 + 1 / 2 * φ 0 = φ 0 := by ring
  simp only [VSP, Fin.sum_univ_two, caste, h2, Matrix.cons_val, e1, e2]

theorem vsp_draw (ψ φ : ℝ → ℝ) : VSP h2 h2 ψ φ (draw 0) = ψ (1 / 2 * φ 10 + 1 / 2 * φ 0) := by
  have e0 : (10 : ℝ) - 0 = 10 := sub_zero _
  have e1 : 1 / 2 * φ 0 + 1 / 2 * φ 10 = 1 / 2 * φ 10 + 1 / 2 * φ 0 := add_comm _ _
  simp only [VSP, Fin.sum_univ_two, draw, h2, Matrix.cons_val, e0, e1]
  ring

theorem vps_draw (ψ φ : ℝ → ℝ) : VPS h2 h2 ψ φ (draw 0) = VPS h2 h2 ψ φ caste := by
  have e0 : (10 : ℝ) - 0 = 10 := sub_zero _
  have e1 : 1 / 2 * φ 0 + 1 / 2 * φ 10 = 1 / 2 * φ 10 + 1 / 2 * φ 0 := add_comm _ _
  simp only [VPS, Fin.sum_univ_two, draw, caste, h2, Matrix.cons_val, e0, e1]

/-- **A free fair draw is preferred to a fixed hierarchy**, at a tie of every present chooser. -/
theorem draw_over_caste : Tie h2 h2 (draw 0) caste ∧ Wide h2 h2 (draw 0) caste := by
  refine ⟨fun φ _ => ?_, fun ψ φ hψ _ => ⟨?_, (vps_draw ψ φ).symm.le⟩, fun x => min x 5, id, chooser_min 5,
    chooser_id, Or.inl ?_⟩
  · rw [← VSP_id, ← VSP_id, vsp_caste, vsp_draw]; rfl
  · rw [vsp_caste, vsp_draw]; exact midpoint_le hψ _ _
  · rw [vsp_caste, vsp_draw]
    simp only [id]
    rw [min_eq_right (by norm_num : (5 : ℝ) ≤ 10), min_eq_left (by norm_num : (0 : ℝ) ≤ 5),
      min_eq_left (by norm_num : 1 / 2 * (10 : ℝ) + 1 / 2 * 0 ≤ 5)]
    norm_num

/-- **But a draw with any cost is not**: the hierarchy is then superior now, and the draw is not superior to it under
the wider family either. -/
theorem costly_draw_loses {e : ℝ} (he : 0 < e) : Now h2 h2 caste (draw e) ∧ ¬ Wide h2 h2 (draw e) caste := by
  have hN : Now h2 h2 caste (draw e) := by
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have : φ (10 - e) ≤ φ 10 := hφ.1 (by linarith)
      simp [pooled, draw, caste, h2, Fin.sum_univ_two]; linarith
    · simp [pooled, draw, caste, h2, Fin.sum_univ_two]; linarith
  refine ⟨hN, fun hW => ?_⟩
  obtain ⟨φ, hφ, hlt⟩ := hN.2
  rcases wide_gains_only_at_ties hW with h | h
  · exact absurd (h.1 φ hφ) (not_le.2 hlt)
  · exact absurd (h φ hφ) hlt.ne

/-- One ruler, bad with chance one half, over both beings; two offices, each bad with chance one half independently. -/
def ruler (s : Fin 4) (_ : Fin 2) : ℝ := if s = 0 ∨ s = 1 then 0 else 10
def offices (s : Fin 4) (b : Fin 2) : ℝ := if b = 0 then (if s = 0 ∨ s = 1 then 0 else 10) else if s = 0 ∨ s = 2 then 0 else 10

theorem ruler_val : (∀ b, ruler 0 b = 0) ∧ (∀ b, ruler 1 b = 0) ∧ (∀ b, ruler 2 b = 10) ∧ ∀ b, ruler 3 b = 10 := by
  simp [ruler]

theorem offices_val : offices 0 0 = 0 ∧ offices 0 1 = 0 ∧ offices 1 0 = 0 ∧ offices 1 1 = 10 ∧ offices 2 0 = 10 ∧
    offices 2 1 = 0 ∧ offices 3 0 = 10 ∧ offices 3 1 = 10 := by
  simp [offices]

theorem vsp_offices (ψ φ : ℝ → ℝ) : VSP q4 h2 ψ φ offices = VSP q4 h2 ψ φ ruler := by
  obtain ⟨r0, r1, r2, r3⟩ := ruler_val
  obtain ⟨a, b, c, d, e, f, g, h⟩ := offices_val
  have e1 : 1 / 4 * φ 0 + 1 / 4 * φ 10 + 1 / 4 * φ 0 + 1 / 4 * φ 10
      = 1 / 4 * φ 0 + 1 / 4 * φ 0 + 1 / 4 * φ 10 + 1 / 4 * φ 10 := by ring
  simp only [VSP, Fin.sum_univ_two, Fin.sum_univ_four, q4, h2, r0, r1, r2, r3, a, b, c, d, e, f, g, h, e1]

theorem vps_ruler (η φ : ℝ → ℝ) : VPS q4 h2 η φ ruler = 1 / 2 * η (φ 0) + 1 / 2 * η (φ 10) := by
  obtain ⟨r0, r1, r2, r3⟩ := ruler_val
  have e2 : 1 / 2 * φ 0 + 1 / 2 * φ 0 = φ 0 := by ring
  have e3 : 1 / 2 * φ 10 + 1 / 2 * φ 10 = φ 10 := by ring
  simp only [VPS, Fin.sum_univ_two, Fin.sum_univ_four, q4, h2, r0, r1, r2, r3, e2, e3]
  ring

theorem vps_offices (η φ : ℝ → ℝ) :
    VPS q4 h2 η φ offices = 1 / 4 * η (φ 0) + 1 / 2 * η (1 / 2 * φ 0 + 1 / 2 * φ 10) + 1 / 4 * η (φ 10) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := offices_val
  have e1 : 1 / 2 * φ 10 + 1 / 2 * φ 0 = 1 / 2 * φ 0 + 1 / 2 * φ 10 := by ring
  have e2 : 1 / 2 * φ 0 + 1 / 2 * φ 0 = φ 0 := by ring
  have e3 : 1 / 2 * φ 10 + 1 / 2 * φ 10 = φ 10 := by ring
  simp only [VPS, Fin.sum_univ_two, Fin.sum_univ_four, q4, h2, a, b, c, d, e, f, g, h, e1, e2, e3]
  ring

/-- **Independent offices are preferred to one ruler**, at a tie of every present chooser. -/
theorem dispersed_over_ruler : Tie q4 h2 offices ruler ∧ Wide q4 h2 offices ruler := by
  refine ⟨fun φ _ => ?_, fun ψ φ hψ _ => ⟨(vsp_offices ψ φ).symm.le, ?_⟩, fun x => min x 5, id, chooser_min 5,
    chooser_id, Or.inr ?_⟩
  · rw [← VSP_id, ← VSP_id, vsp_offices]
  · rw [vps_ruler, vps_offices]
    linarith [midpoint_le hψ (φ 0) (φ 10)]
  · rw [vps_ruler, vps_offices]
    simp only [id]
    rw [min_eq_right (by norm_num : (5 : ℝ) ≤ 10), min_eq_left (by norm_num : (0 : ℝ) ≤ 5),
      min_eq_left (by norm_num : 1 / 2 * (0 : ℝ) + 1 / 2 * 10 ≤ 5)]
    norm_num

/-- The law that the wider family no longer ranks first, and the one it beats now. -/
def A : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![11, 10]]
def D : Fin 2 → Fin 2 → ℝ := ![![10, 0], ![0, 10]]

/-- **The wider family loses results**: `A` is superior to `D` now and not under it. -/
theorem wide_loses : Now h2 h2 A D ∧ ¬ Wide h2 h2 A D := by
  refine ⟨⟨fun φ hφ => ?_, id, chooser_id, ?_⟩, fun h => ?_⟩
  · have : φ 10 ≤ φ 11 := hφ.1 (by norm_num)
    simp [pooled, A, D, h2, Fin.sum_univ_two]; linarith
  · simp [pooled, A, D, h2, Fin.sum_univ_two]; norm_num
  · have := (h.1 (fun x => min x 5) id (chooser_min 5) chooser_id).2
    simp [VPS, A, D, h2, Fin.sum_univ_two] at this
    norm_num at this

end KernelChoice
