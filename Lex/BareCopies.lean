import Lex.HumansOnly

open Finset Filter

namespace Lex.BareCopies

open HumansOnly

variable {W : World} (C : Contract W)

noncomputable def count (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * (φ (C.welfare l s b) / copies b)

theorem chance_eq (hN : NoAnimals W) (b₀ b : W.Being) : C.chance b = C.standing (W.lineage b₀) / copies b := by
  have hk : (0 : ℝ) < copies b := by exact_mod_cast copies_pos b
  rw [eq_div_iff hk.ne', mul_comm, Contract.copies_mul_chance, standing_eq_of_noAnimals C hN b b₀]

theorem value_eq_count (hN : NoAnimals W) (b₀ : W.Being) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = C.standing (W.lineage b₀) * count C T φ l := by
  unfold Contract.value count
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [chance_eq C hN b₀ b]
  ring

theorem prefers_iff_count (hN : NoAnimals W) (b₀ : W.Being) (l l' : C.Law) :
    C.Prefers l l' ↔ ∀ᶠ T in atTop, ∀ φ, Chooser φ → count C T φ l' ≤ count C T φ l := by
  simp only [Contract.Prefers, value_eq_count C hN b₀, mul_le_mul_iff_of_pos_left (standing_pos C b₀)]

theorem superior_iff_count (hN : NoAnimals W) (b₀ : W.Being) (l l' : C.Law) :
    C.Superior l l' ↔ (∀ᶠ T in atTop, ∀ φ, Chooser φ → count C T φ l' ≤ count C T φ l) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, count C T φ l' < count C T φ l := by
  rw [Contract.Superior, prefers_iff_count C hN b₀]
  simp only [value_eq_count C hN b₀, mul_lt_mul_iff_of_pos_left (standing_pos C b₀)]

theorem count_eq_plain {T : ℕ} (hT : ∀ b ∈ W.upto T, ∀ b', W.lineage b' = W.lineage b → b' ∈ W.upto T) (φ : ℝ → ℝ) (l : C.Law) :
    count C T φ l = plainValue C T φ l := by
  classical
  unfold count plainValue
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := W.upto T) (t := (W.upto T).image W.lineage) (g := W.lineage)
    (fun b hb => Finset.mem_image_of_mem _ hb)]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hL
  have e : (W.upto T).filter (fun b => W.lineage b = W.lineage b₀) = Contract.copiesOf (W.lineage b₀) := by
    ext b
    rw [Finset.mem_filter, Contract.mem_copiesOf]
    exact ⟨fun h => h.2, fun h => ⟨hT b₀ hb₀ b h, h⟩⟩
  rw [e, Contract.lmean, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [show copies b = (Contract.copiesOf (W.lineage b)).card from rfl, Contract.mem_copiesOf.1 hb]

theorem chances_proportional (hN : NoAnimals W) (b₀ : W.Being) (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b')) (b : W.Being) :
    c b = σ (W.lineage b₀) / C.standing (W.lineage b₀) * C.chance b := by
  have h1 := chance_eq C hN b₀ b
  have h2 : c b = σ (W.lineage b₀) / copies b := chance_eq (Contract.reweigh C c σ hpos hsplit hcop hpers hlow) hN b₀ b
  have hs := standing_pos C b₀
  rw [h1, h2]
  field_simp

theorem justified_reweigh_iff (hN : NoAnimals W) (b₀ : W.Being) (c : W.Being → ℝ) (σ : W.Lineage → ℝ) (hpos : ∀ b, 0 < c b)
    (hsplit : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, c b = σ L)
    (hcop : ∀ b b', W.lineage b = W.lineage b' → c b = c b')
    (hpers : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → σ (W.lineage b) = σ (W.lineage b'))
    (hlow : ∀ b b', W.kind b = .animal → W.kind b' = .human → σ (W.lineage b) ≤ σ (W.lineage b')) (l : C.Law) :
    (Contract.reweigh C c σ hpos hsplit hcop hpers hlow).Justified l ↔ C.Justified l :=
  General.justified_iff_of_superior_iff (C := C) (C' := Contract.reweigh C c σ hpos hsplit hcop hpers hlow)
    (fun l => l) (fun l => ⟨l, rfl⟩) (fun _ => Iff.rfl)
    (fun l l' => (superior_iff_count (Contract.reweigh C c σ hpos hsplit hcop hpers hlow) hN b₀ l l').trans
      (superior_iff_count C hN b₀ l l').symm) l

example (l l' : contractH.Law) : ¬ Contract.CopiesShareGen humanWorld ∧ (contractH.Superior l l' ↔
    (∀ᶠ T in atTop, ∀ φ, Chooser φ → count contractH T φ l' ≤ count contractH T φ l) ∧
      ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, count contractH T φ l' < count contractH T φ l) :=
  ⟨not_copiesShareGen, superior_iff_count contractH (fun b => by rcases b with ⟨n, _ | _⟩ <;> simp [kindH]) (0, false) l l'⟩

example (m : ℕ) : contractH.chance (2 * m, true) = 2 / 3 / 2 := by
  have h := chance_eq contractH (fun b => by rcases b with ⟨n, _ | _⟩ <;> simp [kindH]) (0, false) (2 * m, true)
  rw [copies_merged] at h
  exact_mod_cast h

end Lex.BareCopies
