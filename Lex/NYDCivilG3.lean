import Lex.ThreeActorsII
import Lex.Freedom

open Finset

namespace Lex
namespace NYDCivilG3

open ThreeActorsII

variable {W : World} (C : Contract W) (hhalf : ∀ b, W.actor b → 2 * C.pBad b = ∑ s ∈ C.states, C.prob s)
  (p₀ : W.Being) (hp₀ : W.kind p₀ = .human) (s₀ : C.State)

def comptG (compt : C.State → W.Being → Prop) : C.State × Fin 3 → W.Being ⊕ ℕ → Prop :=
  fun s => Sum.elim (compt s.1) fun _ => True

def liftG (lift : C.Law → W.Being → W.Liberty → C.Law) : C.Law → W.Being ⊕ ℕ → W.Liberty → C.Law :=
  fun l => Sum.elim (lift l) fun _ _ => l

variable {C} {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}

theorem sovereign_G3 (h : Freedom.Sovereign C compt lift) :
    Freedom.Sovereign (g3 C hhalf p₀ hp₀ s₀) (comptG C compt) (liftG C lift) := by
  refine ⟨?_⟩
  rintro l (b | n) x s hl hx hf hc
  · exact h.never_worse l b x s.1 hl hx hf hc
  · exact absurd trivial hx

theorem expWelfare_G3 (l : C.Law) (b : W.Being) :
    (g3 C hhalf p₀ hp₀ s₀).expWelfare l (Sum.inl b) = 3 * C.expWelfare l b := by
  show ∑ x ∈ C.states ×ˢ univ, C.prob x.1 * C.welfare l x.1 b = 3 * ∑ s ∈ C.states, C.prob s * C.welfare l s b
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]
  push_cast
  ring_nf

theorem sovereignExAnte_G3 (h : Freedom.SovereignExAnte C compt lift) :
    Freedom.SovereignExAnte (g3 C hhalf p₀ hp₀ s₀) (comptG C compt) (liftG C lift) := by
  rintro l (b | n) x hl hx hf hc
  · rw [expWelfare_G3, expWelfare_G3]
    have := h l b x hl hx hf (fun s => hc (s, 0))
    show 3 * C.expWelfare l b ≤ 3 * C.expWelfare (lift l b x) b
    linarith
  · exact absurd trivial hx

theorem misuseRisk_G3 (h : Freedom.MisuseRisk C) : Freedom.MisuseRisk (g3 C hhalf p₀ hp₀ s₀) := by
  rintro l (b | n) x hx l' hl' hf' hall
  · have hall' : ∀ c y, C.free l c y → C.free l' c y := fun c y hc => hall (Sum.inl c) y hc
    obtain ⟨s, hs, b', hb', hlt⟩ := h l b x hx l' hl' hf' hall'
    refine ⟨(s, 0), ⟨show (0 : Fin 3) ≠ 2 from by decide, hs⟩, Sum.inl b', fun e => hb' (Sum.inl.inj e), hlt⟩
  · exact absurd trivial hx

theorem vehicle_paretoBetter_G3 {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {base : W.Being → ℝ} {h a : ℝ}
    (hD : Corporations.Vehicle C k V lS lP base h a) (hk : W.actor k) (ha : 0 ≤ a) (hah : a < h)
    (hV : V.Nonempty) : (g3 C hhalf p₀ hp₀ s₀).ParetoBetter lP lS := by
  obtain ⟨hle, s, b, hlt⟩ := hD.paretoBetter hk ha hah hV
  refine ⟨?_, (s, 0), Sum.inl b, hlt⟩
  rintro s' (b' | n)
  · exact hle s'.1 b'
  · exact le_rfl

theorem vehicle_literal_fails_G3 {k : W.Being} {V : Finset W.Being} {lS lP : C.Law} {base : W.Being → ℝ} {h a : ℝ}
    (hD : Corporations.Vehicle C k V lS lP base h a) (hah : a < h) {v : W.Being} (hv : v ∈ V) {s : C.State}
    (hs : C.bad s k) :
    ¬ Corporations.Vehicle (g3 C hhalf p₀ hp₀ s₀) (Sum.inl k) (V.map ⟨Sum.inl, Sum.inl_injective⟩) lS lP
      (Sum.elim base fun _ => 0) h a := by
  intro hG
  have hgood : ¬ (g3 C hhalf p₀ hp₀ s₀).bad (s, 2) (Sum.inl k) := fun hb =>
    ((g3_bad_inl C hhalf p₀ hp₀ s₀ (s, 2) k).1 hb).1 rfl
  have h1 := (hG.shield_good (s, 2) hgood).1 (Sum.inl v) (Finset.mem_map_of_mem _ hv)
  have h2 := (hD.shield_bad s hs).1 v hv
  have e : (g3 C hhalf p₀ hp₀ s₀).welfare lS (s, 2) (Sum.inl v) = C.welfare lS s v := rfl
  rw [e, h2] at h1
  have : base v - h + a = base v := h1
  linarith

end NYDCivilG3
end Lex
