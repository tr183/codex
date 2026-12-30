import Lex.ExchangeMoves
import Lex.SmallTable

namespace Lex.BareAnyTwo

open Finset Contract Filter FiniteLots ExchangeMoves

variable {W : World} {C : Contract W}

theorem onLots {u v : C.State → W.Being → ℝ} (S : Finset W.Being) (ho : ∀ s b, b ∉ S → u s b = v s b) :
    OnLots C u v (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => u i.1 i.2) (fun i => v i.1 i.2) := by
  classical
  refine ⟨fun _ => 1, fun T φ => ∑ s ∈ C.states, ∑ b ∈ W.upto T \ S, C.prob s * C.chance b * φ (v s b), ?_⟩
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : S ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  have key : ∀ (z : C.State → W.Being → ℝ), (∀ s b, b ∉ S → z s b = v s b) → ∀ φ : ℝ → ℝ,
      valueP C T φ z = 1 * ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * φ (z i.1 i.2) +
        ∑ s ∈ C.states, ∑ b ∈ W.upto T \ S, C.prob s * C.chance b * φ (v s b) := by
    intro z hz φ
    rw [one_mul, Finset.sum_product, ← Finset.sum_add_distrib]
    unfold Contract.valueP
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun b hb => by rw [hz s b (Finset.mem_sdiff.1 hb).2]
  exact ⟨one_pos, fun φ => ⟨key u ho φ, key v (fun _ _ _ => rfl) φ⟩⟩

noncomputable def net (C : Contract W) (S : Finset W.Being) (u v : C.State → W.Being → ℝ) : ℝ :=
  ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (u i.1 i.2 - v i.1 i.2)

def Borne (u v : C.State → W.Being → ℝ) : Prop :=
  ∀ s b s' b', v s b < u s b → u s' b' < v s' b' → v s b ≤ u s' b' ∧ u s b ≤ v s' b'

variable {S : Finset W.Being} {u v : C.State → W.Being → ℝ}

theorem net_eq : net C S u v = ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * u i.1 i.2 -
    ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * v i.1 i.2 := by
  unfold net
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wt_nonneg : ∀ i ∈ C.states ×ˢ S, 0 ≤ C.prob i.1 * C.chance i.2 := fun i _ => (C.weight_pos i.1 i.2).le

theorem prefersP_iff_net (ho : ∀ s b, b ∉ S → u s b = v s b) (hb : Borne u v) :
    PrefersP C u v ↔ 0 ≤ net C S u v := by
  rw [prefersP_iff (onLots S ho), net_eq, sub_nonneg]
  exact ⟨fun h => h.mean, fun h => exchange_weak wt_nonneg (fun i _ j _ => hb i.1 i.2 j.1 j.2) h⟩

theorem superiorP_of_net (ho : ∀ s b, b ∉ S → u s b = v s b) (hb : Borne u v)
    (h : 0 < net C S u v ∨ 0 ≤ net C S u v ∧
      ∃ s b, b ∈ S ∧ v s b < u s b ∧ ∀ s' b', u s' b' < v s' b' → v s b < u s' b') : SuperiorP C u v := by
  refine (superiorP_iff (onLots S ho)).2 (exchange_sup wt_nonneg (fun i _ j _ => hb i.1 i.2 j.1 j.2) ?_ ?_)
  · have : 0 ≤ net C S u v := h.elim le_of_lt And.left
    rw [net_eq] at this
    linarith
  · rcases h with h | ⟨-, s, b, hbS, h1, h2⟩
    · rw [net_eq] at h
      exact Or.inl (by linarith)
    · exact Or.inr ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hbS⟩, C.weight_pos s b, h1,
        fun j _ hj => h2 j.1 j.2 hj⟩

theorem net_nonneg_of_prefersP (ho : ∀ s b, b ∉ S → u s b = v s b) (h : PrefersP C u v) : 0 ≤ net C S u v := by
  rw [net_eq, sub_nonneg]
  exact ((prefersP_iff (onLots S ho)).1 h).mean

theorem prefersP_iff_caps (ho : ∀ s b, b ∉ S → u s b = v s b) : PrefersP C u v ↔
    ∀ k, ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (v i.1 i.2) k ≤
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) k := by
  rw [prefersP_iff (onLots S ho), weak_iff_caps]

variable {l l' : C.Law}

theorem prefers_iff_net (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) :
    C.Prefers l' l ↔ 0 ≤ net C S (C.welfare l') (C.welfare l) := prefersP_iff_net ho hb

theorem superior_of_net (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (h : 0 < net C S (C.welfare l') (C.welfare l)) :
    C.Superior l' l := superiorP_of_net ho hb (Or.inl h)

theorem superior_of_balance (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (h : 0 ≤ net C S (C.welfare l') (C.welfare l))
    {s : C.State} {b : W.Being} (hbS : b ∈ S) (h1 : C.welfare l s b < C.welfare l' s b)
    (h2 : ∀ s' b', C.welfare l' s' b' < C.welfare l s' b' → C.welfare l s b < C.welfare l' s' b') :
    C.Superior l' l := superiorP_of_net ho hb (Or.inr ⟨h, s, b, hbS, h1, h2⟩)

theorem not_justified_of_net (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (h : 0 < net C S (C.welfare l') (C.welfare l))
    (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_superior hf (superior_of_net ho hb h)

theorem net_nonpos_of_justified (hj : C.Justified l) (hf : l' ∈ C.feasible)
    (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) : net C S (C.welfare l') (C.welfare l) ≤ 0 :=
  not_lt.1 fun h => not_justified_of_net ho hb h hf hj

theorem not_superior_of_net_neg (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (h : net C S (C.welfare l') (C.welfare l) < 0) : ¬ C.Superior l' l :=
  fun hs => absurd (net_nonneg_of_prefersP ho hs.1) (not_le.2 h)

theorem value_id_sub (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) :
    ∀ᶠ T in atTop, C.value T id l' - C.value T id l = net C S (C.welfare l') (C.welfare l) := by
  classical
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : S ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  unfold Contract.value net
  rw [← Finset.sum_sub_distrib, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset hsub fun b _ hb => ?_]
  · exact Finset.sum_congr rfl fun b _ => by simp only [id_eq]; ring
  · simp only [ho s b hb, sub_self]

theorem prefers_iff_caps (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l ↔
    ∀ k, ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k ≤
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) k := prefersP_iff_caps ho

theorem superiorAPG_of_net {cap : W.Being → Prop}
    (ho : ∀ s b, b ∉ S → C.apgProfile cap (C.welfare l') s b = C.apgProfile cap (C.welfare l) s b)
    (hb : Borne (C := C) (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l)))
    (h : 0 < net C S (C.apgProfile cap (C.welfare l')) (C.apgProfile cap (C.welfare l))) :
    C.SuperiorAPG cap l' l := superiorP_of_net ho hb (Or.inl h)

theorem weak_at {p : C.State → ℝ} (hp : ∀ s, 0 ≤ p s) (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (T : ℕ)
    (h : AdmittedPriors.valueP C p T id l ≤ AdmittedPriors.valueP C p T id l') {φ : ℝ → ℝ} (hφ : Chooser φ) :
    AdmittedPriors.valueP C p T φ l ≤ AdmittedPriors.valueP C p T φ l' := by
  have e : ∀ (ψ : ℝ → ℝ) (m : C.Law), AdmittedPriors.valueP C p T ψ m =
      ∑ i ∈ C.states ×ˢ W.upto T, p i.1 * C.chance i.2 * ψ (C.welfare m i.1 i.2) := fun ψ m => by
    unfold AdmittedPriors.valueP
    rw [Finset.sum_product]
  rw [e, e] at h ⊢
  exact exchange_weak (P := C.states ×ˢ W.upto T) (w := fun i => p i.1 * C.chance i.2)
    (x := fun i => C.welfare l' i.1 i.2) (y := fun i => C.welfare l i.1 i.2)
    (fun i _ => mul_nonneg (hp _) (C.chance_pos _).le) (fun i _ j _ => hb i.1 i.2 j.1 j.2) h φ hφ

theorem superior_of_util (hb : Borne (C := C) (C.welfare l') (C.welfare l))
    (h : ∀ᶠ T in atTop, C.value T id l < C.value T id l') : C.Superior l' l :=
  ⟨h.mono fun T hT _ hφ => weak_at (p := C.prob) (fun s => (C.prob_pos s).le) hb T hT.le hφ, id, chooser_id, h⟩

theorem beats_of_net {Θ : Type*} {A : Finset Θ} (hA : A.Nonempty) {p : Θ → C.State → ℝ} (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l))
    (h : ∀ θ ∈ A, ∀ᶠ T in atTop, AdmittedPriors.valueP C (p θ) T id l < AdmittedPriors.valueP C (p θ) T id l') :
    AdmittedPriors.Beats C A p l' l ∧ (l' ∈ C.feasible → ¬ AdmittedPriors.JustifiedAcross C A p l) := by
  obtain ⟨θ, hθ⟩ := hA
  have hB : AdmittedPriors.Beats C A p l' l :=
    ⟨((Filter.eventually_all_finset A).2 h).mono fun T hT θ hθ φ hφ => weak_at (hp θ hθ) hb T (hT θ hθ).le hφ,
      θ, hθ, id, chooser_id, h θ hθ⟩
  exact ⟨hB, fun hf hj => hj.2 l' hf hB⟩

end Lex.BareAnyTwo
