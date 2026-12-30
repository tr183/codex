import Lex.NoProperty
import Lex.BareAnyTwo

namespace Lex.BareProperty

open Finset Contract Filter NoProperty

section Profile

variable {S B : Type*}

open Classical in

noncomputable def exitProfile (u go : S → B → ℝ) (c : S → ℝ) (z : S → B) : S → B → ℝ := fun s b =>
  if u s (z s) < go s (z s) - c s then (if b = z s then go s b - c s else max (u s b) (go s b)) else u s b

variable {u go : S → B → ℝ} {c : S → ℝ} {z : S → B}

theorem exit_ge (s : S) (b : B) : u s b ≤ exitProfile u go c z s b := by
  unfold exitProfile
  split_ifs with h hb
  · rw [hb]; exact h.le
  · exact le_max_left _ _
  · exact le_rfl

theorem exit_gt {s : S} (h : u s (z s) < go s (z s) - c s) : u s (z s) < exitProfile u go c z s (z s) := by
  unfold exitProfile; rw [ite_eq_left h, ite_eq_left rfl]; exact h

theorem exit_eq (h : ∀ s, ¬ u s (z s) < go s (z s) - c s) : exitProfile u go c z = u := by
  funext s b; unfold exitProfile; rw [ite_eq_right (h s)]

end Profile

variable {W : World} {C : Contract W}

theorem exit_superiorP_iff {u go : C.State → W.Being → ℝ} {c : C.State → ℝ} {z : C.State → W.Being} :
    SuperiorP C (exitProfile u go c z) u ↔ ∃ s, u s (z s) < go s (z s) - c s := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    rw [exit_eq fun s => not_lt.2 (hn s)] at h
    exact CoreOD.superiorP_irrefl _ h
  · rintro ⟨s, hs⟩
    exact superiorP_of_le exit_ge ⟨s, z s, exit_gt hs⟩

variable {L F : C.Law} {go : C.State → W.Being → ℝ} {c : C.State → ℝ} {z : C.State → W.Being}

theorem exit_superior_iff (hF : C.welfare F = exitProfile (C.welfare L) go c z) :
    C.Superior F L ↔ ∃ s, C.welfare L s (z s) < go s (z s) - c s := by
  rw [← exit_superiorP_iff (C := C), ← hF]; rfl

theorem exit_law_ge (hF : C.welfare F = exitProfile (C.welfare L) go c z) (s : C.State) (b : W.Being) :
    C.welfare L s b ≤ C.welfare F s b := by rw [hF]; exact exit_ge s b

theorem exit_superiorAPG (cap : W.Being → Prop) (hF : C.welfare F = exitProfile (C.welfare L) go c z)
    (h : ∃ s, C.welfare L s (z s) < go s (z s) - c s) : C.SuperiorAPG cap F L := by
  refine superiorAPG_of_prefersAPG_of_id (prefersAPG_of_le (exit_law_ge hF)) ?_
  obtain ⟨s, hs⟩ := h
  refine eventually_atTop.2 ⟨W.gen (z s), fun T hT => ?_⟩
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (exit_law_ge hF s' b) (C.weight_pos s' b).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (exit_law_ge hF s b) (C.weight_pos s b).le)
    ⟨z s, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (C.weight_pos s _)⟩
  show C.welfare L s (z s) < C.welfare F s (z s)
  rw [hF]; exact exit_gt hs

theorem not_justified_of_struck {m : C.Measure} (hm : C.inForce L m)
    (hF : C.welfare (C.without L m) = exitProfile (C.welfare L) go c z)
    (h : ∃ s, C.welfare L s (z s) < go s (z s) - c s) : ¬ C.Justified L := fun hj =>
  hj.2 _ (C.without_feasible L m hj.1 hm) ((exit_superior_iff hF).2 h)

theorem leaves_of_bad_holder {y : W.Being} (hy : W.actor y)
    (h : ∀ s, C.bad s y → C.welfare L s (z s) < go s (z s) - c s) : ∃ s, C.welfare L s (z s) < go s (z s) - c s :=
  let ⟨s, hs⟩ := exists_bad (C := C) hy; ⟨s, h s hs⟩

theorem human_no_worse {h : W.Being} {s : C.State} {stay : C.Action} (ha : W.actor h) (hs : C.selfish s h)
    (hg : ¬ C.bad s h) (hstay : C.welfare L s h ≤ C.payoffIf F s h stay) : C.welfare L s h ≤ C.welfare F s h := by
  have h1 := C.self_interest F s h ha hs stay
  rw [C.payoff_act, C.malice_good F s h hg, add_zero] at h1
  exact hstay.trans h1

theorem claim_fails_freedom {compt : C.State → W.Being → Prop} {h : W.Being} {x : W.Liberty} (hx : ¬ C.free L h x)
    (hFf : F ∈ C.feasible) (he : ExactLift C L h x F) (hF : ∀ s b, C.welfare L s b ≤ C.welfare F s b) :
    ¬ FreedomTest C compt L :=
  Ownership.fails_freedom hx hFf he (Eventually.of_forall fun T => value_le_of_le hF chooser_id T)

theorem suffering_passes {S : Set C.Law} (hw : ∀ s b, C.welfare F s b = C.welfare L s b)
    (hsu : ∀ s b, C.suffering F s b ≤ C.suffering L s b) (h : SufferingTest C id S L) : SufferingTest C id S F := by
  intro k hk hs
  have hp : PrefersP C (negS C F) (negS C L) := PrefersP.of_forall fun T φ hφ =>
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (neg_le_neg (hsu s b))) (C.weight_pos s b).le
  have h' : SuperiorP C (negS C k) (negS C L) := by
    obtain ⟨h1, φ, hφ, h2⟩ := hs
    exact ⟨(h1.and hp).mono fun T hT ψ hψ => (hT.2 ψ hψ).trans (hT.1 ψ hψ), φ, hφ,
      (h2.and hp).mono fun T hT => (hT.2 φ hφ).trans_lt hT.1⟩
  have e : C.welfare F = C.welfare L := by funext s b; exact hw s b
  have := h k hk h'
  unfold ExcusedV at this ⊢
  rwa [e]

theorem claim_not_kept {compt : C.State → W.Being → Prop} {t : ℝ} {h : W.Being} {x : W.Liberty} (hx : ¬ C.free L h x)
    (hFf : F ∈ C.feasible) (he : ExactLift C L h x F) (hF : C.welfare F = exitProfile (C.welfare L) go c z)
    (hfree : FreedomTest C compt F) (hsu : ∀ s b, C.suffering F s b ≤ C.suffering L s b)
    (hr : RightsTest C L → RightsTest C F) : L ∉ OrderOfDecision C id {l | C.Justified l} compt t := by
  rintro ⟨hj, hd⟩
  by_cases hl : ∃ s, C.welfare L s (z s) < go s (z s) - c s
  · exact hj.2 F hFf ((exit_superior_iff hF).2 hl)
  push Not at hl
  have hw : ∀ s b, C.welfare F s b = C.welfare L s b := fun s b => by
    rw [hF, exit_eq fun s => not_lt.2 (hl s)]
  refine hd F (justified_congr hj hFf hw) ⟨?_, FreedomTest C compt, by simp [odTests], hfree,
    claim_fails_freedom hx hFf he fun s b => (hw s b).ge⟩
  intro Q hQ
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact suffering_passes hw hsu
  · exact fun _ => hfree
  · exact hr
  · exact fun hf s b => (hf s b).trans (hw s b).ge

theorem util_lt_iff {S : Finset W.Being} {u v : C.State → W.Being → ℝ} (ho : ∀ s b, b ∉ S → u s b = v s b) :
    (∀ᶠ T in atTop, valueP C T id u < valueP C T id v) ↔ BareAnyTwo.net C S u v < 0 := by
  obtain ⟨κ, r, h⟩ := BareAnyTwo.onLots (C := C) S ho
  have key : ∀ᶠ T in atTop, (valueP C T id u < valueP C T id v ↔ BareAnyTwo.net C S u v < 0) := by
    filter_upwards [h] with T hT
    rw [(hT.2 id).1, (hT.2 id).2, BareAnyTwo.net_eq, sub_neg, add_lt_add_iff_right, mul_lt_mul_iff_right₀ hT.1]
    simp only [id]
  rw [eventually_congr key, eventually_const]

open Classical in

theorem freedom_clause_iff {compt : C.State → W.Being → Prop} {S : Finset W.Being} {h : W.Being} (hS : h ∈ S)
    (ho : ∀ s b, b ∉ S → C.welfare F s b = C.welfare L s b) (hc : ∀ s, compt s h) :
    (∀ᶠ T in atTop, valueP C T id (judged C compt L F h) < C.value T id L) ↔
      ∑ s ∈ C.states, C.prob s * (C.chance h * max (C.welfare F s h - C.welfare L s h) 0) <
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ S.erase h, C.chance b * (C.welfare L s b - C.welfare F s b) := by
  have ho' : ∀ s b, b ∉ S → judged C compt L F h s b = C.welfare L s b := fun s b hb => by
    unfold judged; rw [ite_eq_right (fun e : b = h ∧ compt s h => hb (e.1 ▸ hS))]; exact ho s b hb
  have := util_lt_iff (C := C) ho'
  refine (show _ ↔ _ from this).trans ?_
  have e : BareAnyTwo.net C S (judged C compt L F h) (C.welfare L) =
      ∑ s ∈ C.states, C.prob s * (C.chance h * max (C.welfare F s h - C.welfare L s h) 0) -
        ∑ s ∈ C.states, C.prob s * ∑ b ∈ S.erase h, C.chance b * (C.welfare L s b - C.welfare F s b) := by
    unfold BareAnyTwo.net
    rw [Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← Finset.add_sum_erase S _ hS]
    have e1 : judged C compt L F h s h - C.welfare L s h = max (C.welfare F s h - C.welfare L s h) 0 := by
      unfold judged
      rw [ite_eq_left ⟨rfl, hc s⟩]
      rcases le_total (C.welfare F s h) (C.welfare L s h) with hle | hle
      · rw [max_eq_right hle, max_eq_right (by linarith), sub_self]
      · rw [max_eq_left hle, max_eq_left (by linarith)]
    have e2 : ∑ b ∈ S.erase h, C.prob s * C.chance b * (judged C compt L F h s b - C.welfare L s b) =
        - (C.prob s * ∑ b ∈ S.erase h, C.chance b * (C.welfare L s b - C.welfare F s b)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      unfold judged
      rw [ite_eq_right (fun e : b = h ∧ compt s h => (Finset.ne_of_mem_erase hb) e.1)]
      ring
    rw [e1, e2]; ring
  rw [e, sub_neg]

section Relief

variable {P : Finset W.Being} {h : W.Being} {g : C.State → ℝ} {k : C.State → W.Being → ℝ}

structure Relief (L F : C.Law) (P : Finset W.Being) (h : W.Being) (g : C.State → ℝ) (k : C.State → W.Being → ℝ) :
    Prop where
  out : h ∉ P
  human : ∀ s, C.welfare F s h = C.welfare L s h + g s
  payer : ∀ s, ∀ b ∈ P, C.welfare F s b = C.welfare L s b - k s b
  rest : ∀ s b, b ≠ h → b ∉ P → C.welfare F s b = C.welfare L s b
  gain : ∀ s, 0 ≤ g s
  pay : ∀ s, ∀ b ∈ P, 0 ≤ k s b
  above : ∀ s s', ∀ b ∈ P, 0 < g s → 0 < k s' b →
    C.welfare L s h ≤ C.welfare L s' b - k s' b ∧ C.welfare L s h + g s ≤ C.welfare L s' b

open Classical in
theorem Relief.net (H : Relief L F P h g k) : BareAnyTwo.net C (insert h P) (C.welfare F) (C.welfare L) =
    ∑ s ∈ C.states, C.prob s * (C.chance h * g s) - ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b := by
  unfold BareAnyTwo.net
  rw [Finset.sum_product, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  rw [Finset.sum_insert H.out, H.human, Finset.mul_sum]
  have e : ∑ b ∈ P, C.prob s * C.chance b * (C.welfare F s b - C.welfare L s b) =
      - ∑ b ∈ P, C.prob s * (C.chance b * k s b) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [H.payer s b hb]; ring
  rw [e]; ring

open Classical in
theorem Relief.same (H : Relief L F P h g k) (s : C.State) (b : W.Being) (hb : b ∉ insert h P) :
    C.welfare F s b = C.welfare L s b := by
  rw [Finset.mem_insert, not_or] at hb; exact H.rest s b hb.1 hb.2

theorem Relief.gainer (H : Relief L F P h g k) {s : C.State} {b : W.Being} (hb : C.welfare L s b < C.welfare F s b) :
    b = h ∧ 0 < g s := by
  by_cases e : b = h
  · subst e; rw [H.human] at hb; exact ⟨rfl, by linarith⟩
  · by_cases hP : b ∈ P
    · rw [H.payer s b hP] at hb; linarith [H.pay s b hP]
    · rw [H.rest s b e hP] at hb; exact absurd hb (lt_irrefl _)

theorem Relief.loser (H : Relief L F P h g k) {s : C.State} {b : W.Being} (hb : C.welfare F s b < C.welfare L s b) :
    b ∈ P ∧ 0 < k s b := by
  by_cases e : b = h
  · subst e; rw [H.human] at hb; linarith [H.gain s]
  · by_cases hP : b ∈ P
    · rw [H.payer s b hP] at hb; exact ⟨hP, by linarith⟩
    · rw [H.rest s b e hP] at hb; exact absurd hb (lt_irrefl _)

theorem Relief.borne (H : Relief L F P h g k) : BareAnyTwo.Borne (C := C) (C.welfare F) (C.welfare L) := by
  intro s b s' b' h1 h2
  obtain ⟨rfl, hg⟩ := H.gainer h1
  obtain ⟨hP, hk⟩ := H.loser h2
  have := H.above s s' b' hP hg hk
  rw [H.payer s' b' hP, H.human]; exact this

theorem relief_prefers_iff (H : Relief L F P h g k) : C.Prefers F L ↔
    ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b ≤ ∑ s ∈ C.states, C.prob s * (C.chance h * g s) := by
  classical
  rw [BareAnyTwo.prefers_iff_net (S := insert h P) H.same H.borne, H.net, sub_nonneg]

theorem relief_superior (H : Relief L F P h g k)
    (hc : ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b ≤ ∑ s ∈ C.states, C.prob s * (C.chance h * g s))
    (hs : ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b < ∑ s ∈ C.states, C.prob s * (C.chance h * g s) ∨
      ∃ s, 0 < g s ∧ ∀ s', ∀ b ∈ P, 0 < k s' b → C.welfare L s h < C.welfare L s' b - k s' b) : C.Superior F L := by
  classical
  refine BareAnyTwo.superiorP_of_net (S := insert h P) (u := C.welfare F) (v := C.welfare L) H.same H.borne ?_
  rw [H.net]
  rcases hs with hs | ⟨s, hg, hlow⟩
  · exact Or.inl (sub_pos.2 hs)
  · refine Or.inr ⟨sub_nonneg.2 hc, s, h, Finset.mem_insert_self _ _, by rw [H.human]; linarith, fun s' b' hb' => ?_⟩
    obtain ⟨hP, hk⟩ := H.loser hb'
    rw [H.payer s' b' hP]; exact hlow s' b' hP hk

theorem relief_not_justified (H : Relief L F P h g k) (hF : F ∈ C.feasible)
    (hc : ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b ≤ ∑ s ∈ C.states, C.prob s * (C.chance h * g s))
    (hs : ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b < ∑ s ∈ C.states, C.prob s * (C.chance h * g s) ∨
      ∃ s, 0 < g s ∧ ∀ s', ∀ b ∈ P, 0 < k s' b → C.welfare L s h < C.welfare L s' b - k s' b) : ¬ C.Justified L :=
  not_justified_of_superior hF (relief_superior H hc hs)

theorem relief_not_superior (H : Relief L F P h g k)
    (hc : ∑ s ∈ C.states, C.prob s * (C.chance h * g s) < ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b) :
    ¬ C.Superior F L := by
  classical
  refine BareAnyTwo.not_superior_of_net_neg (S := insert h P) H.same ?_
  rw [H.net]; linarith

theorem public_money_iff {lam u : ℝ} {d : C.State → ℝ} (H : Relief L F P h (fun s => u + d s) k)
    (hk : ∀ s, ∑ b ∈ P, C.chance b * k s b = lam * (C.chance h * u)) :
    C.Prefers F L ↔ (lam - 1) * u * ∑ s ∈ C.states, C.prob s ≤ ∑ s ∈ C.states, C.prob s * d s := by
  rw [relief_prefers_iff H]
  have e1 : ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b =
      C.chance h * (lam * u * ∑ s ∈ C.states, C.prob s) := by
    simp only [hk]; rw [← Finset.sum_mul]; ring
  have e2 : ∑ s ∈ C.states, C.prob s * (C.chance h * (u + d s)) =
      C.chance h * (u * ∑ s ∈ C.states, C.prob s + ∑ s ∈ C.states, C.prob s * d s) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, mul_le_mul_iff_right₀ (C.chance_pos h)]
  constructor <;> intro h1 <;> linarith

theorem holder_pays {y : W.Being} {w : C.State → ℝ} (H : Relief L F {y} h w fun s _ => w s) (hF : F ∈ C.feasible)
    (hch : C.chance y ≤ C.chance h)
    (hs : ∃ s, 0 < w s ∧ ∀ s', 0 < w s' → C.welfare L s h < C.welfare L s' y - w s') : ¬ C.Justified L := by
  refine relief_not_justified H hF ?_ (Or.inr ?_)
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    rw [Finset.sum_singleton]; exact mul_le_mul_of_nonneg_right hch (H.gain s)
  · obtain ⟨s, h1, h2⟩ := hs
    exact ⟨s, h1, fun s' b hb hk => by rw [Finset.mem_singleton.1 hb]; exact h2 s' hk⟩

def Below (L : C.Law) (P : Finset W.Being) (h : W.Being) (g : C.State → ℝ) (k : C.State → W.Being → ℝ) : Prop :=
  ∀ s s', ∀ b ∈ P, 0 < g s → 0 < k s' b →
    C.welfare L s' b - k s' b ≤ C.welfare L s h ∧ C.welfare L s' b ≤ C.welfare L s h + g s

theorem holding_prefers_iff (hout : h ∉ P) (hh : ∀ s, C.welfare F s h = C.welfare L s h + g s)
    (hp : ∀ s, ∀ b ∈ P, C.welfare F s b = C.welfare L s b - k s b)
    (hr : ∀ s b, b ≠ h → b ∉ P → C.welfare F s b = C.welfare L s b) (hg : ∀ s, 0 ≤ g s) (hk : ∀ s, ∀ b ∈ P, 0 ≤ k s b)
    (hb : Below L P h g k) : C.Prefers L F ↔
      ∑ s ∈ C.states, C.prob s * (C.chance h * g s) ≤ ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b := by
  classical
  have hsame : ∀ s b, b ∉ insert h P → C.welfare L s b = C.welfare F s b := fun s b hb' => by
    rw [Finset.mem_insert, not_or] at hb'; exact (hr s b hb'.1 hb'.2).symm
  have lo : ∀ s b, C.welfare F s b < C.welfare L s b → b ∈ P ∧ 0 < k s b := fun s b hlt => by
    by_cases e : b = h
    · subst e; rw [hh] at hlt; linarith [hg s]
    · by_cases hP : b ∈ P
      · rw [hp s b hP] at hlt; exact ⟨hP, by linarith⟩
      · rw [hr s b e hP] at hlt; exact absurd hlt (lt_irrefl _)
  have gn : ∀ s b, C.welfare L s b < C.welfare F s b → b = h ∧ 0 < g s := fun s b hlt => by
    by_cases e : b = h
    · subst e; rw [hh] at hlt; exact ⟨rfl, by linarith⟩
    · by_cases hP : b ∈ P
      · rw [hp s b hP] at hlt; linarith [hk s b hP]
      · rw [hr s b e hP] at hlt; exact absurd hlt (lt_irrefl _)
  have hB : BareAnyTwo.Borne (C := C) (C.welfare L) (C.welfare F) := by
    intro s b s' b' h1 h2
    obtain ⟨hP, hk'⟩ := lo s b h1
    obtain ⟨rfl, hg'⟩ := gn s' b' h2
    have := hb s' s b hP hg' hk'
    rw [hp s b hP, hh]; exact this
  rw [BareAnyTwo.prefers_iff_net (S := insert h P) hsame hB]
  have e : BareAnyTwo.net C (insert h P) (C.welfare L) (C.welfare F) =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b - ∑ s ∈ C.states, C.prob s * (C.chance h * g s) := by
    unfold BareAnyTwo.net
    rw [Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [Finset.sum_insert hout, hh, Finset.mul_sum]
    have e : ∑ b ∈ P, C.prob s * C.chance b * (C.welfare L s b - C.welfare F s b) =
        ∑ b ∈ P, C.prob s * (C.chance b * k s b) :=
      Finset.sum_congr rfl fun b hb => by rw [hp s b hb]; ring
    rw [e]; ring
  rw [e, sub_nonneg]

end Relief

def MoneyAnswer (C : Contract W) (L : C.Law) : Prop :=
  (∃ F ∈ C.feasible, ∃ go c z, C.welfare F = exitProfile (C.welfare L) go c z ∧
    ∃ s, C.welfare L s (z s) < go s (z s) - c s) ∨
  ∃ F ∈ C.feasible, ∃ P h g k, Relief L F P h g k ∧
    ∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b ≤ ∑ s ∈ C.states, C.prob s * (C.chance h * g s) ∧
    (∑ s ∈ C.states, C.prob s * ∑ b ∈ P, C.chance b * k s b < ∑ s ∈ C.states, C.prob s * (C.chance h * g s) ∨
      ∃ s, 0 < g s ∧ ∀ s', ∀ b ∈ P, 0 < k s' b → C.welfare L s h < C.welfare L s' b - k s' b)

theorem not_justified_of_moneyAnswer (h : MoneyAnswer C L) : ¬ C.Justified L := by
  rcases h with ⟨F, hF, go, c, z, hw, hs⟩ | ⟨F, hF, P, h, g, k, H, hc, hs⟩
  · exact not_justified_of_superior hF ((exit_superior_iff hw).2 hs)
  · exact relief_not_justified H hF hc hs

theorem np_of_claims (σ : HoldMap C) (h : ∀ L ∈ C.feasible, Owned σ L → ∃ F ∈ C.feasible, ∃ go c z,
    C.welfare F = exitProfile (C.welfare L) go c z ∧ ∃ s, C.welfare L s (z s) < go s (z s) - c s) :
    ∀ L, C.Justified L → Respects σ L := fun L hj => (respects_iff σ).2 fun ho =>
  not_justified_of_moneyAnswer (Or.inl (h L hj.1 ho)) hj

theorem np_of_moneyAnswers (σ : HoldMap C) (h : ∀ L ∈ C.feasible, Owned σ L → MoneyAnswer C L) :
    (∀ L, C.Justified L → Respects σ L) ∧
      (C.feasible.Finite → ∀ L, (limitNP σ).Justified L ↔ C.Justified L) := by
  have key : ∀ L, C.Justified L → Respects σ L := fun L hj =>
    (respects_iff σ).2 fun ho => not_justified_of_moneyAnswer (h L hj.1 ho) hj
  exact ⟨key, fun hfin L => idle_of_rejected σ hfin (fun l hl => (respects_iff σ).1 (key l hl)) L⟩

theorem no_money_answer (hj : C.Justified L) : ¬ MoneyAnswer C L := fun h => not_justified_of_moneyAnswer h hj

open Lex.Checks.TwoOffices (world)
open SmallTable (mk)

inductive S3 | sale | none | exit
  deriving DecidableEq

def fr (l : S3) (b : Fin 5) : Prop := l ≠ .sale ∨ b ≠ 2

theorem free_ok {w : S3 → Fin 3 → Fin 5 → ℝ} {l : S3} (hl : l ≠ .sale) (compt : (mk w fr).State → world.Being → Prop) :
    FreedomTest (mk w fr) compt l := freedomTest_of_free _ fun _ _ => Or.inl hl

theorem sale_curtails {w : S3 → Fin 3 → Fin 5 → ℝ} : ¬ (mk w fr).free S3.sale (2 : Fin 5) () := by
  rintro (h | h)
  · exact h rfl
  · exact h rfl

theorem sale_lift {w : S3 → Fin 3 → Fin 5 → ℝ} : ExactLift (mk w fr) S3.sale (2 : Fin 5) () S3.exit := by
  refine ⟨Or.inl (by decide), fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl⟩
  exact iff_of_true (Or.inl (by decide)) (Or.inr fun e => hn ⟨e, rfl⟩)

theorem table_beats {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop} {a b : Law}
    (h1 : ∀ s c, w b s c ≤ w a s c) (h2 : ∃ s c, w b s c < w a s c) : ¬ (mk w free).Justified b := fun hj =>
  hj.2 a (Set.mem_univ _) (superiorP_of_le (C := mk w free) (w := w a) (w' := w b) h1 h2)

theorem table_superior {Law : Type} {w : Law → Fin 3 → Fin 5 → ℝ} {fr : Law → Fin 5 → Prop} {a b : Law}
    (h : ∀ c, ∑ s, ∑ d, min (w b s d) c ≤ ∑ s, ∑ d, min (w a s d) c) (h' : ∑ s, ∑ d, w b s d < ∑ s, ∑ d, w a s d) :
    (mk w fr).Superior a b := by
  have hw : FiniteLots.Weak (univ : Finset (Fin 3 × Fin 5)) (fun _ => 1) (fun j => w a j.1 j.2) (fun j => w b j.1 j.2) :=
    FiniteLots.weak_iff_caps.2 fun c => by
      simp only [one_mul, Fintype.sum_prod_type]; exact h c
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [SmallTable.value_eq, SmallTable.value_eq]
    have := hw φ hφ
    simpa only [one_mul, Fintype.sum_prod_type] using this
  · rw [SmallTable.value_eq, SmallTable.value_eq]; exact h'

namespace Sale

noncomputable def w (l : S3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .none => (![9, -8, -8, 0, 0] : Fin 5 → ℝ) b
  | _ => (![8, -5, -6, 0, 0] : Fin 5 → ℝ) b

noncomputable abbrev cS : Contract world := mk w fr

theorem exit_is_claim : cS.welfare S3.exit =
    exitProfile (cS.welfare S3.sale) (cS.welfare S3.none) (fun _ => 0) (fun _ => (2 : Fin 5)) := by
  rw [exit_eq]
  · rfl
  · intro s; show ¬ w .sale s 2 < w .none s 2 - 0
    norm_num [w]

theorem not_justified_none : ¬ cS.Justified S3.none := by
  intro hj
  have : cS.Superior S3.sale S3.none := by
    refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [SmallTable.value_eq, SmallTable.value_eq]
      simp only [w, Fin.sum_univ_five, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : φ 9 - φ 8 ≤ φ (-5) - φ (-6) := chooser_incr hφ (by norm_num) (by norm_num) (by norm_num)
      have h2 : φ (-8) ≤ φ (-6) := hφ.1 (by norm_num)
      linarith
    · rw [SmallTable.value_eq, SmallTable.value_eq]
      norm_num [w, Fin.sum_univ_five, Fin.sum_univ_three]
  exact hj.2 _ (Set.mem_univ _) this

theorem kept_iff (compt : cS.State → world.Being → Prop) (t : ℝ) (l : S3) :
    (l : cS.Law) ∈ OrderOfDecision cS id {l | cS.Justified l} compt t ↔ l = .exit := by
  have hns : (S3.sale : cS.Law) ∉ OrderOfDecision cS id {l | cS.Justified l} compt t :=
    claim_not_kept sale_curtails (Set.mem_univ _) sale_lift exit_is_claim (free_ok (by decide) compt)
      (fun _ _ => le_rfl) fun _ => SmallTable.rights _
  have hnn : (S3.none : cS.Law) ∉ OrderOfDecision cS id {l | cS.Justified l} compt t := fun h => not_justified_none h.1
  constructor
  · intro h
    cases l
    · exact absurd h hns
    · exact absurd h hnn
    · rfl
  · rintro rfl
    have hns' : ∀ k : S3, ¬ cS.Superior k S3.exit := by
      intro k
      cases k
      · exact superior_irrefl (C := cS) S3.exit
      · rintro ⟨hp, -⟩
        obtain ⟨T, hT⟩ := hp.exists
        have := hT id chooser_id
        rw [SmallTable.value_eq, SmallTable.value_eq] at this
        norm_num [w, Fin.sum_univ_five, Fin.sum_univ_three] at this
      · exact superior_irrefl _
    refine ⟨⟨Set.mem_univ _, fun k _ => hns' k⟩, fun k hk hd => ?_⟩
    obtain ⟨-, Q, hQ, h1, h2⟩ := hd
    have hk' : cS.welfare k = cS.welfare S3.exit := by
      change S3 at k
      cases k
      · rfl
      · exact absurd hk not_justified_none
      · rfl
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · refine h2 fun m hm hs => ?_
      have hm' : negS cS m = negS cS S3.exit := by
        change S3 at m
        cases m
        · rfl
        · exact absurd hm not_justified_none
        · rfl
      rw [show id (negS cS m) = id (negS cS S3.exit) from congrArg id hm'] at hs
      exact absurd hs (CoreOD.superiorP_irrefl _)
    · exact h2 (free_ok (by decide) compt)
    · exact h2 (SmallTable.rights _)
    · exact h2 fun s b => by have := h1 s b; rwa [hk'] at this

end Sale

namespace SmallLoss

noncomputable def w (l : S3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .sale => (![7, 2, 35 / 4, 9, 9] : Fin 5 → ℝ) b
  | .none => (![9, 0, 9, 9, 9] : Fin 5 → ℝ) b
  | .exit => (![7, 2, 9, 9, 9] : Fin 5 → ℝ) b

theorem not_justified : ¬ (mk w fr).Justified S3.sale := by
  refine table_beats (a := S3.exit) (fun s b => ?_) ⟨0, 2, by norm_num [w]⟩
  fin_cases b <;> norm_num [w]

example : ∀ L, (mk w fr).Justified L → Respects (NoProperty.Example.held {S3.sale} w fr) L := by
  refine np_of_claims _ fun L _ ho => ?_
  have hL : (L : S3) = .sale := by
    by_contra hne
    exact (respects_iff _).1 (NoProperty.Example.held_respects.2 fun h => hne h) ho
  subst hL
  refine ⟨S3.exit, Set.mem_univ _, w .exit, fun _ => 0, fun _ => (2 : Fin 5), ?_, (0 : Fin 3), ?_⟩
  · funext s b
    change Fin 5 at b
    show w .exit s b = exitProfile (w .sale) (w .exit) (fun _ => 0) (fun _ => (2 : Fin 5)) s b
    unfold exitProfile
    fin_cases b <;> norm_num [w]
  · show w .sale 0 2 < w .exit 0 2 - 0; norm_num [w]

end SmallLoss

inductive L4 | hold | leave | pay | money
  deriving DecidableEq

def fr4 (l : L4) (b : Fin 5) : Prop := l ≠ .hold ∨ b ≠ 2

def bound (w : L4 → Fin 3 → Fin 5 → ℝ) : HoldMap (mk w fr4) where
  holds l b := {p | (l : L4) = .hold ∧ (b : Fin 5) = 2 ∧ p = Arrangement.lifelongLaborDraft.hold}
  holds_without _ _ _ _ h := h

theorem bound_owned (w : L4 → Fin 3 → Fin 5 → ℝ) (l : L4) : Owned (bound w) l ↔ l = .hold :=
  ⟨fun ⟨_, _, hp, _⟩ => hp.1, fun h => ⟨(2 : Fin 5), _, ⟨h, rfl, rfl⟩, rfl⟩⟩

namespace Gifted

noncomputable def w (l : L4) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .hold => if b = 2 then (if s = 0 then 2 else 3) else 15 / 4
  | .leave => if b = 2 then 9 else 0
  | .pay => if b = 2 then 9 else 2
  | .money => if b = 2 then 7 else 1 / 2

noncomputable abbrev cG : Contract world := mk w fr4

noncomputable def lev : L4 → ℝ × ℝ
  | .hold => (0, 0)
  | .leave => (0, 9)
  | .pay => (2, 9)
  | .money => (1 / 2, 7)

theorem value_hold (T : ℕ) (φ : ℝ → ℝ) : cG.value T φ L4.hold = 12 * φ (15 / 4) + 2 * φ 3 + 1 * φ 2 := by
  rw [SmallTable.value_eq]
  simp [w, Fin.sum_univ_three, Fin.sum_univ_five]; ring

theorem value_other {l : L4} (hl : l ≠ .hold) (T : ℕ) (φ : ℝ → ℝ) :
    cG.value T φ l = 12 * φ (lev l).1 + 2 * φ (lev l).2 + 1 * φ (lev l).2 := by
  rw [SmallTable.value_eq]
  cases l
  · exact absurd rfl hl
  all_goals simp [w, lev, Fin.sum_univ_five]; ring

theorem caps {l : L4} (hl : l ≠ .hold) (c : ℝ) : 12 * min (lev l).1 c + 2 * min (lev l).2 c + 1 * min (lev l).2 c ≤
    12 * min (15 / 4) c + 2 * min 3 c + 1 * min 2 c := by
  cases l
  · exact absurd rfl hl
  all_goals
    simp only [lev, min_def]
    split_ifs <;> linarith

theorem hold_superior {l : L4} (hl : l ≠ .hold) : cG.Superior L4.hold l := by
  have hweak : FiniteLots.Weak (univ : Finset (Fin 3)) ![12, 2, 1] ![15 / 4, 3, 2] ![(lev l).1, (lev l).2, (lev l).2] := by
    refine FiniteLots.weak_iff_caps.2 fun c => ?_
    simpa [Fin.sum_univ_three] using caps hl c
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [value_hold, value_other hl]
    simpa [Fin.sum_univ_three] using hweak φ hφ
  · rw [value_hold, value_other hl]
    cases l
    · exact absurd rfl hl
    all_goals norm_num [lev]

theorem justified_iff (l : L4) : cG.Justified l ↔ l = .hold := by
  constructor
  · intro h
    by_contra hl
    exact h.2 L4.hold (Set.mem_univ _) (hold_superior hl)
  · rintro rfl
    refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
    by_cases hk : (k : L4) = .hold
    · exact superior_irrefl _ (hk ▸ hs)
    · exact CoreOD.superiorP_irrefl (C := cG) _ (CoreOD.superiorP_trans hs (hold_superior hk))

theorem kept (compt : cG.State → world.Being → Prop) (t : ℝ) :
    OrderOfDecision cG id {l | cG.Justified l} compt t = {L4.hold} := by
  have : ({l | cG.Justified l} : Set cG.Law) = {L4.hold} := by ext l; exact justified_iff l
  rw [this]; exact FiniteLots.od_singleton _

theorem payers_below : w .pay 1 0 < w .hold 1 2 := by norm_num [w]

end Gifted

namespace Dear

noncomputable def w (l : L4) (s : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .hold => (![2, 9, if s = 0 then 3 / 2 else 2, 9, 1] : Fin 5 → ℝ) b
  | .leave => (![0, 9, 3, 9, 1] : Fin 5 → ℝ) b
  | .pay => (![2, 33 / 4, 3, 33 / 4, 1] : Fin 5 → ℝ) b
  | .money => (![2, 15 / 2, 3, 15 / 2, 1] : Fin 5 → ℝ) b

noncomputable abbrev cD : Contract world := mk w fr4

noncomputable def tot : L4 → ℝ
  | .hold => 137 / 2
  | .leave => 66
  | .pay => 135 / 2
  | .money => 63

theorem value_id (T : ℕ) (l : L4) : cD.value T id l = tot l := by
  rw [SmallTable.value_eq]
  cases l <;> norm_num [w, tot, Fin.sum_univ_three, Fin.sum_univ_five]

theorem tot_lt {l : L4} (hl : l ≠ .hold) : tot l < tot .hold := by
  cases l
  · exact absurd rfl hl
  all_goals norm_num [tot]

theorem w_nonneg (l : L4) (s : Fin 3) (b : Fin 5) : 0 ≤ w l s b := by
  cases l <;> fin_cases s <;> fin_cases b <;> norm_num [w]

theorem justified_hold : cD.Justified L4.hold := by
  refine ⟨Set.mem_univ _, fun k _ hs => ?_⟩
  by_cases hk : (k : L4) = .hold
  · exact superior_irrefl _ (hk ▸ hs)
  · obtain ⟨T, hT⟩ := hs.1.exists
    have := hT id chooser_id
    rw [value_id, value_id] at this
    exact absurd this (not_le.2 (tot_lt hk))

theorem hold_passes_freedom (compt : cD.State → world.Being → Prop) : FreedomTest cD compt L4.hold := by
  intro b x hx k _ he
  have hb : (b : Fin 5) = 2 := by
    by_contra hb; exact hx (Or.inr hb)
  have hk : (k : L4) ≠ .hold := by
    rintro rfl; exact hx he.frees
  have hj : judged cD compt L4.hold k b = cD.welfare k := by
    funext s c
    unfold judged
    split_ifs with h
    · refine max_eq_left ?_
      have hc : (c : Fin 5) = 2 := h.1.trans hb
      show w .hold s c ≤ w k s c
      rw [hc]
      change L4 at k
      cases k
      · exact absurd rfl hk
      all_goals
        change Fin 3 at s
        fin_cases s <;> norm_num [w]
    · rfl
  rw [hj]
  exact Eventually.of_forall fun T => by
    show cD.value T id k < cD.value T id L4.hold
    rw [value_id, value_id]; exact tot_lt hk

theorem no_suffering (k l : L4) : ¬ SuperiorP cD (negS cD k) (negS cD l) := by
  rw [show negS cD k = fun _ _ => 0 from SmallTable.negS_zero (w_nonneg k),
    show negS cD l = fun _ _ => 0 from SmallTable.negS_zero (w_nonneg l)]
  exact CoreOD.superiorP_irrefl _

theorem kept (compt : cD.State → world.Being → Prop) (t : ℝ) :
    (L4.hold : cD.Law) ∈ OrderOfDecision cD id {l | cD.Justified l} compt t := by
  refine ⟨justified_hold, fun k _ hd => ?_⟩
  obtain ⟨-, Q, hQ, h1, h2⟩ := hd
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact h2 fun m _ hs => absurd hs (no_suffering m L4.hold)
  · exact h2 (hold_passes_freedom compt)
  · exact h2 (SmallTable.rights _)
  · have ht : t ≤ 1 := by
      have := h1 (0 : Fin 3) (4 : Fin 5)
      change t ≤ w k 0 4 at this
      change L4 at k
      cases k <;> norm_num [w] at this <;> exact this
    refine h2 fun s b => ht.trans ?_
    show (1 : ℝ) ≤ w .hold s b
    change Fin 3 at s; change Fin 5 at b
    fin_cases s <;> fin_cases b <;> norm_num [w]

theorem dear : (3 / 2 - 1 : ℝ) * 1 * 3 > 1 / 2 := by norm_num

end Dear

theorem np_not_derivable :
    (∃ C : Contract world, ∃ σ : HoldMap C, (∃ l, C.Justified l) ∧ ∀ l, C.Justified l → Owned σ l) ∧
    ∃ C : Contract world, ∃ σ : HoldMap C, ∃ l, Owned σ l ∧
      ∀ compt t, l ∈ OrderOfDecision C id {l | C.Justified l} compt t :=
  ⟨⟨Gifted.cG, bound Gifted.w, ⟨L4.hold, (Gifted.justified_iff _).2 rfl⟩,
      fun l hl => (bound_owned Gifted.w l).2 ((Gifted.justified_iff l).1 hl)⟩,
    ⟨Dear.cD, bound Dear.w, L4.hold, (bound_owned Dear.w _).2 rfl, fun compt t => Dear.kept compt t⟩⟩

section Kinds

noncomputable abbrev cK (u go : Fin 3 → Fin 5 → ℝ) (c : Fin 3 → ℝ) (z : Fin 3 → Fin 5) : Contract world :=
  mk fun l : Bool => if l then exitProfile u go c z else u

theorem kind_rejected {u go : Fin 3 → Fin 5 → ℝ} {c : Fin 3 → ℝ} {z : Fin 3 → Fin 5} (h : ∃ s, u s (z s) < go s (z s) - c s) :
    ¬ (cK u go c z).Justified false := fun hj =>
  hj.2 true (Set.mem_univ _) ((exit_superior_iff (C := cK u go c z) (L := false) (F := true) (go := go) (c := c) (z := z)
    (by rfl)).2 h)

example : ¬ (cK (fun s => ![9, 5, if s = 0 then -4 else 1, 5, 5]) (fun _ => ![7, 5, 5, 5, 5]) (fun _ => 2)
    (fun _ => 2)).Justified false := kind_rejected ⟨0, by norm_num⟩

example : ¬ (cK (fun s => ![6, 3, if s = 0 then -5 else 4, 5, 5]) (fun _ => ![5, 3, 4, 5, 5]) (fun _ => 1)
    (fun _ => 2)).Justified false := kind_rejected ⟨0, by norm_num⟩

example : ¬ (cK (fun s b => if b = ![0, 2, 4] s then 0 else 6) (fun s b => if b = ![0, 2, 4] s then 6 else 5)
    (fun _ => 4) (fun s => ![0, 2, 4] s)).Justified false := kind_rejected ⟨0, by norm_num⟩

noncomputable abbrev cR (u v : Fin 5 → ℝ) : Contract world := mk (fun (l : Bool) _ => if l then v else u) fun _ _ => True

theorem aid : Relief (C := cR ![3, 20, 2, 20, 20] ![3, 13, 9, 20, 20]) false true {(1 : Fin 5)} (2 : Fin 5)
    (fun _ => 3 + 4) fun _ _ => 7 where
  out := by decide
  human s := by show (9 : ℝ) = 2 + (3 + 4); norm_num
  payer s b hb := by rw [Finset.mem_singleton.1 hb]; show (13 : ℝ) = 20 - 7; norm_num
  rest s b h1 h2 := by
    change Fin 5 at b
    fin_cases b
    · rfl
    · exact absurd (Finset.mem_singleton_self _) h2
    · exact absurd rfl h1
    · rfl
    · rfl
  gain s := by norm_num
  pay s b _ := by norm_num
  above s s' b hb _ _ := by
    rw [Finset.mem_singleton.1 hb]
    exact ⟨show (2 : ℝ) ≤ 20 - 7 by norm_num, show (2 : ℝ) + (3 + 4) ≤ 20 by norm_num⟩

example : ¬ (cR ![3, 20, 2, 20, 20] ![3, 13, 9, 20, 20]).Justified false := by
  refine relief_not_justified aid (Set.mem_univ _) ?_ (Or.inr ⟨(0 : Fin 3), by norm_num, fun s' b hb _ => ?_⟩)
  · show ∑ _s : Fin 3, (1 : ℝ) * ∑ _b ∈ ({1} : Finset (Fin 5)), (1 : ℝ) * 7 ≤ ∑ _s : Fin 3, (1 : ℝ) * (1 * (3 + 4))
    norm_num
  · rw [Finset.mem_singleton.1 hb]; show (2 : ℝ) < 20 - 7; norm_num

example : (cR ![3, 20, 2, 20, 20] ![3, 13, 9, 20, 20]).Prefers true false := by
  refine (public_money_iff (lam := 7 / 3) (u := 3) (d := fun _ => 4) aid fun s => ?_).2 ?_
  · show ∑ _b ∈ ({1} : Finset (Fin 5)), (1 : ℝ) * 7 = 7 / 3 * (1 * 3); norm_num
  · show (7 / 3 - 1 : ℝ) * 3 * ∑ _s : Fin 3, (1 : ℝ) ≤ ∑ _s : Fin 3, (1 : ℝ) * 4; norm_num

example : ¬ (cR ![9, 5, 2, 5, 5] ![7, 5, 4, 5, 5]).Justified false := by
  refine holder_pays (F := true) (h := (2 : Fin 5)) (y := (0 : Fin 5)) (w := fun _ => 2) ?_ (Set.mem_univ _) le_rfl
    ⟨(0 : Fin 3), by norm_num, fun _ _ => show (2 : ℝ) < 9 - 2 by norm_num⟩
  refine ⟨by decide, fun s => show (4 : ℝ) = 2 + 2 by norm_num, fun s b hb => ?_, fun s b h1 h2 => ?_, fun s => by norm_num,
    fun s b _ => by norm_num, fun s s' b hb _ _ => ?_⟩
  · rw [Finset.mem_singleton.1 hb]; show (7 : ℝ) = 9 - 2; norm_num
  · change Fin 5 at b
    fin_cases b
    · exact absurd (Finset.mem_singleton_self _) h2
    · rfl
    · exact absurd rfl h1
    · rfl
    · rfl
  · rw [Finset.mem_singleton.1 hb]
    exact ⟨show (2 : ℝ) ≤ 9 - 2 by norm_num, show (2 : ℝ) + 2 ≤ 9 by norm_num⟩

example : (cR ![3, 3, 2, 3, 20] ![0, 0, 9, 0, 20]).Prefers false true := by
  refine (holding_prefers_iff (P := ({0, 1, 3} : Finset (Fin 5))) (h := (2 : Fin 5)) (g := fun _ => 7)
    (k := fun _ _ => 3) (by decide) (fun s => show (9 : ℝ) = 2 + 7 by norm_num) (fun s b hb => ?_) (fun s b h1 h2 => ?_)
    (fun s => by norm_num) (fun s b _ => by norm_num) fun s s' b hb _ _ => ?_).2 ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> exact show (0 : ℝ) = 3 - 3 by norm_num
  · change Fin 5 at b
    fin_cases b
    · exact absurd (by decide) h2
    · exact absurd (by decide) h2
    · exact absurd rfl h1
    · exact absurd (by decide) h2
    · rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;>
      exact ⟨show (3 : ℝ) - 3 ≤ 2 by norm_num, show (3 : ℝ) ≤ 2 + 7 by norm_num⟩
  · show ∑ _s : Fin 3, (1 : ℝ) * (1 * 7) ≤ ∑ _s : Fin 3, (1 : ℝ) * ∑ _b ∈ ({0, 1, 3} : Finset (Fin 5)), (1 : ℝ) * 3
    norm_num [Finset.sum_const]

end Kinds

#print axioms exit_superior_iff
#print axioms exit_superiorAPG
#print axioms not_justified_of_struck
#print axioms claim_not_kept
#print axioms freedom_clause_iff
#print axioms relief_prefers_iff
#print axioms public_money_iff
#print axioms holder_pays
#print axioms holding_prefers_iff
#print axioms np_of_claims
#print axioms np_of_moneyAnswers
#print axioms no_money_answer
#print axioms relief_not_justified
#print axioms relief_not_superior
#print axioms Gifted.kept
#print axioms Dear.kept
#print axioms Sale.kept_iff
#print axioms SmallLoss.not_justified
#print axioms np_not_derivable

end Lex.BareProperty
