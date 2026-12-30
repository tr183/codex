import Lex.OrderInForce
import Lex.BareOrderDoubt
import Lex.BareRelieved
import Lex.FiniteLots

namespace Lex.PairsAcrossModels

open Contract MinCascade Filter OrderInForce

section Tests

variable {α : Type*} {P F R Q : α → Prop} {a b : α}

theorem first_kept (ha : F a) (hb : ¬ F b) : a ∈ undom [P, F, R, Q] {a, b} := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro c (rfl | hc) ⟨h, T, -, h1, h2⟩
  · exact h2 h1
  · rw [Set.mem_singleton_iff.1 hc] at h
    exact hb (h F (by simp) ha)

theorem second_iff (ha : F a) (hb : ¬ F b) (hR : R a ↔ R b) :
    b ∈ undom [P, F, R, Q] {a, b} ↔ (P b ∧ ¬ P a) ∨ (Q b ∧ ¬ Q a) := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    push Not at hc
    refine h a (Or.inl rfl) ⟨fun T hT hTb => ?_, F, by simp, ha, hb⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [hc.1 hTb, ha, hR.2 hTb, hc.2 hTb]
  · intro h
    refine ⟨Or.inr rfl, ?_⟩
    rintro c (rfl | hc) ⟨h1, T, -, h2, h3⟩
    · rcases h with ⟨p, q⟩ | ⟨p, q⟩
      · exact q (h1 P (by simp) p)
      · exact q (h1 Q (by simp) p)
    · rw [Set.mem_singleton_iff.1 hc] at h2; exact h3 h2

theorem both_free (ha : F a) (hb : F b) (hR : R a ↔ R b) :
    a ∈ undom [P, F, R, Q] {a, b} ↔ ((P a → P b) → (Q a → Q b) → (P b → P a) ∧ (Q b → Q a)) := by
  constructor
  · rintro ⟨-, h⟩ h1 h2
    by_contra hc
    have hall : ∀ T ∈ [P, F, R, Q], T a → T b := fun T hT hTa => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [h1 hTa, hb, hR.1 hTa, h2 hTa]
    refine hc ⟨fun p => ?_, fun q => ?_⟩
    · by_contra hn; exact h b (Or.inr rfl) ⟨hall, P, by simp, p, hn⟩
    · by_contra hn; exact h b (Or.inr rfl) ⟨hall, Q, by simp, q, hn⟩
  · intro h
    refine ⟨Or.inl rfl, ?_⟩
    rintro c (rfl | hc) ⟨h1, T, hT, h2, h3⟩
    · exact h3 h2
    · rw [Set.mem_singleton_iff.1 hc] at h1 h2
      obtain ⟨p, q⟩ := h (h1 P (by simp)) (h1 Q (by simp))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [h3 (p h2), h3 ha, h3 (hR.2 h2), h3 (q h2)]

end Tests

section Across

variable {W : World} {L Θ : Type*} {M : Family W L Θ} {A : Set Θ} {cap : W.Being → Prop} {Fr Ri Fl : L → Prop} {perm ban : L}

theorem order_eq (hJ : M.J A cap = {perm, ban}) :
    M.order A cap Fr Ri Fl = undom [M.Suffering A cap, Fr, Ri, Fl] {perm, ban} := by
  unfold Family.order
  rw [hJ]
  congr 1

theorem permission_kept (hJ : M.J A cap = {perm, ban}) (hp : Fr perm) (hb : ¬ Fr ban) : perm ∈ M.order A cap Fr Ri Fl := by
  rw [order_eq hJ]; exact first_kept hp hb

theorem ban_beside_iff (hJ : M.J A cap = {perm, ban}) (hp : Fr perm) (hb : ¬ Fr ban) (hR : Ri perm ↔ Ri ban) :
    ban ∈ M.order A cap Fr Ri Fl ↔
      (M.Suffering A cap ban ∧ ¬ M.Suffering A cap perm) ∨ (Fl ban ∧ ¬ Fl perm) := by
  rw [order_eq hJ]; exact second_iff hp hb hR

theorem suffering_of_not_beats {l l' : L} (hJ : M.J A cap = {l, l'}) (h : ¬ Family.Beats A (M.suff cap) l' l) :
    M.Suffering A cap l := by
  intro k hk hB
  rw [hJ] at hk
  rcases hk with rfl | hk
  · exact absurd hB Family.Beats.irrefl
  · rw [Set.mem_singleton_iff.1 hk] at hB; exact absurd hB h

theorem ban_beside_iff_floor (hJ : M.J A cap = {perm, ban}) (hp : Fr perm) (hb : ¬ Fr ban) (hR : Ri perm ↔ Ri ban)
    (hs : ¬ Family.Beats A (M.suff cap) ban perm) : ban ∈ M.order A cap Fr Ri Fl ↔ Fl ban ∧ ¬ Fl perm := by
  rw [ban_beside_iff hJ hp hb hR]
  exact ⟨fun h => h.resolve_left fun h => h.2 (suffering_of_not_beats hJ hs), Or.inr⟩

theorem both_free_across (hJ : M.J A cap = {perm, ban}) (hp : Fr perm) (hb : Fr ban) (hR : Ri perm ↔ Ri ban)
    (hs : ¬ Family.Beats A (M.suff cap) ban perm) (hs' : ¬ Family.Beats A (M.suff cap) perm ban) :
    (perm ∈ M.order A cap Fr Ri Fl ↔ (Fl ban → Fl perm)) ∧ (ban ∈ M.order A cap Fr Ri Fl ↔ (Fl perm → Fl ban)) := by
  have h1 : M.Suffering A cap perm := suffering_of_not_beats hJ hs
  have h2 : M.Suffering A cap ban := suffering_of_not_beats (hJ.trans (Set.pair_comm _ _)) hs'
  have e2 : M.order A cap Fr Ri Fl = undom [M.Suffering A cap, Fr, Ri, Fl] {ban, perm} := by rw [order_eq hJ, Set.pair_comm]
  constructor
  · rw [order_eq hJ, both_free hp hb hR]
    exact ⟨fun h hq => (h (fun _ => h2) fun _ => hq).2 hq, fun h _ _ => ⟨fun _ => h1, h⟩⟩
  · rw [e2, both_free hb hp hR.symm]
    exact ⟨fun h hq => (h (fun _ => h1) fun _ => hq).2 hq, fun h _ _ => ⟨fun _ => h2, h⟩⟩

theorem not_beaten_of_deeper {u : Family.Prof M} {l l' : L} {θ : Θ} (hθ : θ ∈ A) {s₀ : (M.C θ).State} {x₀ : W.Being}
    (h0 : u θ l' s₀ x₀ < u θ l s₀ x₀) (h : ∀ s x, u θ l s x < u θ l' s x → u θ l' s₀ x₀ < u θ l s x) :
    ¬ Family.Beats A u l' l :=
  fun hB => BareRelieved.not_prefersP_of_raised h0 h (hB.1 θ hθ)

end Across

section Preferred

variable {W : World} {C : Contract W} {bar copy : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}

theorem suff_of_prefers (h : C.Prefers bar copy) : SufferingTest C id {bar, copy} bar := by
  intro k hk _
  rcases hk with rfl | hk
  · exact Eventually.of_forall fun _ _ _ => le_rfl
  · rw [Set.mem_singleton_iff.1 hk]; exact h

theorem bar_kept (h : C.Prefers bar copy) (hF : FreedomTest C compt copy → FreedomTest C compt bar)
    (hR : RightsTest C copy → RightsTest C bar) (hq : Floor C t copy → Floor C t bar) :
    bar ∈ OrderOfDecision C id {bar, copy} compt t := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro c (rfl | hc) ⟨-, T, hT, h1, h2⟩
  · exact h2 h1
  rw [Set.mem_singleton_iff.1 hc] at h1
  rcases (PairModels.mem_odTests C).1 hT with rfl | rfl | rfl | rfl
  exacts [h2 (suff_of_prefers h), h2 (hF h1), h2 (hR h1), h2 (hq h1)]

theorem bar_alone (hs : C.Superior bar copy) (hf : C.feasible = {bar, copy}) :
    ¬ C.Justified copy ∧ OrderOfDecision C id {l | C.Justified l} compt t = {bar} := by
  have hb : bar ∈ C.feasible := by rw [hf]; exact Or.inl rfl
  have hn : ¬ C.Justified copy := fun h => h.2 bar hb hs
  refine ⟨hn, ?_⟩
  have e : {l | C.Justified l} = {bar} := by
    ext l
    constructor
    · intro hl
      have h1 : l ∈ ({bar, copy} : Set C.Law) := hf ▸ hl.1
      rcases h1 with rfl | h1
      · rfl
      · rw [Set.mem_singleton_iff.1 h1] at hl; exact absurd hl hn
    · rintro rfl
      refine ⟨hb, fun l' hl' h' => ?_⟩
      have h1 : l' ∈ ({l, copy} : Set C.Law) := hf ▸ hl'
      rcases h1 with rfl | h1
      · exact superior_irrefl _ h'
      · rw [Set.mem_singleton_iff.1 h1] at h'
        obtain ⟨φ, hφ, h2⟩ := hs.2
        obtain ⟨T, h3, h4⟩ := (h2.and h'.1).exists
        exact absurd (h4 φ hφ) (not_le.2 h3)
  rw [e]; exact FiniteLots.od_singleton _

end Preferred

end Lex.PairsAcrossModels
