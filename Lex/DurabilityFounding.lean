import Lex.InstitutionChoice
import Lex.Durability

noncomputable section

open Classical

namespace Lex
namespace DurabilityFounding

section Tests

variable {α ι : Type*} [Fintype ι]

open InstitutionChoice

theorem all_passK_iff (J : Set α) (pass : α → Finset ι) (K : Finset ι) :
    (∀ l, Perm J pass l → K ⊆ pass l) ↔
      ∀ l ∈ J, ¬ K ⊆ pass l → ∃ l' ∈ J, K ⊆ pass l' ∧ pass l ⊂ pass l' := by
  constructor
  · intro hall l hl hK
    obtain ⟨l', hl', hsub, hp⟩ := exists_perm_superset J pass l hl
    have hK' := hall l' hp
    refine ⟨l', hl', hK', Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => hK ?_⟩⟩
    rw [he]; exact hK'
  · intro hcrit l hp
    by_contra hK
    obtain ⟨l', hl', _, hss⟩ := hcrit l hp.1 hK
    exact hp.2 l' hl' hss

end Tests

section Plans

variable {M β ι : Type*} [Fintype M] [Fintype ι] [DecidableEq ι]

def passV (q : β → M → Finset ι) (x : β) : Finset (M × ι) :=
  Finset.univ.filter fun mt => mt.2 ∈ q x mt.1

def passB (q : β → M → Finset ι) (fl : ι) (x : β) : Finset (Option (M × ι)) :=
  ((Finset.univ.filter fun mt : M × ι => mt.2 ≠ fl ∧ mt.2 ∈ q x mt.1).map Function.Embedding.some) ∪
    (if ∀ m, fl ∈ q x m then {none} else ∅)

def FE (q : β → M → Finset ι) (fl : ι) (x : β) : Prop := ∀ m, fl ∈ q x m

def KV (fl : ι) : Finset (M × ι) := Finset.univ.filter fun mt => mt.2 = fl

theorem KV_sub_iff (q : β → M → Finset ι) (fl : ι) (x : β) : KV fl ⊆ passV q x ↔ FE q fl x := by
  constructor
  · intro h m
    have := h (Finset.mem_filter.2 ⟨Finset.mem_univ (m, fl), rfl⟩)
    exact (Finset.mem_filter.1 this).2
  · intro h mt hmt
    obtain ⟨m, t⟩ := mt
    have ht : t = fl := (Finset.mem_filter.1 hmt).2
    subst ht
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h m⟩

theorem mem_passV {q : β → M → Finset ι} {x : β} {m : M} {t : ι} : (m, t) ∈ passV q x ↔ t ∈ q x m := by
  simp [passV]

theorem mem_passB_some {q : β → M → Finset ι} {fl : ι} {x : β} {m : M} {t : ι} :
    some (m, t) ∈ passB q fl x ↔ t ≠ fl ∧ t ∈ q x m := by
  unfold passB
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, ha, he⟩ := Finset.mem_map.1 h
      simp only [Function.Embedding.some_apply, Option.some.injEq] at he
      subst he
      exact (Finset.mem_filter.1 ha).2
    · split_ifs at h <;> simp at h
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨(m, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)

theorem none_mem_passB {q : β → M → Finset ι} {fl : ι} {x : β} : none ∈ passB q fl x ↔ FE q fl x := by
  unfold passB FE
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨a, _, he⟩ := Finset.mem_map.1 h
      simp at he
    · by_contra hc
      simp [hc] at h
  · intro h
    exact Finset.mem_union_right _ (by simp [h])

theorem outdone_iff {q : β → M → Finset ι} {fl : ι} {x y : β} (hx : ¬ FE q fl x) (hy : FE q fl y) :
    (passV q x ⊂ passV q y ↔ passB q fl x ⊂ passB q fl y) := by
  obtain ⟨m0, hm0⟩ : ∃ m, fl ∉ q x m := by
    by_contra hc; push Not at hc; exact hx hc
  have hR : passV q x ⊂ passV q y ↔ ∀ m t, t ≠ fl → t ∈ q x m → t ∈ q y m := by
    constructor
    · intro h m t _ ht
      exact mem_passV.1 (h.subset (mem_passV.2 ht))
    · intro h
      have hsub : passV q x ⊆ passV q y := by
        rintro ⟨m, t⟩ hmt
        rw [mem_passV] at hmt ⊢
        by_cases htf : t = fl
        · subst htf; exact hy m
        · exact h m t htf hmt
      exact (Finset.ssubset_iff_of_subset hsub).2 ⟨(m0, fl), mem_passV.2 (hy m0), fun h' => hm0 (mem_passV.1 h')⟩
  have hR' : passB q fl x ⊂ passB q fl y ↔ ∀ m t, t ≠ fl → t ∈ q x m → t ∈ q y m := by
    constructor
    · intro h m t htf ht
      exact (mem_passB_some.1 (h.subset (mem_passB_some.2 ⟨htf, ht⟩))).2
    · intro h
      have hsub : passB q fl x ⊆ passB q fl y := by
        intro o ho
        rcases o with _ | ⟨m, t⟩
        · exact absurd (none_mem_passB.1 ho) hx
        · obtain ⟨htf, ht⟩ := mem_passB_some.1 ho
          exact mem_passB_some.2 ⟨htf, h m t htf ht⟩
      exact (Finset.ssubset_iff_of_subset hsub).2 ⟨none, none_mem_passB.2 hy, fun h' => hx (none_mem_passB.1 h')⟩
  rw [hR, hR']

theorem bit_iff_vec (JP : Set β) (q : β → M → Finset ι) (fl : ι) :
    (∀ x, InstitutionChoice.Perm JP (passV q) x → FE q fl x) ↔
      (∀ x, InstitutionChoice.Perm JP (passB q fl) x → FE q fl x) := by
  have e1 : (∀ x, InstitutionChoice.Perm JP (passV q) x → FE q fl x) ↔
      ∀ x, InstitutionChoice.Perm JP (passV q) x → KV fl ⊆ passV q x :=
    forall_congr' fun x => imp_congr_right fun _ => (KV_sub_iff q fl x).symm
  have e2 : (∀ x, InstitutionChoice.Perm JP (passB q fl) x → FE q fl x) ↔
      ∀ x, InstitutionChoice.Perm JP (passB q fl) x → ({none} : Finset (Option (M × ι))) ⊆ passB q fl x :=
    forall_congr' fun x => imp_congr_right fun _ => by
      rw [Finset.singleton_subset_iff, none_mem_passB]
  rw [e1, e2, all_passK_iff, all_passK_iff]
  constructor
  · intro h x hx hK
    have hxF : ¬ FE q fl x := fun hF => hK (Finset.singleton_subset_iff.2 (none_mem_passB.2 hF))
    obtain ⟨y, hy, hyK, hss⟩ := h x hx (fun hK' => hxF ((KV_sub_iff q fl x).1 hK'))
    have hyF := (KV_sub_iff q fl y).1 hyK
    exact ⟨y, hy, Finset.singleton_subset_iff.2 (none_mem_passB.2 hyF), (outdone_iff hxF hyF).1 hss⟩
  · intro h x hx hK
    have hxF : ¬ FE q fl x := fun hF => hK ((KV_sub_iff q fl x).2 hF)
    obtain ⟨y, hy, hyK, hss⟩ := h x hx (fun hK' => hxF (none_mem_passB.1 (Finset.singleton_subset_iff.1 hK')))
    have hyF : FE q fl y := none_mem_passB.1 (Finset.singleton_subset_iff.1 hyK)
    exact ⟨y, hy, (KV_sub_iff q fl y).2 hyF, (outdone_iff hxF hyF).2 hss⟩

theorem lapse_of_cost (JP : Set β) (q : β → M → Finset ι) (fl : ι) {x : β} (hx : x ∈ JP) (hxF : ¬ FE q fl x)
    (hcost : ∀ y ∈ JP, FE q fl y → ∃ m t, t ∈ q x m ∧ t ∉ q y m) :
    ∃ z, InstitutionChoice.Perm JP (passV q) z ∧ ¬ FE q fl z := by
  by_contra hc
  push Not at hc
  have hall : ∀ z, InstitutionChoice.Perm JP (passV q) z → KV fl ⊆ passV q z :=
    fun z hz => (KV_sub_iff q fl z).2 (hc z hz)
  obtain ⟨y, hy, hyK, hss⟩ := (all_passK_iff JP (passV q) (KV fl)).1 hall x hx
    (fun hK => hxF ((KV_sub_iff q fl x).1 hK))
  obtain ⟨m, t, ht, hnt⟩ := hcost y hy ((KV_sub_iff q fl y).1 hyK)
  exact hnt (mem_passV.1 (hss.subset (mem_passV.2 ht)))

variable {α : Type*} [DecidableEq M]

omit [Fintype M] in

theorem plan_justified_iff (menu : M → Set α) (Wk : M → α → α → Prop) (hrefl : ∀ m l, Wk m l l) (π : M → α) :
    ((∀ m, π m ∈ menu m) ∧
        ∀ π' : M → α, (∀ m, π' m ∈ menu m) → ¬ ((∀ m, Wk m (π' m) (π m)) ∧ ∃ m, ¬ Wk m (π m) (π' m))) ↔
      ∀ m, π m ∈ menu m ∧ ∀ l ∈ menu m, ¬ (Wk m l (π m) ∧ ¬ Wk m (π m) l) := by
  constructor
  · rintro ⟨hfeas, hno⟩ m
    refine ⟨hfeas m, fun l hl ⟨hw, hs⟩ => hno (Function.update π m l) (fun m' => ?_) ⟨fun m' => ?_, m, ?_⟩⟩
    · rcases eq_or_ne m' m with rfl | h
      · simpa using hl
      · simpa [Function.update_of_ne h] using hfeas m'
    · rcases eq_or_ne m' m with rfl | h
      · simpa using hw
      · simpa [Function.update_of_ne h] using hrefl m' (π m')
    · simpa using hs
  · intro h
    refine ⟨fun m => (h m).1, fun π' hπ' ⟨hw, m, hs⟩ => (h m).2 (π' m) (hπ' m) ⟨hw m, hs⟩⟩

theorem product_guarantee (J : M → Set α) (pass : M → α → Finset ι) (fl : ι) (hne : ∀ m, (J m).Nonempty) :
    (∀ π : M → α, InstitutionChoice.Perm {π | ∀ m, π m ∈ J m} (passV fun π m => pass m (π m)) π →
        ∀ m, fl ∈ pass m (π m)) ↔
      ∀ m l, InstitutionChoice.Perm (J m) (pass m) l → fl ∈ pass m l := by
  set JP : Set (M → α) := {π | ∀ m, π m ∈ J m}
  set q : (M → α) → M → Finset ι := fun π m => pass m (π m)
  constructor
  · intro hfound m0 l hl
    by_contra hfl
    let π0 : M → α := fun m => (hne m).some
    let π : M → α := Function.update π0 m0 l
    have hπ : π ∈ JP := by
      intro m
      rcases eq_or_ne m m0 with rfl | h
      · simpa [π] using hl.1
      · simpa [π, Function.update_of_ne h] using (hne m).some_mem
    obtain ⟨π'', hπ'', hsub, hperm⟩ := InstitutionChoice.exists_perm_superset JP (passV q) π hπ
    have hF := hfound π'' hperm m0
    have hsub0 : pass m0 l ⊆ pass m0 (π'' m0) := by
      intro t ht
      have : (m0, t) ∈ passV q π := (mem_passV (q := q)).2 (by simpa [q, π] using ht)
      simpa [q] using (mem_passV (q := q)).1 (hsub this)
    exact hl.2 (π'' m0) (hπ'' m0) ((Finset.ssubset_iff_of_subset hsub0).2 ⟨fl, hF, hfl⟩)
  · intro hper π hπ m0
    by_contra hfl
    have crit := fun m => (InstitutionChoice.all_pass_iff (J m) (pass m) fl).1 (hper m)
    let π' : M → α := fun m =>
      if h : fl ∈ pass m (π m) then π m else Classical.choose (crit m (π m) (hπ.1 m) h)
    have hspec : ∀ m (h : fl ∉ pass m (π m)), π' m = Classical.choose (crit m (π m) (hπ.1 m) h) := by
      intro m h; simp [π', h]
    have hkeep : ∀ m, fl ∈ pass m (π m) → π' m = π m := by
      intro m h; simp [π', h]
    have hπ' : π' ∈ JP := by
      intro m
      by_cases h : fl ∈ pass m (π m)
      · rw [hkeep m h]; exact hπ.1 m
      · rw [hspec m h]; exact (Classical.choose_spec (crit m (π m) (hπ.1 m) h)).1
    have hsub : ∀ m, pass m (π m) ⊆ pass m (π' m) := by
      intro m
      by_cases h : fl ∈ pass m (π m)
      · rw [hkeep m h]
      · rw [hspec m h]; exact (Classical.choose_spec (crit m (π m) (hπ.1 m) h)).2.2.subset
    have hfl' : fl ∈ pass m0 (π' m0) := by
      rw [hspec m0 hfl]; exact (Classical.choose_spec (crit m0 (π m0) (hπ.1 m0) hfl)).2.1
    have hss : passV q π ⊆ passV q π' := by
      rintro ⟨m, t⟩ hmt
      exact (mem_passV (q := q)).2 (hsub m ((mem_passV (q := q)).1 hmt))
    refine hπ.2 π' hπ' ((Finset.ssubset_iff_of_subset hss).2 ⟨(m0, fl), (mem_passV (q := q)).2 hfl', fun h => hfl ?_⟩)
    exact (mem_passV (q := q)).1 h

end Plans

section Treatment

open Durability
open Synthesis (WeakAll FailsAgainst)

def T1 : Finset Variant := {((0 : ℝ), (0 : ℝ)), (1, 1)}

def E1 : Finset Variant := {((1 / 2 : ℝ), (0 : ℝ))}

abbrev Plan := Law × Law

def Feas (π : Plan) : Prop := π.1 ∈ menu T1 ∧ π.2 ∈ menu (T1 ∪ E1)

def mw (p : ℝ) (π : Plan) : Fin 3 → ℝ := fun i => (1 - p) * welfare π.1 i + p * welfare π.2 i

def ml (p : ℝ) (π : Plan) : ℝ := (1 - p) * loss π.1 + p * loss π.2

def JF (p : ℝ) : Set Plan :=
  {π | Feas π ∧ ∀ π', Feas π' → ¬ Synthesis.Beats one (mw p π') (mw p π)}

def SuffF (p : ℝ) (π : Plan) : Prop :=
  ∀ π' ∈ JF p, ¬ FailsAgainst one (mw p π) (mw p π') ![0, 0, ml p π] ![0, 0, ml p π']

def floorF (π : Plan) : Prop := 1 ≤ g π.1 ∧ 1 ≤ g π.2

def testsF (p : ℝ) : List (Plan → Prop) := [SuffF p, fun _ => True, fun _ => True, floorF]

def PF (p : ℝ) : Set Plan := MinCascade.undom (testsF p) (JF p)

theorem dom4_iff {α : Type*} (S F : α → Prop) (a b : α) :
    MinCascade.Dom [S, fun _ => True, fun _ => True, F] a b ↔
      (S a → S b) ∧ (F a → F b) ∧ ((S b ∧ ¬ S a) ∨ (F b ∧ ¬ F a)) := by
  unfold MinCascade.Dom
  constructor
  · rintro ⟨hall, Q, hQ, hQb, hQa⟩
    refine ⟨hall _ (by simp), hall F (by simp), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hQb, hQa⟩
    · exact absurd trivial hQa
    · exact absurd trivial hQa
    · exact Or.inr ⟨hQb, hQa⟩
  · rintro ⟨hs, hf, hx⟩
    refine ⟨fun Q hQ => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · exact hs
      · exact fun _ => trivial
      · exact fun _ => trivial
      · exact hf
    · rcases hx with hx | hx
      · exact ⟨S, by simp, hx⟩
      · exact ⟨F, by simp, hx⟩

theorem inSq11 : InSq ((1 : ℝ), (1 : ℝ)) := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem sq_T1 : ∀ v ∈ T1, InSq v := (portfolio_pair inSq11).1

theorem sq_E1 : ∀ v ∈ E1, InSq v := by
  intro v hv
  rw [E1, Finset.mem_singleton] at hv
  subst hv
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem port_T1 : Portfolio T1 := portfolio_pair inSq11

theorem port_U : Portfolio (T1 ∪ E1) := portfolio_union port_T1 sq_E1

theorem best_T1 : IsBestGain T1 0 := by
  refine ⟨⟨(1, 1), by simp [T1], by simp [gain]⟩, fun v hv => ?_⟩
  simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp [gain]

theorem best_U : IsBestGain (T1 ∪ E1) (1 / 2) := by
  refine ⟨⟨(1 / 2, 0), by simp [E1], by simp [gain]⟩, fun v hv => ?_⟩
  simp only [T1, E1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with (rfl | rfl) | rfl <;> norm_num [gain]

theorem ok1 {l : Law} (hl : l ∈ menu T1) : Ok l := ok_of_mem sq_T1 hl

theorem ok2 {l : Law} (hl : l ∈ menu (T1 ∪ E1)) : Ok l := ok_of_mem port_U.1 hl

theorem J1_cases {l : Law} (hl : l ∈ J T1) :
    l = .Y ∨ l = .X ((0 : ℝ), (0 : ℝ)) ∨ l = .X ((1 : ℝ), (1 : ℝ)) ∨ l = .B := by
  rcases (mem_J_iff port_T1 best_T1 l).1 hl with h | ⟨v, hv, _, h⟩ | ⟨h, _⟩
  · exact Or.inl h
  · simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem J2_cases {l : Law} (hl : l ∈ J (T1 ∪ E1)) :
    l = .Y ∨ l = .X ((1 / 2 : ℝ), (0 : ℝ)) ∨ l = .B := by
  rcases (mem_J_iff port_U best_U l).1 hl with h | ⟨v, hv, hvd, h⟩ | ⟨h, _⟩
  · exact Or.inl h
  · simp only [T1, E1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl) | rfl
    · norm_num [gain] at hvd
    · norm_num [gain] at hvd
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem mw_up {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {π : Plan} (h1 : Ok π.1) (h2 : Ok π.2) :
    mw p π 0 ≤ mw p π 1 ∧ mw p π 1 ≤ mw p π 2 := by
  obtain ⟨a1, a2⟩ := up_of_ok h1
  obtain ⟨b1, b2⟩ := up_of_ok h2
  have q : 0 ≤ 1 - p := by linarith
  simp only [mw]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a1 q, mul_le_mul_of_nonneg_left b1 hp0]
  · nlinarith [mul_le_mul_of_nonneg_left a2 q, mul_le_mul_of_nonneg_left b2 hp0]

def m1 (p : ℝ) (π : Plan) : ℝ := (1 - p) * p1 π.1 + p * p1 π.2
def m2 (p : ℝ) (π : Plan) : ℝ := (1 - p) * p2 π.1 + p * p2 π.2
def m3 (p : ℝ) (π : Plan) : ℝ := (1 - p) * p3 π.1 + p * p3 π.2

theorem mw_pre (p : ℝ) (π : Plan) :
    mw p π 0 + mw p π 1 + mw p π 2 = m3 p π ∧ mw p π 0 + mw p π 1 = m2 p π ∧ mw p π 0 = m1 p π := by
  obtain ⟨a1, a2, a3⟩ := welfare_p π.1
  obtain ⟨b1, b2, b3⟩ := welfare_p π.2
  simp only [mw, m1, m2, m3]
  refine ⟨?_, ?_, ?_⟩
  · rw [← a3, ← b3]; ring
  · rw [← a2, ← b2]; ring
  · rw [← a1, ← b1]

theorem weak_mean {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {π π' : Plan} (h : Feas π) (h' : Feas π') :
    WeakAll one (mw p π) (mw p π') ↔ m1 p π' ≤ m1 p π ∧ m2 p π' ≤ m2 p π ∧ m3 p π' ≤ m3 p π := by
  rw [weakAll_iff (mw_up hp0 hp1 (ok1 h.1) (ok2 h.2)) (mw_up hp0 hp1 (ok1 h'.1) (ok2 h'.2))]
  obtain ⟨e3, e2, e1⟩ := mw_pre p π
  obtain ⟨f3, f2, f1⟩ := mw_pre p π'
  rw [e3, f3, e2, f2, e1, f1]

theorem JF_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {π : Plan} (h : π ∈ JF p) :
    π.1 ∈ J T1 ∧ π.2 ∈ J (T1 ∪ E1) := by
  obtain ⟨hF, hno⟩ := h
  have q : 0 < 1 - p := by linarith
  refine ⟨⟨hF.1, fun l hl hb => ?_⟩, ⟨hF.2, fun l hl hb => ?_⟩⟩
  · rw [beats_p (ok1 hl) (ok1 hF.1)] at hb
    obtain ⟨⟨h1, h2, h3⟩, hn⟩ := hb
    have hF' : Feas (l, π.2) := ⟨hl, hF.2⟩
    apply hno (l, π.2) hF'
    rw [beats_iff_weak, weak_mean hp0.le hp1.le hF' hF, weak_mean hp0.le hp1.le hF hF']
    simp only [m1, m2, m3]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1 q.le]
    · nlinarith [mul_le_mul_of_nonneg_left h2 q.le]
    · nlinarith [mul_le_mul_of_nonneg_left h3 q.le]
    · rintro ⟨k1, k2, k3⟩
      exact hn ⟨le_of_mul_le_mul_left (by linarith) q, le_of_mul_le_mul_left (by linarith) q,
        le_of_mul_le_mul_left (by linarith) q⟩
  · rw [beats_p (ok2 hl) (ok2 hF.2)] at hb
    obtain ⟨⟨h1, h2, h3⟩, hn⟩ := hb
    have hF' : Feas (π.1, l) := ⟨hF.1, hl⟩
    apply hno (π.1, l) hF'
    rw [beats_iff_weak, weak_mean hp0.le hp1.le hF' hF, weak_mean hp0.le hp1.le hF hF']
    simp only [m1, m2, m3]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hp0.le]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hp0.le]
    · rintro ⟨k1, k2, k3⟩
      exact hn ⟨le_of_mul_le_mul_left (by linarith) hp0, le_of_mul_le_mul_left (by linarith) hp0,
        le_of_mul_le_mul_left (by linarith) hp0⟩

theorem p3_le1 {l : Law} (hl : l ∈ menu T1) : p3 l ≤ 13 ∧ (l ≠ .B → p3 l < 13) := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ <;> norm_num [p3]
  simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> norm_num

theorem p3_le2 {l : Law} (hl : l ∈ menu (T1 ∪ E1)) : p3 l ≤ 13 ∧ (l ≠ .B → p3 l < 13) := by
  rcases hl with rfl | rfl | rfl | rfl | rfl | ⟨v, hv, rfl⟩ <;> norm_num [p3]
  simp only [T1, E1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with (rfl | rfl) | rfl <;> norm_num

theorem p3_B : p3 Law.B = 13 := rfl

theorem loss_B : loss Law.B = 2 := rfl

theorem feas_BB : Feas (Law.B, Law.B) := ⟨mem_menu_B _, mem_menu_B _⟩

theorem BB_mem_JF {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : (Law.B, Law.B) ∈ JF p := by
  refine ⟨feas_BB, fun π' hF' hb => ?_⟩
  rw [beats_iff_weak, weak_mean hp0.le hp1.le hF' feas_BB, weak_mean hp0.le hp1.le feas_BB hF'] at hb
  obtain ⟨⟨_, _, h3⟩, hn⟩ := hb
  simp only [m3, p3_B] at h3
  obtain ⟨a, ha⟩ := p3_le1 hF'.1
  obtain ⟨b, hb'⟩ := p3_le2 hF'.2
  have q : 0 < 1 - p := by linarith
  by_cases e1 : π'.1 = .B
  · by_cases e2 : π'.2 = .B
    · apply hn
      simp only [m1, m2, m3, e1, e2]
      exact ⟨le_refl _, le_refl _, le_refl _⟩
    · have := hb' e2; nlinarith [mul_pos hp0 (sub_pos.2 this), mul_nonneg q.le (sub_nonneg.2 a)]
  · have := ha e1; nlinarith [mul_pos q (sub_pos.2 this), mul_nonneg hp0.le (sub_nonneg.2 b)]

theorem loss_J1 {l : Law} (hl : l ∈ J T1) : 2 ≤ loss l := by
  rcases J1_cases hl with rfl | rfl | rfl | rfl <;> norm_num [loss]

theorem loss_J2 {l : Law} (hl : l ∈ J (T1 ∪ E1)) : 2 ≤ loss l := by
  rcases J2_cases hl with rfl | rfl | rfl <;> norm_num [loss]

theorem fails_mean_iff (p : ℝ) (π π' : Plan) :
    FailsAgainst one (mw p π) (mw p π') ![0, 0, ml p π] ![0, 0, ml p π'] ↔
      ml p π' < ml p π ∧ ¬ WeakAll one (mw p π) (mw p π') := by
  unfold FailsAgainst
  rw [sbeats_iff]

theorem BB_suff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : SuffF p (Law.B, Law.B) := by
  intro π' hπ' hf
  rw [fails_mean_iff] at hf
  obtain ⟨j1, j2⟩ := JF_sub hp0 hp1 hπ'
  have l1 := loss_J1 j1
  have l2 := loss_J2 j2
  have h := hf.1
  have q : 0 < 1 - p := by linarith
  simp only [ml, loss_B] at h
  nlinarith [mul_nonneg q.le (sub_nonneg.2 l1), mul_nonneg hp0.le (sub_nonneg.2 l2)]

theorem floor_not_suff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {π : Plan} (hπ : π ∈ JF p) (hfl : floorF π) :
    ¬ SuffF p π := by
  obtain ⟨j1, j2⟩ := JF_sub hp0 hp1 hπ
  have q : 0 < 1 - p := by linarith
  have hne1 : π.1 ≠ .B := fun h => by have := hfl.1; rw [h, g_B] at this; norm_num at this
  have hne2 : π.2 ≠ .B := fun h => by have := hfl.2; rw [h, g_B] at this; norm_num at this
  have hl1 : 2 ≤ loss π.1 := loss_J1 j1
  have hl2 : 5 / 2 ≤ loss π.2 := by
    rcases J2_cases j2 with h | h | h
    · rw [h]; norm_num [loss]
    · rw [h]; norm_num [loss]
    · exact absurd h hne2
  intro hS
  apply hS (Law.B, Law.B) (BB_mem_JF hp0 hp1)
  rw [fails_mean_iff, weak_mean hp0.le hp1.le hπ.1 feas_BB]
  refine ⟨?_, ?_⟩
  · simp only [ml, loss_B]
    nlinarith [mul_nonneg q.le (sub_nonneg.2 hl1), mul_nonneg hp0.le (sub_nonneg.2 hl2)]
  · rintro ⟨_, _, h3⟩
    have a := (p3_le1 hπ.1.1).2 hne1
    have b := (p3_le2 hπ.1.2).2 hne2
    simp only [m3, p3_B] at h3
    nlinarith [mul_pos q (sub_pos.2 a), mul_nonneg hp0.le (sub_nonneg.2 b.le)]

theorem present_guaranteed : Guaranteed T1 1 := (single_iff inSq11).2 ⟨le_refl _, le_refl _⟩

theorem after_not_guaranteed : ¬ Guaranteed (T1 ∪ E1) 1 := by
  rw [guaranteed_iff port_U best_U]
  rintro ⟨v, hv, hvd, h1⟩
  simp only [T1, E1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with (rfl | rfl) | rfl
  · norm_num [gain] at hvd
  · norm_num [gain] at hvd
  · norm_num at h1

theorem founding_BB {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Guaranteed T1 1 ∧ ¬ Guaranteed (T1 ∪ E1) 1 ∧ (Law.B, Law.B) ∈ PF p ∧ ¬ floorF (Law.B, Law.B) := by
  refine ⟨present_guaranteed, after_not_guaranteed, ⟨BB_mem_JF hp0 hp1, fun π hπ hdom => ?_⟩, ?_⟩
  · rw [testsF, dom4_iff] at hdom
    obtain ⟨hs, _, hx⟩ := hdom
    have hS := hs (BB_suff hp0 hp1)
    rcases hx with h | h
    · exact h.2 (BB_suff hp0 hp1)
    · exact floor_not_suff hp0 hp1 hπ h.1 hS
  · rintro ⟨h, _⟩
    rw [g_B] at h; norm_num at h

end Treatment

end DurabilityFounding
end Lex
