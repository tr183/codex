import Lex.ChooserFacts

open Finset

namespace Lex.MinChoosers

section Attitudes

variable {A L : Type*} (V : A → L → ℝ)

def Unan (l' l : L) : Prop := ∀ a, V a l ≤ V a l'

def Sup (l' l : L) : Prop := Unan V l' l ∧ ∃ a, V a l < V a l'

def mix (S : Finset A) (w : A → ℝ) (l : L) : ℝ := ∑ a ∈ S, w a * V a l

theorem mix_sub (S : Finset A) (w : A → ℝ) (l' l : L) :
    mix V S w l' - mix V S w l = ∑ a ∈ S, w a * (V a l' - V a l) := by
  simp only [mix, ← sum_sub_distrib, mul_sub]

theorem unan_iff_mix (l' l : L) :
    Unan V l' l ↔ ∀ (S : Finset A) (w : A → ℝ), (∀ a ∈ S, 0 ≤ w a) → mix V S w l ≤ mix V S w l' := by
  constructor
  · intro h S w hw
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a) (hw a ha)
  · intro h a
    have := h {a} (fun _ => 1) (by simp)
    simpa [mix] using this

theorem sup_iff_robust (l' l : L) :
    Sup V l' l ↔ Unan V l' l ∧ ∃ a₀, ∀ (S : Finset A) (w : A → ℝ), a₀ ∈ S → (∀ a ∈ S, 0 < w a) →
      mix V S w l < mix V S w l' := by
  constructor
  · rintro ⟨hu, a₀, h₀⟩
    refine ⟨hu, a₀, fun S w h₀S hw => ?_⟩
    exact sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (hu a) (hw a ha).le)
      ⟨a₀, h₀S, mul_lt_mul_of_pos_left h₀ (hw a₀ h₀S)⟩
  · rintro ⟨hu, a₀, h⟩
    refine ⟨hu, a₀, ?_⟩
    have := h {a₀} (fun _ => 1) (mem_singleton_self a₀) (by simp)
    simpa [mix] using this

theorem exists_pos_weights_neg [Fintype A] {D : A → ℝ} {a₀ : A} (h₀ : D a₀ < 0) :
    ∃ w : A → ℝ, (∀ a, 0 < w a) ∧ ∑ a, w a * D a < 0 := by
  classical
  set M := ∑ a, |D a| with hM
  have hM0 : 0 ≤ M := sum_nonneg fun a _ => abs_nonneg _
  set g := - D a₀ with hg
  have hg0 : 0 < g := by linarith
  set ε := g / (M + 1) with hε
  have hε0 : 0 < ε := div_pos hg0 (by linarith)
  refine ⟨fun a => if a = a₀ then 1 else ε, fun a => by dsimp only; split_ifs <;> linarith, ?_⟩
  have hb : ∀ a, (if a = a₀ then 1 else ε) * D a ≤ (if a = a₀ then D a₀ else 0) + ε * |D a| := by
    intro a
    split_ifs with h
    · subst h; nlinarith [abs_nonneg (D a), hε0]
    · nlinarith [le_abs_self (D a), hε0]
  have hs := sum_le_sum fun a (_ : a ∈ (univ : Finset A)) => hb a
  rw [sum_add_distrib, sum_ite_eq' univ a₀, ← mul_sum] at hs
  simp only [mem_univ, ↓reduceIte] at hs
  have hεM : ε * M < g := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

theorem weak_fullSupport_iff_unan [Fintype A] (l' l : L) :
    (∀ w : A → ℝ, (∀ a, 0 < w a) → mix V univ w l ≤ mix V univ w l') ↔ Unan V l' l := by
  constructor
  · intro h a₀
    by_contra hneg
    push Not at hneg
    obtain ⟨w, hw, hlt⟩ := exists_pos_weights_neg (D := fun a => V a l' - V a l) (a₀ := a₀) (by linarith)
    have := h w hw
    have e := mix_sub V univ w l' l
    linarith
  · intro h w hw
    exact (unan_iff_mix V l' l).1 h univ w fun a _ => (hw a).le

theorem sup_iff_fullSupport [Fintype A] [Nonempty A] (l' l : L) :
    Sup V l' l ↔ ∀ w : A → ℝ, (∀ a, 0 < w a) → mix V univ w l < mix V univ w l' := by
  constructor
  · rintro hs w hw
    obtain ⟨hu, a₀, h⟩ := (sup_iff_robust V l' l).1 hs
    exact h univ w (mem_univ a₀) fun a _ => hw a
  · intro h
    have hu : Unan V l' l := (weak_fullSupport_iff_unan V l' l).1 fun w hw => (h w hw).le
    refine ⟨hu, ?_⟩
    have h1 := h (fun _ => 1) (fun _ => one_pos)
    simp only [mix, one_mul] at h1
    obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt h1
    exact ⟨a, ha⟩

theorem unan_renorm (c d : A → ℝ) (hc : ∀ a, 0 < c a) (l' l : L) :
    Unan (fun a l => c a * V a l + d a) l' l ↔ Unan V l' l := by
  refine forall_congr' fun a => ?_
  constructor
  · intro h; exact le_of_mul_le_mul_left (by linarith) (hc a)
  · intro h; have := mul_le_mul_of_nonneg_left h (hc a).le; linarith

theorem sup_renorm (c d : A → ℝ) (hc : ∀ a, 0 < c a) (l' l : L) :
    Sup (fun a l => c a * V a l + d a) l' l ↔ Sup V l' l := by
  refine and_congr (unan_renorm V c d hc l' l) (exists_congr fun a => ?_)
  constructor
  · intro h; exact lt_of_mul_lt_mul_left (by linarith) (hc a).le
  · intro h; have := mul_lt_mul_of_pos_left h (hc a); linarith

theorem weights_flip {w₁ w₂ D₁ D₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hD₁ : 0 < D₁) (hD₂ : D₂ < 0) :
    (∃ c, 0 < c ∧ 0 < w₁ * D₁ + w₂ * (c * D₂)) ∧ (∃ c, 0 < c ∧ w₁ * D₁ + w₂ * (c * D₂) < 0) := by
  have hD₂0 : D₂ ≠ 0 := hD₂.ne
  have hw₂0 : w₂ ≠ 0 := hw₂.ne'
  have hn : 0 < w₂ * (-D₂) := mul_pos hw₂ (by linarith)
  have hp : 0 < w₁ * D₁ := mul_pos hw₁ hD₁
  refine ⟨⟨w₁ * D₁ / (2 * (w₂ * (-D₂))), div_pos hp (by linarith), ?_⟩,
    ⟨2 * (w₁ * D₁) / (w₂ * (-D₂)), div_pos (by linarith) hn, ?_⟩⟩
  · have e : w₂ * (w₁ * D₁ / (2 * (w₂ * (-D₂))) * D₂) = -(w₁ * D₁) / 2 := by
      field_simp
    rw [e]; linarith
  · have e : w₂ * (2 * (w₁ * D₁) / (w₂ * (-D₂)) * D₂) = -(2 * (w₁ * D₁)) := by
      field_simp
    rw [e]; linarith

theorem fixed_weights_flip {a₁ a₂ : A} {l' l : L} (h₁ : V a₁ l < V a₁ l') (h₂ : V a₂ l' < V a₂ l)
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    (∃ c, 0 < c ∧ w₁ * V a₁ l + w₂ * (c * V a₂ l) < w₁ * V a₁ l' + w₂ * (c * V a₂ l')) ∧
    (∃ c, 0 < c ∧ w₁ * V a₁ l' + w₂ * (c * V a₂ l') < w₁ * V a₁ l + w₂ * (c * V a₂ l)) := by
  obtain ⟨⟨c, hc, h⟩, ⟨c', hc', h'⟩⟩ :=
    weights_flip hw₁ hw₂ (sub_pos.2 h₁) (by linarith : V a₂ l' - V a₂ l < 0)
  exact ⟨⟨c, hc, by nlinarith⟩, ⟨c', hc', by nlinarith⟩⟩

end Attitudes

section Families

variable {ι : Type*}

noncomputable def ind (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

theorem ind_mono (t : ℝ) : Monotone (ind t) := by
  intro x y h
  unfold ind
  split_ifs with h1 h2 <;> norm_num
  exact h2 (h1.trans h)

theorem ind_nonneg (t x : ℝ) : 0 ≤ ind t x := by unfold ind; split_ifs <;> norm_num

noncomputable def tail (S : Finset ι) (w : ι → ℝ) (X : ι → ℝ) (t : ℝ) : ℝ := ∑ i ∈ S, w i * ind t (X i)

theorem mono_repr (φ : ℝ → ℝ) (hφ : Monotone φ) (P : Finset ℝ) :
    ∃ c : ℝ, ∃ a : ℝ → ℝ, (∀ t ∈ P, 0 ≤ a t) ∧ ∀ x ∈ P, φ x = c + ∑ t ∈ P, a t * ind t x := by
  induction P using Finset.induction_on_min with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert m Q hmQ ih =>
    obtain ⟨c, a, ha, hrep⟩ := ih
    have hmQ' : m ∉ Q := fun h => lt_irrefl m (hmQ m h)
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · refine ⟨φ m, 0, by simp, ?_⟩
      intro x hx; simp at hx; subst hx; simp
    · set q0 := Q.min' hne with hq0
      have hq0Q : q0 ∈ Q := Q.min'_mem hne
      have hq0le : ∀ t ∈ Q, q0 ≤ t := fun t ht => Q.min'_le t ht
      have hmq0 : m < q0 := hmQ q0 hq0Q
      let a' : ℝ → ℝ := fun t => if t = m then 0 else if t = q0 then φ q0 - φ m else a t
      refine ⟨φ m, a', ?_, ?_⟩
      · intro t ht
        simp only [a']
        split_ifs with h1 h2
        · exact le_refl _
        · exact sub_nonneg.2 (hφ hmq0.le)
        · rcases mem_insert.1 ht with h | h
          · exact absurd h h1
          · exact ha t h
      ·
        have hq0v : φ q0 = c + a q0 := by
          rw [hrep q0 hq0Q, ← add_sum_erase Q _ hq0Q]
          have : ∑ t ∈ Q.erase q0, a t * ind t q0 = 0 := by
            refine sum_eq_zero fun t ht => ?_
            have htq : q0 < t := lt_of_le_of_ne (hq0le t (mem_of_mem_erase ht)) (ne_of_mem_erase ht).symm
            simp [ind, not_le.2 htq]
          rw [this]; simp [ind]
        have hsplit : ∀ x, ∑ t ∈ insert m Q, a' t * ind t x =
            (φ q0 - φ m) * ind q0 x + ∑ t ∈ Q.erase q0, a t * ind t x := by
          intro x
          rw [sum_insert hmQ', ← add_sum_erase Q _ hq0Q]
          have h1 : a' m = 0 := by simp [a']
          have h2 : a' q0 = φ q0 - φ m := by simp [a', (ne_of_gt hmq0)]
          have h3 : ∑ t ∈ Q.erase q0, a' t * ind t x = ∑ t ∈ Q.erase q0, a t * ind t x := by
            refine sum_congr rfl fun t ht => ?_
            have htm : t ≠ m := fun e => hmQ' (e ▸ mem_of_mem_erase ht)
            simp [a', htm, ne_of_mem_erase ht]
          rw [h1, h2, h3]; ring
        intro x hx
        rw [hsplit x]
        rcases mem_insert.1 hx with rfl | hxQ
        · have h0 : ∑ t ∈ Q.erase q0, a t * ind t x = 0 := by
            refine sum_eq_zero fun t ht => ?_
            have : x < t := hmQ t (mem_of_mem_erase ht)
            simp [ind, not_le.2 this]
          rw [h0]; simp [ind, not_le.2 hmq0]
        · rw [hrep x hxQ, ← add_sum_erase Q _ hq0Q]
          have : ind q0 x = 1 := by simp [ind, hq0le x hxQ]
          rw [this]; linarith

theorem mono_le_iff_tail (S : Finset ι) (w X Y : ι → ℝ) :
    (∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    ∀ t, tail S w Y t ≤ tail S w X t := by
  constructor
  · intro h t; exact h _ (ind_mono t)
  · intro h φ hφ
    obtain ⟨c, a, ha, hrep⟩ := mono_repr φ hφ (S.image X ∪ S.image Y)
    have key : ∀ Z : ι → ℝ, (∀ i ∈ S, Z i ∈ S.image X ∪ S.image Y) →
        ∑ i ∈ S, w i * φ (Z i) = c * ∑ i ∈ S, w i + ∑ t ∈ S.image X ∪ S.image Y, a t * tail S w Z t := by
      intro Z hZ
      rw [sum_congr rfl fun i hi => by rw [hrep (Z i) (hZ i hi)]]
      simp only [tail, mul_add, sum_add_distrib, mul_sum]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
    rw [key X fun i hi => mem_union_left _ (mem_image_of_mem X hi),
      key Y fun i hi => mem_union_right _ (mem_image_of_mem Y hi)]
    have := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t) (ha t ht)
    linarith

theorem sum_bump (S : Finset ι) (w Z : ι → ℝ) (M t : ℝ) :
    ∑ i ∈ S, w i * (Z i + M * ind t (Z i)) = ∑ i ∈ S, w i * Z i + M * tail S w Z t := by
  simp only [tail, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem bump_strictMono (M t : ℝ) (hM : 0 ≤ M) : StrictMono fun x => x + M * ind t x := by
  intro x y h
  have := ind_mono t h.le
  nlinarith

theorem ordinal_unan_iff_tail (S : Finset ι) (w X Y : ι → ℝ) :
    (∀ ψ : ℝ → ℝ, StrictMono ψ → ∑ i ∈ S, w i * ψ (Y i) ≤ ∑ i ∈ S, w i * ψ (X i)) ↔
    ∀ t, tail S w Y t ≤ tail S w X t := by
  constructor
  · intro h t
    by_contra hlt
    push Not at hlt
    set G := |∑ i ∈ S, w i * X i - ∑ i ∈ S, w i * Y i| + 1 with hG
    set M := G / (tail S w Y t - tail S w X t) with hMdef
    have hd : 0 < tail S w Y t - tail S w X t := by linarith
    have hM : 0 < M := div_pos (by positivity) hd
    have hMd : M * (tail S w Y t - tail S w X t) = G := div_mul_cancel₀ _ hd.ne'
    have := h _ (bump_strictMono M t hM.le)
    rw [sum_bump, sum_bump] at this
    have habs := le_abs_self (∑ i ∈ S, w i * X i - ∑ i ∈ S, w i * Y i)
    nlinarith
  · intro h ψ hψ
    exact (mono_le_iff_tail S w X Y).2 h ψ hψ.monotone

theorem strictMono_family_iff_mono (S : Finset ι) (w X Y : ι → ℝ) (F : (ℝ → ℝ) → Prop)
    (hlo : ∀ ψ, StrictMono ψ → F ψ) (hhi : ∀ φ, F φ → Monotone φ) :
    (∀ φ, F φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) ↔
    (∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) := by
  constructor
  · intro h
    exact (mono_le_iff_tail S w X Y).2 ((ordinal_unan_iff_tail S w X Y).1 fun ψ hψ => h ψ (hlo ψ hψ))
  · intro h φ hφ; exact h φ (hhi φ hφ)

theorem mono_unan_orderIso (S : Finset ι) (w X Y : ι → ℝ) (ψ : ℝ ≃o ℝ) :
    (∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (ψ (Y i)) ≤ ∑ i ∈ S, w i * φ (ψ (X i))) ↔
    (∀ φ : ℝ → ℝ, Monotone φ → ∑ i ∈ S, w i * φ (Y i) ≤ ∑ i ∈ S, w i * φ (X i)) := by
  constructor
  · intro h φ hφ
    have := h (φ ∘ ψ.symm) (hφ.comp ψ.symm.monotone)
    simpa using this
  · intro h φ hφ
    exact h (φ ∘ ψ) (hφ.comp ψ.monotone)

theorem dual_chooser {ψ : ℝ → ℝ} (hm : Monotone ψ) (hc : ConvexOn ℝ Set.univ ψ) : Chooser fun x => -ψ (-x) := by
  refine ⟨fun x y h => neg_le_neg (hm (neg_le_neg h)), convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hc.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : a * -x + b * -y = -(a * x + b * y) := by ring
  rw [e] at h
  linarith

theorem convex_prefers_spread {ψ : ℝ → ℝ} (hm : Monotone ψ) (hc : ConvexOn ℝ Set.univ ψ) {a b c d : ℝ}
    (hab : a ≤ b) (hac : a ≤ c) (hs : a + d = b + c) : ψ b + ψ c ≤ ψ a + ψ d := by
  have := Chooser.two_point_spread (dual_chooser hm hc) (a := -d) (b := -b) (c := -c) (d := -a)
    (by linarith) (by linarith) (by linarith)
  simp only [neg_neg] at this
  linarith

theorem spread_chooser : (∀ φ, Chooser φ → φ (-1) + φ 1 ≤ φ 0 + φ 0) ∧
    (fun x => min x 0) (-1) + (fun x => min x 0) 1 < (fun x => min x 0) 0 + (fun x => min x 0) 0 := by
  refine ⟨fun φ hφ => ?_, by norm_num⟩
  have := Chooser.jensen2 hφ (p := 1 / 2) (a := -1) (b := 1) (by norm_num) (by norm_num)
  norm_num at this
  linarith

theorem spread_split_mono :
    Monotone (fun x : ℝ => max x 0) ∧
    (fun x : ℝ => max x 0) 0 + (fun x : ℝ => max x 0) 0 < (fun x : ℝ => max x 0) (-1) + (fun x : ℝ => max x 0) 1 ∧
    Monotone (fun x : ℝ => min x 0) ∧
    (fun x : ℝ => min x 0) (-1) + (fun x : ℝ => min x 0) 1 < (fun x : ℝ => min x 0) 0 + (fun x : ℝ => min x 0) 0 := by
  refine ⟨fun x y h => max_le_max_right 0 h, by norm_num, fun x y h => min_le_min_right 0 h, by norm_num⟩

theorem affine_unan_iff (S : Finset ι) (w X Y : ι → ℝ) :
    (∀ a c : ℝ, 0 < a → ∑ i ∈ S, w i * (a * Y i + c) ≤ ∑ i ∈ S, w i * (a * X i + c)) ↔
    ∑ i ∈ S, w i * Y i ≤ ∑ i ∈ S, w i * X i := by
  have e : ∀ (Z : ι → ℝ) (a c : ℝ), ∑ i ∈ S, w i * (a * Z i + c) = a * ∑ i ∈ S, w i * Z i + c * ∑ i ∈ S, w i := by
    intro Z a c
    simp only [mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  constructor
  · intro h; have := h 1 0 one_pos; simpa using this
  · intro h a c ha
    rw [e, e]
    nlinarith

theorem three_families_differ :

    (id (1 : ℝ) + id 1 < id 0 + id 3) ∧
    (min (0 : ℝ) 1 + min 3 1 < min (1 : ℝ) 1 + min 1 1) ∧

    (id (-1 : ℝ) + id 1 = id 0 + id 0) ∧
    ((∀ φ, Chooser φ → φ (-1) + φ 1 ≤ φ 0 + φ 0) ∧ min (-1 : ℝ) 0 + min 1 0 < min (0 : ℝ) 0 + min 0 0) ∧
    (max (0 : ℝ) 0 + max 0 0 < max (-1 : ℝ) 0 + max 1 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨spread_chooser.1, by norm_num⟩, by norm_num⟩

end Families

section Scale

variable {ι : Type*} [DecidableEq ι]

theorem onc_unan_iff_pareto (S : Finset ι) (w X Y : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    (∀ ψ : ι → ℝ → ℝ, (∀ i, StrictMono (ψ i)) → ∑ i ∈ S, w i * ψ i (Y i) ≤ ∑ i ∈ S, w i * ψ i (X i)) ↔
    ∀ i ∈ S, Y i ≤ X i := by
  constructor
  · intro h i₀ hi₀
    by_contra hlt
    push Not at hlt
    set G := |∑ i ∈ S, w i * X i - ∑ i ∈ S, w i * Y i| + 1 with hG
    set M := G / w i₀ with hMdef
    have hM : 0 < M := div_pos (by positivity) (hw i₀ hi₀)
    have hMw : M * w i₀ = G := div_mul_cancel₀ _ (hw i₀ hi₀).ne'
    let ψ : ι → ℝ → ℝ := fun i x => if i = i₀ then x + M * ind (Y i₀) x else x
    have hψ : ∀ i, StrictMono (ψ i) := by
      intro i
      by_cases hi : i = i₀
      · simp only [ψ, hi, ↓reduceIte]; exact bump_strictMono M _ hM.le
      · simp only [ψ, hi, ↓reduceIte]; exact strictMono_id
    have hsum : ∀ Z : ι → ℝ, ∑ i ∈ S, w i * ψ i (Z i) =
        ∑ i ∈ S, w i * Z i + w i₀ * (M * ind (Y i₀) (Z i₀)) := by
      intro Z
      rw [← add_sum_erase S _ hi₀, ← add_sum_erase S (fun i => w i * Z i) hi₀]
      have : ∑ i ∈ S.erase i₀, w i * ψ i (Z i) = ∑ i ∈ S.erase i₀, w i * Z i :=
        sum_congr rfl fun i hi => by simp [ψ, ne_of_mem_erase hi]
      rw [this]; simp only [ψ, ↓reduceIte]; ring
    have := h ψ hψ
    rw [hsum, hsum] at this
    have hY : ind (Y i₀) (Y i₀) = 1 := by simp [ind]
    have hX : ind (Y i₀) (X i₀) = 0 := by simp [ind, not_le.2 hlt]
    rw [hY, hX] at this
    have habs := le_abs_self (∑ i ∈ S, w i * X i - ∑ i ∈ S, w i * Y i)
    nlinarith
  · intro h ψ hψ
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hψ i).monotone (h i hi)) (hw i hi).le

end Scale

section Chances

variable {ι : Type*}

theorem perm_invariant_const (c : ι → ℝ) (h : ∀ σ : Equiv.Perm ι, ∀ i, c (σ i) = c i) (i j : ι) : c i = c j := by
  classical
  have := h (Equiv.swap i j) i
  rw [Equiv.swap_apply_left] at this
  exact this.symm

theorem uniform_of_perm_invariant [Fintype ι] [Nonempty ι] (c : ι → ℝ)
    (h : ∀ σ : Equiv.Perm ι, ∀ i, c (σ i) = c i) (hs : ∑ i, c i = 1) (i : ι) :
    c i = 1 / Fintype.card ι := by
  have hconst : ∀ j, c j = c i := fun j => perm_invariant_const c h j i
  have : ∑ j : ι, c j = Fintype.card ι * c i := by
    rw [sum_congr rfl fun j _ => hconst j]; simp
  rw [this] at hs
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  field_simp
  linarith

theorem no_uniform_infinite {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 1 < ∑ _n ∈ range N, ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [div_lt_iff₀ hε] at hN
  linarith

end Chances

end Lex.MinChoosers
