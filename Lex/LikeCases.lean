import Lex.OrdinalSuffering
import Lex.GoodsAndPain

namespace Lex.LikeCases

open Finset Contract FiniteLots

variable {ι κ : Type*} {P : Finset ι} {Q : Finset κ} {a L : ι → ℝ} {hit : ι → Prop} [DecidablePred hit] {N w : ℝ} {m v c : κ → ℝ}

structure Draws (P : Finset ι) (a L : ι → ℝ) (hit : ι → Prop) [DecidablePred hit] (N : ℝ) : Prop where
  pos : 0 < N
  weight : ∀ i ∈ P, 0 ≤ a i
  low : ∀ i ∈ P, 0 ≤ L i
  high : ∀ i ∈ P, L i ≤ N
  mean : ∑ i ∈ P, a i * L i = ∑ i ∈ P, a i * if hit i then N else 0

theorem chord {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) (hN : 0 < N) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ N) :
    φ w - x * ((φ w - φ (w - N)) / N) ≤ φ (w - x) := by
  have := hφ.2 (Set.mem_univ (w - N)) (Set.mem_univ w) (div_nonneg h0 hN.le) (sub_nonneg.2 ((div_le_one hN).2 h1)) (by ring)
  simp only [smul_eq_mul] at this
  have e : x / N * (w - N) + (1 - x / N) * w = w - x := by field_simp; ring
  rw [e] at this
  have e2 : φ w - x * ((φ w - φ (w - N)) / N) = x / N * φ (w - N) + (1 - x / N) * φ w := by field_simp; ring
  rw [e2]; exact this

theorem together (h : Draws P a L hit N) (φ : ℝ → ℝ) : ∑ i ∈ P, a i * φ (w - if hit i then N else 0) =
    ∑ i ∈ P, a i * (φ w - L i * ((φ w - φ (w - N)) / N)) := by
  have hN := h.pos
  have e : ∀ i ∈ P, a i * φ (w - if hit i then N else 0) = a i * φ w - (a i * if hit i then N else 0) * ((φ w - φ (w - N)) / N) := fun i _ => by
    split_ifs
    · field_simp; ring
    · simp
  have e2 : ∑ i ∈ P, (a i * if hit i then N else 0) * ((φ w - φ (w - N)) / N) = ∑ i ∈ P, a i * L i * ((φ w - φ (w - N)) / N) := by
    rw [← sum_mul, ← h.mean, sum_mul]
  rw [sum_congr rfl e, sum_sub_distrib, e2, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem all_or_nothing_worst (h : Draws P a L hit N) : Weak P a (fun i => w - L i) (fun i => w - if hit i then N else 0) := by
  intro φ hφ
  show ∑ i ∈ P, a i * φ (w - if hit i then N else 0) ≤ _
  rw [together h]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (chord hφ.2 h.pos (h.low i hi) (h.high i hi)) (h.weight i hi)

theorem divided_strict (h : Draws P a L hit N) {i : ι} (hi : i ∈ P) (ha : 0 < a i) (h0 : 0 < L i) {x : ℝ} (hx : w - N < x) (hxi : x ≤ w - L i) :
    ∑ j ∈ P, a j * min (w - if hit j then N else 0) x < ∑ j ∈ P, a j * min (w - L j) x := by
  rw [together (φ := (min · x)) h]
  refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (chord (chooser_min x).2 h.pos (h.low j hj) (h.high j hj)) (h.weight j hj)) ⟨i, hi, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ ha
  have hN := h.pos
  show min w x - L i * ((min w x - min (w - N) x) / N) < min (w - L i) x
  rw [min_eq_right (by linarith : x ≤ w), min_eq_left hx.le, min_eq_right hxi]
  have : 0 < L i * ((x - (w - N)) / N) := mul_pos h0 (div_pos (by linarith) hN)
  linarith

theorem divided_sup (h : Draws P a L hit N) {i : ι} (hi : i ∈ P) (ha : 0 < a i) (h0 : 0 < L i) (h1 : L i < N) :
    Sup P a (fun i => w - L i) (fun i => w - if hit i then N else 0) :=
  ⟨all_or_nothing_worst h, _, chooser_min (w - L i), divided_strict h hi ha h0 (by linarith) le_rfl⟩

variable {W : World} {C : Contract W} {alike afresh : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}

structure TwoLaws (C : Contract W) (alike afresh : C.Law) (P : Finset ι) (Q : Finset κ) (a L : ι → ℝ) (hit : ι → Prop) [DecidablePred hit]
    (N w : ℝ) (m v c : κ → ℝ) : Prop extends Draws P a L hit N where
  payers : ∀ j ∈ Q, 0 ≤ m j
  cost : ∀ j ∈ Q, 0 ≤ c j
  gives : OnLots C (C.welfare afresh) (C.welfare alike) (P.disjSum Q) (Sum.elim a m) (Sum.elim (fun i => w - L i) fun j => v j - c j)
    (Sum.elim (fun i => w - if hit i then N else 0) v)
  free₁ : ∀ b x, C.free alike b x
  free₂ : ∀ b x, C.free afresh b x
  same : RightsTest C alike ↔ RightsTest C afresh

variable (R : TwoLaws C alike afresh P Q a L hit N w m v c)
include R

theorem split (paid : ∃ j ∈ Q, 0 < m j ∧ 0 < c j) {x : ℝ} (hx : w - N < x) (hQ : ∀ j ∈ Q, x ≤ v j - c j) {i : ι} (hi : i ∈ P) (ha : 0 < a i) (h0 : 0 < L i) (h1 : L i < N) :
    ¬ C.Prefers afresh alike ∧ ¬ C.Prefers alike afresh := by
  constructor
  · intro h
    have h2 := ((prefersP_iff R.gives).1 h) id chooser_id
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, id] at h2
    have h3 : ∑ i ∈ P, a i * (w - L i) = ∑ i ∈ P, a i * (w - if hit i then N else 0) := by
      simp only [mul_sub, sum_sub_distrib]; rw [R.mean]
    have h4 : ∑ j ∈ Q, m j * (v j - c j) < ∑ j ∈ Q, m j * v j := by
      obtain ⟨j, hj, hm, hc⟩ := paid
      exact sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (by linarith [R.cost j hj]) (R.payers j hj)) ⟨j, hj, mul_lt_mul_of_pos_left (by linarith) hm⟩
    linarith
  · intro h
    obtain ⟨y, hy, hyx, hyi⟩ : ∃ y, w - N < y ∧ y ≤ x ∧ y ≤ w - L i := ⟨min x (w - L i), lt_min hx (by linarith), min_le_left _ _, min_le_right _ _⟩
    have h2 := ((prefersP_iff (R.gives.symm)).1 h) _ (chooser_min y)
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr] at h2
    have h3 := divided_strict R.toDraws hi ha h0 hy hyi
    have h4 : ∑ j ∈ Q, m j * min (v j) y = ∑ j ∈ Q, m j * min (v j - c j) y := sum_congr rfl fun j hj => by
      have := hQ j hj; have := R.cost j hj
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    linarith

theorem goods_order (even : negS C alike = negS C afresh)
    (low : ∀ s b, C.welfare alike s b < C.welfare afresh s b → ∃ s' b', C.welfare afresh s' b' ≤ C.welfare alike s b) :
    ((Floor C t alike → Floor C t afresh) → OrderOfDecision C id {alike, afresh} compt t = {alike, afresh}) ∧
      (Floor C t alike → ¬ Floor C t afresh → OrderOfDecision C id {alike, afresh} compt t = {alike}) := by
  have up : Floor C t afresh → Floor C t alike := fun h s b => by
    rcases lt_or_ge (C.welfare alike s b) (C.welfare afresh s b) with h1 | h1
    · obtain ⟨s', b', h2⟩ := low s b h1
      exact (h s' b').trans h2
    · exact (h s b).trans h1
  obtain ⟨h1, h2⟩ := PairModels.plain_eq (compt := compt) (t := t) R.free₁ R.free₂ R.same even
  exact ⟨fun h => h1 ⟨h, up⟩, h2⟩

theorem suffering_order (suf : OnLots C (negS C afresh) (negS C alike) P a (fun i => 0 - L i) fun i => 0 - if hit i then N else 0) {i : ι} (hi : i ∈ P) (ha : 0 < a i) (h0 : 0 < L i)
    (h1 : L i < N) (hs : ¬ C.Prefers alike afresh) :
    ((Floor C t afresh ∨ ¬ Floor C t alike) → OrderOfDecision C id {afresh, alike} compt t = {afresh}) ∧
      (Floor C t alike → ¬ Floor C t afresh → OrderOfDecision C id {afresh, alike} compt t = {afresh, alike}) :=
  OrdinalSuffering.plain_sup R.free₂ R.same.symm ((superiorP_iff suf).2 (divided_sup R.toDraws hi ha h0 h1)) hs

omit R

namespace Example

noncomputable def loss (fresh : Bool) (s : Fin 4) : ℝ := if fresh then ![2, 1, 1, 0] s else if s < 2 then 2 else 0

theorem loss_nonneg (l : Bool) (s : Fin 4) : 0 ≤ loss l s := by
  cases l
  · simp only [loss]; split_ifs <;> norm_num at *
  · fin_cases s <;> simp [loss]

theorem loss_le (l : Bool) (s : Fin 4) : loss l s ≤ 2 := by
  cases l
  · simp only [loss]; split_ifs <;> norm_num at *
  · fin_cases s <;> norm_num [loss]

noncomputable def rest (q : ℝ) (l : Bool) (b : Fin 5) : ℝ := if b = 1 then q - (if l then 1 / 4 else 0) else 8

theorem rest_nonneg {q : ℝ} (hq : 1 / 4 ≤ q) (l : Bool) (b : Fin 5) : 0 ≤ rest q l b := by
  unfold rest; split_ifs <;> linarith

noncomputable def inGoods (q : ℝ) (hq : 1 / 4 ≤ q) : GoodsAndPain.Table Bool 2 where
  pr := fun _ => 1 / 4
  pr_pos := fun _ => by norm_num
  g := fun l s b => if b = 0 then 10 - loss l s else rest q l b
  g_nonneg := fun l s b => by
    by_cases h : b = 0
    · simp only [h, ite_true]; linarith [loss_le l s]
    · simp only [h, ite_false]; exact rest_nonneg hq l b
  p := fun _ _ _ => 0
  p_nonneg := fun _ _ _ => le_rfl

noncomputable def inPain (q : ℝ) (hq : 1 / 4 ≤ q) : GoodsAndPain.Table Bool 2 where
  pr := fun _ => 1 / 4
  pr_pos := fun _ => by norm_num
  g := fun l _ b => if b = 0 then 10 else rest q l b
  g_nonneg := fun l s b => by
    by_cases h : b = 0
    · simp only [h, ite_true]; norm_num
    · simp only [h, ite_false]; exact rest_nonneg hq l b
  p := fun l s b => if b = 0 then loss l s else 0
  p_nonneg := fun l s b => by
    by_cases h : b = 0
    · simp only [h, ite_true]; exact loss_nonneg l s
    · simp only [h, ite_false]; exact le_rfl

theorem draws : Draws (univ : Finset (Fin 4)) (fun _ => (1 / 4 : ℝ)) (loss true) (fun s : Fin 4 => s < 2) 2 :=
  ⟨by norm_num, fun _ _ => by norm_num, fun s _ => loss_nonneg true s, fun s _ => loss_le true s, by
    simp only [Fin.sum_univ_four, loss, ite_true]
    norm_num [show ¬ (2 : Fin 4) < 2 by decide, show ¬ (3 : Fin 4) < 2 by decide, show (1 : Fin 4) < 2 by decide, show (0 : Fin 4) < 2 by decide]⟩

theorem twoLaws (D : GoodsAndPain.Table Bool 2) (hfr : ∀ l b, D.fr l b) (hpr : D.pr = fun _ => 1 / 4) {q : ℝ} (h0 : ∀ l s, D.g l s 0 - D.p l s 0 = 10 - loss l s)
    (h1 : ∀ l s b, b ≠ 0 → D.g l s b - D.p l s b = rest q l b) :
    TwoLaws (GoodsAndPain.mk D) false true univ univ (fun _ => 1 / 4) (loss true) (fun s : Fin 4 => s < 2) 2 10 (fun _ : Fin 4 => 1 / 4) (fun _ => q) (fun _ => 1 / 4) := by
  refine { draws with
    payers := fun _ _ => by norm_num
    cost := fun _ _ => by norm_num
    gives := ?_
    free₁ := fun _ _ => hfr _ _
    free₂ := fun _ _ => hfr _ _
    same := iff_of_true (GoodsAndPain.rights D _) (GoodsAndPain.rights D _) }
  have h := GoodsAndPain.lots_two D (u := (GoodsAndPain.mk D).welfare true) (v := (GoodsAndPain.mk D).welfare false) fun s b hb hb' => by
    show D.g true s b - D.p true s b = D.g false s b - D.p false s b
    rw [h1 _ _ _ hb, h1 _ _ _ hb]; simp [rest, hb']
  have e1 : ∀ l s, (GoodsAndPain.mk D).welfare l s (0 : Fin 5) = 10 - loss l s := h0
  have e2 : ∀ l s, (GoodsAndPain.mk D).welfare l s (1 : Fin 5) = rest q l 1 := fun l s => h1 l s 1 (by decide)
  rw [hpr] at h
  convert h using 2
  · funext s; exact (e1 true s).symm
  · funext s; rw [e2]; simp [rest]
  · funext s; rw [e1]; simp [loss]
  · funext s; rw [e2]; simp [rest]

theorem goods_laws (q : ℝ) (hq : 1 / 4 ≤ q) : TwoLaws (GoodsAndPain.mk (inGoods q hq)) false true univ univ (fun _ => 1 / 4) (loss true) (fun s : Fin 4 => s < 2) 2 10
    (fun _ : Fin 4 => 1 / 4) (fun _ => q) (fun _ => 1 / 4) :=
  twoLaws _ (fun _ _ => trivial) rfl (fun l s => by simp [inGoods]) fun l s b hb => by simp [inGoods, hb]

theorem pain_laws (q : ℝ) (hq : 1 / 4 ≤ q) : TwoLaws (GoodsAndPain.mk (inPain q hq)) false true univ univ (fun _ => 1 / 4) (loss true) (fun s : Fin 4 => s < 2) 2 10
    (fun _ : Fin 4 => 1 / 4) (fun _ => q) (fun _ => 1 / 4) :=
  twoLaws _ (fun _ _ => trivial) rfl (fun l s => by simp [inPain]) fun l s b hb => by simp [inPain, hb]

theorem both_left (q : ℝ) (hq : 33 / 4 < q) :
    (¬ (GoodsAndPain.mk (inGoods q (by linarith))).Prefers true false ∧ ¬ (GoodsAndPain.mk (inGoods q (by linarith))).Prefers false true) ∧
      ¬ (GoodsAndPain.mk (inPain q (by linarith))).Prefers true false ∧ ¬ (GoodsAndPain.mk (inPain q (by linarith))).Prefers false true := by
  constructor
  · exact split (goods_laws q _) ⟨0, mem_univ _, by norm_num, by norm_num⟩ (x := q - 1 / 4) (by linarith) (fun _ _ => le_rfl) (mem_univ 1) (by norm_num) (by simp [loss]) (by norm_num [loss])
  · exact split (pain_laws q _) ⟨0, mem_univ _, by norm_num, by norm_num⟩ (x := q - 1 / 4) (by linarith) (fun _ _ => le_rfl) (mem_univ 1) (by norm_num) (by simp [loss]) (by norm_num [loss])

variable {compt : Fin 4 → Fin 5 → Prop}

theorem floor_goods (q : ℝ) (hq : 1 / 4 ≤ q) (l : Bool) (t : ℝ) : Floor (GoodsAndPain.mk (inGoods q hq)) t l ↔ t ≤ 8 ∧ t ≤ rest q l 1 := by
  rw [GoodsAndPain.floor_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 2; simpa [inGoods, rest] using this
    · have := h 0 1; simpa [inGoods, rest] using this
  · rintro ⟨h1, h2⟩ s b
    by_cases h : b = 0
    · subst h; simp only [inGoods, ite_true]; linarith [loss_le l s]
    · by_cases h' : b = 1
      · subst h'; simpa [inGoods] using h2
      · simpa [inGoods, h, rest, h'] using h1

theorem goods_low (q : ℝ) (hq : 1 / 4 ≤ q) : ∀ s b, (GoodsAndPain.mk (inGoods q hq)).welfare false s b < (GoodsAndPain.mk (inGoods q hq)).welfare true s b →
    ∃ s' b', (GoodsAndPain.mk (inGoods q hq)).welfare true s' b' ≤ (GoodsAndPain.mk (inGoods q hq)).welfare false s b := by
  intro s b h
  change Fin 5 at b
  refine ⟨(0 : Fin 4), (0 : Fin 5), ?_⟩
  change (inGoods q hq).g false s b - 0 < (inGoods q hq).g true s b - 0 at h
  show (inGoods q hq).g true 0 0 - 0 ≤ (inGoods q hq).g false s b - 0
  by_cases h0 : b = 0
  · subst h0
    simp only [inGoods, ite_true] at h ⊢
    have := loss_le false s
    have e : loss true 0 = 2 := by simp [loss]
    linarith
  · exfalso
    simp only [inGoods, h0, ite_false, rest] at h
    split_ifs at h <;> first | (norm_num at h; done) | (norm_num at *; linarith)

theorem goods_kept : OrderOfDecision (GoodsAndPain.mk (inGoods 10 (by norm_num))) id {false, true} compt 8 = {false, true} ∧
    OrderOfDecision (GoodsAndPain.mk (inGoods 8 (by norm_num))) id {false, true} compt 8 = {false} := by
  constructor
  · exact (goods_order (goods_laws 10 _) rfl (goods_low 10 _)).1 fun _ => (floor_goods _ _ _ _).2 ⟨le_rfl, by norm_num [rest]⟩
  · exact (goods_order (goods_laws 8 _) rfl (goods_low 8 _)).2 ((floor_goods _ _ _ _).2 ⟨le_rfl, by norm_num [rest]⟩) fun h => by
      have := ((floor_goods _ _ _ _).1 h).2; norm_num [rest] at this

theorem pain_kept {t : ℝ} (ht : t ≤ 8) : OrderOfDecision (GoodsAndPain.mk (inPain 10 (by norm_num))) id {true, false} compt t = {true} := by
  have hq : (1 / 4 : ℝ) ≤ 10 := by norm_num
  have suf := GoodsAndPain.lots_one (inPain 10 hq) (u := negS (GoodsAndPain.mk (inPain 10 hq)) true) (v := negS (GoodsAndPain.mk (inPain 10 hq)) false)
    fun s b hb => by show -(inPain 10 hq).p true s b = -(inPain 10 hq).p false s b; simp [inPain, hb]
  have e : ∀ l s, negS (GoodsAndPain.mk (inPain 10 hq)) l s (0 : Fin 5) = 0 - loss l s := fun l s => by
    show -(inPain 10 hq).p l s 0 = _; simp [inPain]
  refine (suffering_order (pain_laws 10 _) (i := (1 : Fin 4)) ?_ (mem_univ _) (by norm_num) (by simp [loss]) (by norm_num [loss]) (both_left 10 (by norm_num)).2.2).1 (Or.inl fun s b => ?_)
  · convert suf using 1
    · funext s; rfl
    · funext s; exact (e true s).symm
    · funext s; rw [e]; simp [loss]
  · change Fin 5 at b
    show t ≤ (inPain 10 hq).g true s b - (inPain 10 hq).p true s b
    by_cases h : b = 0
    · subst h; simp only [inPain, ite_true]; linarith [loss_le true s]
    · by_cases h' : b = 1
      · subst h'; norm_num [inPain, rest]; linarith
      · simp [inPain, h, h', rest]; exact ht

end Example

end Lex.LikeCases
