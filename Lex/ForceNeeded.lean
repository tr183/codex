import Lex.ForceFormula

namespace Lex.ForceNeeded

open Finset FiniteLots Contract ForceFormula

structure Ways (M α : Type*) [Fintype α] where
  sure : M → ℝ
  danger : M → ℝ
  light : M → ℝ
  loss : M → α → ℝ
  grave : Prop
  deadly : M → Prop

section General

variable {M α : Type*} [Fintype α] (D : Ways M α)

def Ways.inAll (m : M) : ℝ := ∑ a, D.loss m a

def Ways.Milder (m g : M) : Prop :=
  D.sure g ≤ D.sure m ∧ D.inAll m ≤ D.inAll g ∧ D.danger m ≤ D.danger g ∧ (D.inAll m < D.inAll g ∨ D.danger m < D.danger g)

def Ways.Needed (S : Finset M) (may : M → Prop) (g : M) : Prop :=
  (D.deadly g → D.grave) ∧ ∀ m ∈ S, may m → ¬ D.Milder m g

variable {D} {S : Finset M} {may : M → Prop}

theorem light_attack {g : M} (h : ¬ D.grave) (hg : D.deadly g) : ¬ D.Needed S may g := fun n => h (n.1 hg)

theorem grave_attack {g : M} (h : D.grave) : D.Needed S may g ↔ ∀ m ∈ S, may m → ¬ D.Milder m g := ⟨fun n => n.2, fun n => ⟨fun _ => h, n⟩⟩

theorem exists_needed {g : M} (hg : g ∈ S) (hb : ∀ m ∈ S, may m → D.deadly m → D.grave) (kg : D.deadly g → D.grave) : ∃ m ∈ S, (m = g ∨ may m) ∧ D.Needed S may m ∧ D.sure g ≤ D.sure m ∧ D.inAll m ≤ D.inAll g ∧ D.danger m ≤ D.danger g := by
  classical
  let F := S.filter fun m => (m = g ∨ may m) ∧ D.sure g ≤ D.sure m ∧ D.inAll m ≤ D.inAll g ∧ D.danger m ≤ D.danger g
  have hF : F.Nonempty := ⟨g, mem_filter.2 ⟨hg, Or.inl rfl, le_rfl, le_rfl, le_rfl⟩⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image F (fun m => D.inAll m + D.danger m) hF
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.1 hm
  refine ⟨m, h1, h2, ⟨h2.elim (fun e => e.symm ▸ kg) (hb m h1), fun k hk hmay i => ?_⟩, h3, h4, h5⟩
  obtain ⟨i1, i2, i3, i4⟩ := i
  have h6 : D.inAll m + D.danger m ≤ D.inAll k + D.danger k := hmin k (mem_filter.2 ⟨hk, Or.inr hmay, h3.trans i1, i2.trans h4, i3.trans h5⟩)
  rcases i4 with i4 | i4 <;> linarith

theorem exists_allowed {g : M} (hg : g ∈ S) (hb : ∀ m ∈ S, may m → D.deadly m → D.grave) (k : may g) : ∃ m ∈ S, may m ∧ D.Needed S may m ∧ D.sure g ≤ D.sure m ∧ D.inAll m ≤ D.inAll g ∧ D.danger m ≤ D.danger g := by
  obtain ⟨m, h1, h2, h3⟩ := exists_needed (D := D) (may := may) hg hb (hb g hg k)
  exact ⟨m, h1, h2.elim (fun e => e.symm ▸ k) id, h3⟩

theorem needed_alike {g g' : M} (hg : g ∈ S) (hg' : g' ∈ S) (k : may g) (k' : may g') (h : D.Needed S may g) (h' : D.Needed S may g') (hs : D.sure g = D.sure g') (hd : D.danger g = D.danger g') : D.inAll g = D.inAll g' :=
  le_antisymm (not_lt.1 fun l => h.2 g' hg' k' ⟨hs.le, l.le, hd.ge, Or.inl l⟩) (not_lt.1 fun l => h'.2 g hg k ⟨hs.ge, l.le, hd.le, Or.inl l⟩)

theorem one_suffices [DecidableEq α] {one all : M} (h1 : one ∈ S) (k : may one) {a b : α} (hab : b ≠ a) {l : ℝ} (hl : 0 < l) (ho : ∀ c, D.loss one c = if c = a then l else 0) (ha : ∀ c, D.loss all c = l) (hs : D.sure all ≤ D.sure one) (hd : D.danger one ≤ D.danger all) : ¬ D.Needed S may all := by
  have e : D.inAll one < D.inAll all := by
    unfold Ways.inAll
    refine sum_lt_sum (fun c _ => ?_) ⟨b, mem_univ _, ?_⟩
    · rw [ho, ha]; split_ifs; exacts [le_rfl, hl.le]
    · rw [ho, ha, ite_eq_right hab]; exact hl
  exact fun h => h.2 one h1 k ⟨hs, e.le, hd, Or.inl e⟩

theorem needed_mono {may' : M → Prop} (h : ∀ m, may' m → may m) {g : M} (hg : D.Needed S may g) : D.Needed S may' g :=
  ⟨hg.1, fun m hm k => hg.2 m hm (h m k)⟩

theorem way_out {y g : M} (hy : y ∈ S) (h0 : D.inAll y = 0) (hpos : 0 < D.inAll g) (h1 : D.sure g ≤ D.sure y) (h2 : D.danger y ≤ D.danger g) :
    D.Milder y g ∧ (may y → ¬ D.Needed S may g) := by
  have i : D.Milder y g := ⟨h1, h0.trans_le hpos.le, h2, Or.inl (h0.trans_lt hpos)⟩
  exact ⟨i, fun k h => h.2 y hy k i⟩

theorem not_asked [DecidableEq M] {y g : M} (hy : ¬ may y) : D.Needed S may g ↔ D.Needed (S.erase y) may g :=
  ⟨fun h => ⟨h.1, fun m k => h.2 m (mem_of_mem_erase k)⟩, fun h => ⟨h.1, fun m k i => h.2 m (mem_erase.2 ⟨fun e => hy (e ▸ i), k⟩) i⟩⟩

theorem lighter_never (l : M → ℝ) {g : M} : ({ D with light := l } : Ways M α).Needed S may g ↔ D.Needed S may g := Iff.rfl

theorem third_not_milder {m g : M} (h : D.danger g < D.danger m) : ¬ D.Milder m g := fun i => absurd i.2.2.1 (not_le.2 h)

def Ways.MilderNobody (D : Ways M α) (m g : M) : Prop := D.sure g ≤ D.sure m ∧ D.inAll m < D.inAll g ∧ D.danger m ≤ 0

theorem stricter {g : M} (h0 : 0 ≤ D.danger g) (h : D.Needed S may g) : ∀ m ∈ S, may m → ¬ D.MilderNobody m g :=
  fun m hm k i => h.2 m hm k ⟨i.1, i.2.1.le, i.2.2.trans h0, Or.inl i.2.1⟩

def Ways.Within (D : Ways M α) (G : ℝ) (m g : M) : Prop := D.sure g ≤ D.sure m ∧ D.inAll m < D.inAll g ∧ D.danger m < D.danger g + G

end General

section Cases

noncomputable def three (G : ℝ) : Ways (Fin 3) Unit where
  sure _ := 1
  danger := ![0, 9 / 10 * G, 9 / 5 * G]
  light _ := 0
  loss m _ := (![3, 2, 1] : Fin 3 → ℝ) m
  grave := True
  deadly _ := True

theorem no_chain {G : ℝ} (hG : 0 < G) : (three G).Within G 1 0 ∧ (three G).Within G 2 1 ∧ ¬ (three G).Within G 2 0 ∧ (∀ m, ¬ (three G).Within G m 2) ∧
    (three G).danger 2 = (three G).danger 0 + 9 / 5 * G := by
  have e : ∀ m, (three G).inAll m = (![3, 2, 1] : Fin 3 → ℝ) m := fun m => by simp [Ways.inAll, three]
  refine ⟨⟨le_rfl, ?_, ?_⟩, ⟨le_rfl, ?_, ?_⟩, fun i => ?_, fun m i => ?_, ?_⟩
  · rw [e, e]
    show (2 : ℝ) < 3
    norm_num
  · show 9 / 10 * G < 0 + G
    linarith
  · rw [e, e]
    show (1 : ℝ) < 2
    norm_num
  · show 9 / 5 * G < 9 / 10 * G + G
    linarith
  · have k : 9 / 5 * G < 0 + G := i.2.2
    linarith
  · have k := i.2.1
    rw [e, e] at k
    fin_cases m
    · exact absurd (show (3 : ℝ) < 1 from k) (by norm_num)
    · exact absurd (show (2 : ℝ) < 1 from k) (by norm_num)
    · exact absurd (show (1 : ℝ) < 1 from k) (by norm_num)
  · show 9 / 5 * G = 0 + 9 / 5 * G
    ring

noncomputable def slap : Ways Bool Unit where
  sure _ := 1
  danger _ := 0
  light _ := 0
  loss m _ := if m = true then 1 / 50 else 1 / 100
  grave := False
  deadly m := m = false

theorem nothing_needed : ∀ g, ¬ slap.Needed univ (fun _ => True) g := by
  intro g h
  cases g
  · exact h.1 (show false = false from rfl)
  · refine h.2 false (mem_univ _) trivial ⟨le_rfl, ?_, le_rfl, Or.inl ?_⟩
    · norm_num [slap, Ways.inAll]
    · norm_num [slap, Ways.inAll]

noncomputable def station : Ways Bool Unit where
  sure _ := 1
  danger _ := 1 / 100
  light _ := 0
  loss m _ := if m = true then 1 else 1 / 10
  grave := True
  deadly _ := True

theorem station_head : ¬ station.Needed univ (fun _ => True) true ∧ (∀ m, ¬ station.MilderNobody m true) ∧ station.Needed univ (fun _ => True) false := by
  refine ⟨fun h => h.2 false (mem_univ _) trivial ⟨le_rfl, ?_, le_rfl, Or.inl ?_⟩, fun m i => ?_, ⟨fun _ => trivial, fun m _ _ i => ?_⟩⟩
  · norm_num [station, Ways.inAll]
  · norm_num [station, Ways.inAll]
  · have := i.2.2
    norm_num [station] at this
  · obtain ⟨-, h2, -, h4⟩ := i
    cases m
    · exact h4.elim (lt_irrefl _) (lt_irrefl _)
    · norm_num [station, Ways.inAll] at h2

noncomputable def grenade : Ways Bool Unit where
  sure _ := 1
  danger m := if m = true then 1 / 3 else 1 / 100
  light _ := 0
  loss _ _ := 1
  grave := True
  deadly _ := True

theorem grenade_not_needed : ¬ grenade.Needed univ (fun _ => True) true ∧ grenade.Needed univ (fun _ => True) false := by
  refine ⟨fun h => h.2 false (mem_univ _) trivial ⟨le_rfl, ?_, ?_, Or.inr ?_⟩, ⟨fun _ => trivial, fun m _ _ i => ?_⟩⟩
  · norm_num [grenade, Ways.inAll]
  · norm_num [grenade]
  · norm_num [grenade]
  · obtain ⟨-, -, h3, h4⟩ := i
    cases m
    · exact h4.elim (lt_irrefl _) (lt_irrefl _)
    · norm_num [grenade] at h3

noncomputable def robbers : Ways (Fin 3) (Fin 2) where
  sure _ := 1
  danger _ := 0
  light _ := 0
  loss m a := if m = 2 ∨ (m : ℕ) = a then 1 else 0
  grave := True
  deadly _ := True

theorem three_readings : robbers.Needed univ (fun _ => True) 0 ∧ robbers.Needed univ (fun _ => True) 1 ∧ ¬ robbers.Needed univ (fun _ => True) 2 ∧
    ∀ m a, 0 < robbers.loss m a → ∃ m', robbers.sure m ≤ robbers.sure m' ∧ robbers.danger m' ≤ robbers.danger m ∧ robbers.loss m' a < robbers.loss m a := by
  have e0 : robbers.inAll 0 = 1 := by rw [Ways.inAll, Fin.sum_univ_two]; norm_num [robbers]
  have e1 : robbers.inAll 1 = 1 := by rw [Ways.inAll, Fin.sum_univ_two]; norm_num [robbers]
  have e2 : robbers.inAll 2 = 2 := by norm_num [Ways.inAll, robbers]
  have low : ∀ m, 1 ≤ robbers.inAll m := fun m => by
    fin_cases m
    · exact e0.ge
    · exact e1.ge
    · exact (by norm_num : (1 : ℝ) ≤ 2).trans e2.ge
  have one : ∀ g, robbers.inAll g = 1 → robbers.Needed univ (fun _ => True) g := fun g hg => ⟨fun _ => trivial, fun m _ _ i => by
    obtain ⟨-, -, -, h4⟩ := i
    rcases h4 with h4 | h4
    · exact absurd (low m) (not_le.2 (h4.trans_eq hg))
    · exact lt_irrefl _ h4⟩
  have k : robbers.inAll 0 < robbers.inAll 2 := by rw [e0, e2]; norm_num
  refine ⟨one 0 e0, one 1 e1, fun h => h.2 0 (mem_univ _) trivial ⟨le_rfl, k.le, le_rfl, Or.inl k⟩, fun m a hma => ?_⟩
  fin_cases a
  · refine ⟨1, le_rfl, le_rfl, lt_of_eq_of_lt ?_ hma⟩
    simp [robbers]
  · refine ⟨0, le_rfl, le_rfl, lt_of_eq_of_lt ?_ hma⟩
    simp [robbers]

noncomputable def unequal : Ways Bool (Fin 2) where
  sure _ := 1
  danger _ := 0
  light _ := 0
  loss m a := if m = true then ![1, 0] a else ![0, 1 / 100] a
  grave := True
  deadly m := m = true

theorem one_by_one : (¬ ∃ m, (∀ a, unequal.loss m a ≤ unequal.loss true a) ∧ ∃ a, unequal.loss m a < unequal.loss true a) ∧ ¬ unequal.Needed univ (fun _ => True) true := by
  constructor
  · rintro ⟨m, h1, a, h2⟩
    cases m
    · have := h1 1
      norm_num [unequal] at this
    · exact lt_irrefl _ h2
  · refine fun h => h.2 false (mem_univ _) trivial ⟨le_rfl, ?_, le_rfl, Or.inl ?_⟩
    · norm_num [unequal, Ways.inAll]
    · norm_num [unequal, Ways.inAll]

noncomputable def spray (p k : Prop) (e d l : ℝ) : Ways Bool Unit where
  sure _ := 1
  danger m := if m = true then e else d
  light m := if m = true then 0 else l
  loss m _ := if m = true then 1 else 1 / 10
  grave := p
  deadly m := m = true ∨ k

theorem slight (p k : Prop) (e d l : ℝ) : ((spray p k e d l).Needed univ (fun _ => True) true ↔ p ∧ e < d) ∧ ((spray p k e d l).Needed univ (fun _ => True) false ↔ (k → p)) := by
  refine ⟨⟨fun h => ⟨h.1 (show true = true ∨ k from Or.inl rfl), ?_⟩, fun h => ⟨fun _ => h.1, fun m _ _ i => ?_⟩⟩,
    ⟨fun h c => h.1 (show false = true ∨ k from Or.inr c), fun h => ⟨fun c => h (Or.resolve_left (show false = true ∨ k from c) (by decide)), fun m _ _ i => ?_⟩⟩⟩
  · by_contra n
    refine h.2 false (mem_univ _) trivial ⟨le_rfl, ?_, ?_, Or.inl ?_⟩
    · norm_num [spray, Ways.inAll]
    · simp only [spray, Bool.false_eq_true, ↓reduceIte]
      exact not_lt.1 n
    · norm_num [spray, Ways.inAll]
  · obtain ⟨-, -, h3, h4⟩ := i
    cases m
    · simp only [spray, Bool.false_eq_true, ↓reduceIte] at h3
      exact absurd h.2 (not_lt.2 h3)
    · exact h4.elim (lt_irrefl _) (lt_irrefl _)
  · obtain ⟨-, h2, -, h4⟩ := i
    cases m
    · exact h4.elim (lt_irrefl _) (lt_irrefl _)
    · norm_num [spray, Ways.inAll] at h2

variable {y z G g c : ℝ}

theorem third_spared (hc : 0 < c) : Sup univ (![1, 1] : Fin 2 → ℝ) ![z, y] ![z, y - c] :=
  sup_of_le (j := 1) (fun i _ => by fin_cases i <;> simp) (fun i _ => by fin_cases i <;> simp [hc.le]) (mem_univ _) (by simp) (by simp [hc])

theorem excess_iff (hg : 0 ≤ g) (hG : g < G) (hc : 0 < c) : Weak univ (![1, 1] : Fin 2 → ℝ) ![y - g, y - c] ![y - G, y] ↔ c ≤ G - g := by
  rw [trade_weak one_pos one_pos (by linarith) (by linarith), min_eq_left (by linarith : y - g ≤ y)]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨by linarith, by linarith⟩

end Cases

end Lex.ForceNeeded
