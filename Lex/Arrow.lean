import Lex.Axioms

namespace Lex.Arrow

universe u v

structure Pref (α : Type v) where
  rel : α → α → Prop
  irrefl : ∀ a, ¬ rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  total : ∀ {a b}, a ≠ b → rel a b ∨ rel b a

namespace Pref

variable {α : Type v}

theorem asymm (p : Pref α) {a b : α} (h : p.rel a b) : ¬ p.rel b a :=
  fun h' => p.irrefl a (p.trans h h')

theorem ne (p : Pref α) {a b : α} (h : p.rel a b) : a ≠ b := by
  rintro rfl
  exact p.irrefl a h

theorem rel_swap (p : Pref α) {a b : α} (hab : a ≠ b) : p.rel b a ↔ ¬ p.rel a b :=
  ⟨p.asymm, fun h => (p.total hab).resolve_left h⟩

def lex (f : α → ℕ) (p : Pref α) : Pref α where
  rel a b := f a < f b ∨ (f a = f b ∧ p.rel a b)
  irrefl a h := by
    rcases h with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact p.irrefl a h
  trans {a b c} h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨e1.trans e2, p.trans h1 h2⟩
  total {a b} hab := by
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases p.total hab with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)

theorem lex_of_lt {f : α → ℕ} {p : Pref α} {a b : α} (h : f a < f b) : (lex f p).rel a b := Or.inl h

theorem lex_iff_of_eq {f : α → ℕ} {p : Pref α} {a b : α} (h : f a = f b) : (lex f p).rel a b ↔ p.rel a b :=
  ⟨fun h' => h'.elim (fun h' => absurd h' (by omega)) And.right, fun h' => Or.inr ⟨h, h'⟩⟩

def ofEmb {β : Type*} [LinearOrder β] (e : α ↪ β) : Pref α where
  rel a b := e a < e b
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total hab := lt_or_gt_of_ne (e.injective.ne hab)

noncomputable def base (α : Type v) : Pref α := ofEmb embeddingToCardinal

def First (p : Pref α) (b : α) : Prop := ∀ x, x ≠ b → p.rel b x

def Last (p : Pref α) (b : α) : Prop := ∀ x, x ≠ b → p.rel x b

variable [DecidableEq α]

def toFirst (p : Pref α) (b : α) : Pref α := lex (fun x => if x = b then 0 else 1) p

def toLast (p : Pref α) (b : α) : Pref α := lex (fun x => if x = b then 1 else 0) p

theorem toFirst_first (p : Pref α) (b : α) : (p.toFirst b).First b :=
  fun x hx => lex_of_lt (by simp [hx])

theorem toLast_last (p : Pref α) (b : α) : (p.toLast b).Last b :=
  fun x hx => lex_of_lt (by simp [hx])

theorem toFirst_rel (p : Pref α) {b x y : α} (hx : x ≠ b) (hy : y ≠ b) : (p.toFirst b).rel x y ↔ p.rel x y :=
  lex_iff_of_eq (by simp [hx, hy])

theorem toLast_rel (p : Pref α) {b x y : α} (hx : x ≠ b) (hy : y ≠ b) : (p.toLast b).rel x y ↔ p.rel x y :=
  lex_iff_of_eq (by simp [hx, hy])

end Pref

open Pref

abbrev Profile (ι : Type u) (α : Type v) := ι → Pref α

structure SWF (ι : Type u) (α : Type v) where
  R : Profile ι α → α → α → Prop
  total : ∀ P a b, R P a b ∨ R P b a
  trans : ∀ P {a b c}, R P a b → R P b c → R P a c

namespace SWF

variable {ι : Type u} {α : Type v} (F : SWF ι α)

def WeakPareto : Prop := ∀ (P : Profile ι α) a b, (∀ i, (P i).rel a b) → ¬ F.R P b a

def IIA : Prop :=
  ∀ (P P' : Profile ι α) a b, (∀ i, ((P i).rel a b ↔ (P' i).rel a b) ∧ ((P i).rel b a ↔ (P' i).rel b a)) →
    (F.R P a b ↔ F.R P' a b)

def Dictator (d : ι) : Prop := ∀ (P : Profile ι α) a b, (P d).rel a b → ¬ F.R P b a

def Dictatorial : Prop := ∃ d, F.Dictator d

def Anonymous : Prop := ∀ (σ : Equiv.Perm ι) (P : Profile ι α) a b, F.R (fun i => P (σ i)) a b ↔ F.R P a b

variable {F}

theorem IIA.agree (hI : F.IIA) {P P' : Profile ι α} {a b : α} (hab : a ≠ b)
    (h : ∀ i, (P i).rel a b ↔ (P' i).rel a b) : F.R P b a ↔ F.R P' b a :=
  hI P P' b a fun i => ⟨by rw [(P i).rel_swap hab, (P' i).rel_swap hab, h i], h i⟩

theorem IIA.agree' (hI : F.IIA) {P P' : Profile ι α} {a b : α} (hab : a ≠ b)
    (h : ∀ i, (P i).rel a b ↔ (P' i).rel a b) : F.R P a b ↔ F.R P' a b :=
  hI P P' a b fun i => ⟨h i, by rw [(P i).rel_swap hab, (P' i).rel_swap hab, h i]⟩

end SWF

open SWF

section Arrow

variable {ι : Type u} {α : Type v} {F : SWF ι α}

def SocFirst (F : SWF ι α) (P : Profile ι α) (b : α) : Prop := ∀ x, x ≠ b → ¬ F.R P x b

def SocLast (F : SWF ι α) (P : Profile ι α) (b : α) : Prop := ∀ x, x ≠ b → ¬ F.R P b x

theorem extremal_core (hPar : F.WeakPareto) (hI : F.IIA) {P : Profile ι α} {a b c : α} (hab : a ≠ b)
    (hcb : c ≠ b) (hac : a ≠ c) (hext : ∀ i, (P i).First b ∨ (P i).Last b) (h1 : F.R P a b)
    (h2 : F.R P b c) : False := by
  classical
  let f : ι → α → ℕ := fun i x => if x = b then (if (P i).First b then 0 else 3) else if x = c then 1 else 2
  let P' : Profile ι α := fun i => Pref.lex (f i) (P i)
  have hca : ∀ i, (P' i).rel c a := fun i => Pref.lex_of_lt (by simp [f, hcb, hab, hac])
  have hAB : ∀ i, (P i).rel a b ↔ (P' i).rel a b := by
    intro i
    by_cases ht : (P i).First b
    · have h' : (P' i).rel b a := Pref.lex_of_lt (by simp [f, ht, hab, hac])
      exact ⟨fun h => absurd (ht a hab) ((P i).asymm h), fun h => absurd h' ((P' i).asymm h)⟩
    · have hb : (P i).Last b := (hext i).resolve_left ht
      have h' : (P' i).rel a b := Pref.lex_of_lt (by simp [f, ht, hab, hac])
      exact ⟨fun _ => h', fun _ => hb a hab⟩
  have hBC : ∀ i, (P i).rel b c ↔ (P' i).rel b c := by
    intro i
    by_cases ht : (P i).First b
    · have h' : (P' i).rel b c := Pref.lex_of_lt (by simp [f, ht, hcb])
      exact ⟨fun _ => h', fun _ => ht c hcb⟩
    · have hb : (P i).Last b := (hext i).resolve_left ht
      have h' : (P' i).rel c b := Pref.lex_of_lt (by simp [f, ht, hcb])
      exact ⟨fun h => absurd (hb c hcb) ((P i).asymm h), fun h => absurd h' ((P' i).asymm h)⟩
  have e1 : F.R P a b ↔ F.R P' a b := hI.agree' hab hAB
  have e2 : F.R P b c ↔ F.R P' b c := hI.agree' (Ne.symm hcb) hBC
  exact hPar P' c a hca (F.trans P' (e1.1 h1) (e2.1 h2))

theorem extremal (hPar : F.WeakPareto) (hI : F.IIA) (h3 : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y) {P : Profile ι α}
    {b : α} (hext : ∀ i, (P i).First b ∨ (P i).Last b) : SocFirst F P b ∨ SocLast F P b := by
  by_contra hcon
  simp only [SocFirst, SocLast] at hcon
  push Not at hcon
  obtain ⟨⟨a, hab, h1⟩, ⟨c, hcb, h2⟩⟩ := hcon
  by_cases hac : a = c
  · rw [← hac] at h2
    obtain ⟨z, hza, hzb⟩ := h3 a b
    rcases F.total P b z with h | h
    · exact extremal_core hPar hI hab hzb (Ne.symm hza) hext h1 h
    · exact extremal_core hPar hI hzb hab hza hext h h2
  · exact extremal_core hPar hI hab hcb hac hext h1 h2

def split [DecidableEq ι] [DecidableEq α] (P0 : Profile ι α) (b : α) (S : Finset ι) : Profile ι α :=
  fun i => if i ∈ S then (P0 i).toFirst b else (P0 i).toLast b

theorem split_ext [DecidableEq ι] [DecidableEq α] (P0 : Profile ι α) (b : α) (S : Finset ι) (i : ι) :
    (split P0 b S i).First b ∨ (split P0 b S i).Last b := by
  unfold split
  split_ifs
  · exact Or.inl (toFirst_first _ b)
  · exact Or.inr (toLast_last _ b)

theorem split_rel_b [DecidableEq ι] [DecidableEq α] (P P0 : Profile ι α) (b : α) (S : Finset ι) (i : ι) {x : α}
    (hx : x ≠ b) : (split P b S i).rel x b ↔ (split P0 b S i).rel x b := by
  unfold split
  split_ifs
  · exact iff_of_false (((P i).toFirst b).asymm (toFirst_first _ b x hx))
      (((P0 i).toFirst b).asymm (toFirst_first _ b x hx))
  · exact iff_of_true (toLast_last _ b x hx) (toLast_last _ b x hx)

theorem split_rel_off [DecidableEq ι] [DecidableEq α] (P : Profile ι α) (b : α) (S : Finset ι) (i : ι) {x y : α}
    (hx : x ≠ b) (hy : y ≠ b) : (split P b S i).rel x y ↔ (P i).rel x y := by
  unfold split
  split_ifs
  · exact toFirst_rel _ hx hy
  · exact toLast_rel _ hx hy

theorem exists_pivot_set [DecidableEq ι] [DecidableEq α] (hPar : F.WeakPareto) (h3 : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y)
    (P0 : Profile ι α) (b : α) (S : Finset ι) (hS : SocFirst F (split P0 b S) b) :
    ∃ T d, d ∉ T ∧ ¬ SocFirst F (split P0 b T) b ∧ SocFirst F (split P0 b (insert d T)) b := by
  induction S using Finset.induction_on with
  | empty =>
    exfalso
    obtain ⟨x, hx, -⟩ := h3 b b
    have hall : ∀ i, (split P0 b ∅ i).rel x b := fun i => by
      rw [show split P0 b ∅ i = (P0 i).toLast b from ite_eq_right (Finset.notMem_empty i)]
      exact toLast_last _ b x hx
    rcases F.total (split P0 b ∅) x b with h' | h'
    · exact hS x hx h'
    · exact hPar _ x b hall h'
  | insert d T hd ih =>
    by_cases hT : SocFirst F (split P0 b T) b
    · exact ih hT
    · exact ⟨T, d, hd, hT, hS⟩

theorem dictates_off [DecidableEq ι] [DecidableEq α] (hI : F.IIA) (P0 : Profile ι α) {b : α} {T : Finset ι}
    {d : ι} (hd : d ∉ T) (hlast : SocLast F (split P0 b T) b) (hfirst : SocFirst F (split P0 b (insert d T)) b)
    (P : Profile ι α) {a c : α} (hab : a ≠ b) (hcb : c ≠ b) (h : (P d).rel a c) : ¬ F.R P c a := by
  have hac : a ≠ c := (P d).ne h
  let g : α → ℕ := fun x => if x = a then 0 else if x = b then 1 else 2
  let Q : Profile ι α := fun i => if i = d then (P d).lex g else split P b T i
  have hQd : Q d = (P d).lex g := by simp [Q]
  have hQi : ∀ i, i ≠ d → Q i = split P b T i := fun i hi => by simp [Q, hi]
  have hId : split P0 b T d = (P0 d).toLast b := ite_eq_right hd
  have hIId : split P0 b (insert d T) d = (P0 d).toFirst b := ite_eq_left (Finset.mem_insert_self d T)
  have hA : ∀ i, (Q i).rel a b ↔ (split P0 b T i).rel a b := by
    intro i
    by_cases hi : i = d
    · rw [hi, hQd, hId]
      exact iff_of_true (Pref.lex_of_lt (by simp [g, Ne.symm hab])) (toLast_last _ b a hab)
    · rw [hQi i hi]
      exact split_rel_b P P0 b T i hab
  have hB : ∀ i, (Q i).rel b c ↔ (split P0 b (insert d T) i).rel b c := by
    intro i
    by_cases hi : i = d
    · rw [hi, hQd, hIId]
      exact iff_of_true (Pref.lex_of_lt (by simp [g, hcb, Ne.symm hab, Ne.symm hac]))
        (toFirst_first _ b c hcb)
    · rw [hQi i hi]
      have e : split P0 b (insert d T) i = split P0 b T i := by simp [split, Finset.mem_insert, hi]
      rw [e, (split P b T i).rel_swap hcb, (split P0 b T i).rel_swap hcb, split_rel_b P P0 b T i hcb]
  have hC : ∀ i, (Q i).rel a c ↔ (P i).rel a c := by
    intro i
    by_cases hi : i = d
    · rw [hi, hQd]
      exact iff_of_true (Pref.lex_of_lt (by simp [g, hcb, Ne.symm hac])) h
    · rw [hQi i hi]
      exact split_rel_off P b T i hab hcb
  have e1 : F.R Q b a ↔ F.R (split P0 b T) b a := hI.agree hab hA
  have e2 : F.R Q c b ↔ F.R (split P0 b (insert d T)) c b := hI.agree (Ne.symm hcb) hB
  have e3 : F.R Q c a ↔ F.R P c a := hI.agree hac hC
  intro hR
  have h1 : ¬ F.R Q b a := fun h' => hlast a hab (e1.1 h')
  have h2 : ¬ F.R Q c b := fun h' => hfirst c hcb (e2.1 h')
  exact h2 (F.trans Q (e3.2 hR) ((F.total Q a b).resolve_right h1))

theorem pivotal [Fintype ι] (hPar : F.WeakPareto) (hI : F.IIA) (h3 : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y) (b : α) :
    ∃ d : ι, (∀ (P : Profile ι α) a c, a ≠ b → c ≠ b → (P d).rel a c → ¬ F.R P c a) ∧
      ∃ PI PII : Profile ι α, (∀ i, i ≠ d → PI i = PII i) ∧ SocLast F PI b ∧ SocFirst F PII b := by
  classical
  let P0 : Profile ι α := fun _ => base α
  have htopU : SocFirst F (split P0 b Finset.univ) b := fun x hx =>
    hPar _ b x fun i => by
      rw [show split P0 b Finset.univ i = (P0 i).toFirst b from ite_eq_left (Finset.mem_univ i)]
      exact toFirst_first _ b x hx
  obtain ⟨T, d, hd, hT, hT'⟩ := exists_pivot_set hPar h3 P0 b Finset.univ htopU
  have hlast : SocLast F (split P0 b T) b := (extremal hPar hI h3 (split_ext P0 b T)).resolve_left hT
  refine ⟨d, fun P a c hab hcb h => dictates_off hI P0 hd hlast hT' P hab hcb h, split P0 b T,
    split P0 b (insert d T), fun i hi => ?_, hlast, hT'⟩
  simp [split, Finset.mem_insert, hi]

theorem arrow [Fintype ι] (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (F : SWF ι α) (hPar : F.WeakPareto)
    (hI : F.IIA) : F.Dictatorial := by
  classical
  obtain ⟨a0, b0, c0, h01, h12, h02⟩ := h3
  have h3' : ∀ x y : α, ∃ z, z ≠ x ∧ z ≠ y := by
    intro x y
    by_cases hx : a0 ≠ x ∧ a0 ≠ y
    · exact ⟨a0, hx.1, hx.2⟩
    by_cases hy : b0 ≠ x ∧ b0 ≠ y
    · exact ⟨b0, hy.1, hy.2⟩
    push Not at hx hy
    refine ⟨c0, fun hcx => ?_, fun hcy => ?_⟩
    · exact h01 ((hx (hcx ▸ h02)).trans (hy (hcx ▸ h12)).symm)
    · have ha : a0 = x := by
        by_contra h
        exact h02 ((hx h).trans hcy.symm)
      have hb : b0 = x := by
        by_contra h
        exact h12 ((hy h).trans hcy.symm)
      exact h01 (ha.trans hb.symm)
  choose dd hdd PI PII hsame hlast hfirst using fun b => pivotal hPar hI h3' b

  have key : ∀ c z, z ≠ b0 → z ≠ c → b0 ≠ c → dd c = dd b0 := by
    intro c z hz hzc hbc
    by_contra hne
    have hs := hsame b0 (dd c) hne
    rcases (PI b0 (dd c)).total hz with h | h
    · have h1 := hdd c (PII b0) z b0 hzc hbc (by rw [← hs]; exact h)
      rcases F.total (PII b0) z b0 with h' | h'
      · exact hfirst b0 z hz h'
      · exact h1 h'
    · have h1 := hdd c (PI b0) b0 z hbc hzc h
      rcases F.total (PI b0) z b0 with h' | h'
      · exact h1 h'
      · exact hlast b0 z hz h'
  refine ⟨dd b0, fun P x y hxy => ?_⟩
  have hne : x ≠ y := (P (dd b0)).ne hxy
  by_cases hx : x = b0
  · obtain ⟨c, hcx, hcy⟩ := h3' x y
    have e := key c y (by rw [← hx]; exact Ne.symm hne) (Ne.symm hcy) (by rw [← hx]; exact Ne.symm hcx)
    exact hdd c P x y (Ne.symm hcx) (Ne.symm hcy) (by rw [e]; exact hxy)
  by_cases hy : y = b0
  · obtain ⟨c, hcx, hcy⟩ := h3' x y
    have e := key c x (by rw [← hy]; exact hne) (Ne.symm hcx) (by rw [← hy]; exact Ne.symm hcy)
    exact hdd c P x y (Ne.symm hcx) (Ne.symm hcy) (by rw [e]; exact hxy)
  exact hdd b0 P x y hx hy hxy

theorem arrow_card [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (F : SWF ι α) (hPar : F.WeakPareto)
    (hI : F.IIA) : F.Dictatorial := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := (Fintype.two_lt_card_iff (α := α)).1 (by omega)
  exact arrow ⟨a, b, c, hab, hbc, hac⟩ F hPar hI

theorem SWF.Dictator.not_anonymous {d : ι} (hd : F.Dictator d) (hι : ∃ i j : ι, i ≠ j) (hα : ∃ a b : α, a ≠ b) :
    ¬ F.Anonymous := by
  classical
  intro hA
  obtain ⟨a, b, hab⟩ := hα
  obtain ⟨e, he⟩ : ∃ e, e ≠ d := by
    obtain ⟨i, j, hij⟩ := hι
    by_cases hi : i = d
    · exact ⟨j, fun h => hij (hi.trans h.symm)⟩
    · exact ⟨i, hi⟩
  let P : Profile ι α := fun i => if i = d then (base α).toFirst a else (base α).toFirst b
  have hPd : P d = (base α).toFirst a := ite_eq_left rfl
  have hPe : P e = (base α).toFirst b := ite_eq_right he
  have h1 : ¬ F.R P b a := hd P a b (by rw [hPd]; exact toFirst_first _ a b (Ne.symm hab))
  have h2 : ¬ F.R (fun i => P (Equiv.swap d e i)) a b :=
    hd _ b a (by show (P (Equiv.swap d e d)).rel b a; rw [Equiv.swap_apply_left, hPe]
                 exact toFirst_first _ b a hab)
  rw [hA] at h2
  rcases F.total P a b with h | h
  · exact h2 h
  · exact h1 h

theorem no_fair_ranking [Fintype ι] (h2 : ∃ i j : ι, i ≠ j) (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ F.Anonymous) := by
  rintro ⟨hPar, hI, hA⟩
  obtain ⟨d, hd⟩ := arrow h3 F hPar hI
  obtain ⟨a, b, -, hab, -, -⟩ := h3
  exact hd.not_anonymous h2 ⟨a, b, hab⟩ hA

theorem no_fair_ranking_card [Fintype ι] [Fintype α] (h2 : 2 ≤ Fintype.card ι) (h3 : 3 ≤ Fintype.card α)
    (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ F.Anonymous) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := (Fintype.two_lt_card_iff (α := α)).1 (by omega)
  exact no_fair_ranking ((Fintype.one_lt_card_iff (α := ι)).1 (by omega)) ⟨a, b, c, hab, hbc, hac⟩ F

end Arrow

section Tie

variable {ι : Type u} {α : Type v}

def tie : SWF ι α where
  R _ _ _ := True
  total _ _ _ := Or.inl trivial
  trans _ {_ _ _} _ _ := trivial

theorem tie_iia : (tie : SWF ι α).IIA := fun _ _ _ _ _ => Iff.rfl

theorem tie_anonymous : (tie : SWF ι α).Anonymous := fun _ _ _ _ => Iff.rfl

theorem tie_not_dictatorial (hα : ∃ a b : α, a ≠ b) : ¬ (tie : SWF ι α).Dictatorial := by
  classical
  rintro ⟨d, hd⟩
  obtain ⟨a, b, hab⟩ := hα
  exact hd (fun _ => (base α).toFirst a) a b (toFirst_first _ a b (Ne.symm hab)) trivial

theorem tie_not_pareto (hα : ∃ a b : α, a ≠ b) : ¬ (tie : SWF ι α).WeakPareto := by
  classical
  intro hP
  obtain ⟨a, b, hab⟩ := hα
  exact hP (fun _ => (base α).toFirst a) a b (fun _ => toFirst_first _ a b (Ne.symm hab)) trivial

end Tie

section Count

variable {ι : Type u} {α : Type v} [Fintype ι]

open Classical in

noncomputable def count (P : Profile ι α) (a b : α) : ℕ :=
  (Finset.univ.filter fun i => (P i).rel a b).card

theorem count_add (P : Profile ι α) {a b : α} (hab : a ≠ b) : count P a b + count P b a = Fintype.card ι := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => (P i).rel a b)
  have e : (Finset.univ.filter fun i => ¬ (P i).rel a b) = Finset.univ.filter fun i => (P i).rel b a :=
    Finset.filter_congr fun i _ => ((P i).rel_swap hab).symm
  rw [e, Finset.card_univ] at h
  unfold count
  convert h using 3

theorem card_le_count (P : Profile ι α) {a b : α} (S : Finset ι) (h : ∀ i ∈ S, (P i).rel a b) :
    S.card ≤ count P a b := by
  classical
  unfold count
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, h i hi⟩

theorem count_le_count {P Q : Profile ι α} {a b c d : α} (h : ∀ i, (P i).rel a b → (Q i).rel c d) :
    count P a b ≤ count Q c d := by
  classical
  unfold count
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, h i (Finset.mem_filter.1 hi).2⟩

theorem count_congr {P Q : Profile ι α} {a b : α} (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) :
    count P a b = count Q a b :=
  le_antisymm (count_le_count fun i => (h i).1) (count_le_count fun i => (h i).2)

theorem count_all (P : Profile ι α) {a b : α} (h : ∀ i, (P i).rel a b) : count P a b = Fintype.card ι :=
  le_antisymm (by unfold count; exact Finset.card_le_univ _)
    (by simpa using card_le_count P Finset.univ fun i _ => h i)

theorem count_perm (σ : Equiv.Perm ι) (P : Profile ι α) (a b : α) :
    count (fun i => P (σ i)) a b = count P a b := by
  unfold count
  exact Finset.card_equiv σ fun i => by simp

def Maj (P : Profile ι α) (a b : α) : Prop := count P b a < count P a b

theorem Maj.asymm {P : Profile ι α} {a b : α} (h : Maj P a b) : ¬ Maj P b a := fun h' => lt_asymm h h'

theorem Maj.ne {P : Profile ι α} {a b : α} (h : Maj P a b) : a ≠ b := by
  rintro rfl
  exact lt_irrefl _ h

theorem maj_or (P : Profile ι α) (hodd : Odd (Fintype.card ι)) {a b : α} (hab : a ≠ b) : Maj P a b ∨ Maj P b a := by
  have := count_add P hab
  obtain ⟨k, hk⟩ := hodd
  unfold Maj
  omega

theorem maj_of_all [Nonempty ι] (P : Profile ι α) {a b : α} (h : ∀ i, (P i).rel a b) : Maj P a b := by
  have h1 := count_all P h
  have h2 := count_add P ((P (Classical.arbitrary ι)).ne (h _))
  have h3 : 0 < Fintype.card ι := Fintype.card_pos
  unfold Maj
  omega

theorem majority_intransitive (h2 : ∃ i j : ι, i ≠ j) (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    ∃ (P : Profile ι α) (a b c : α),
      count P b a ≤ count P a b ∧ count P c b ≤ count P b c ∧ ¬ count P c a ≤ count P a c := by
  by_contra hcon
  push Not at hcon
  have : Nonempty ι := ⟨h2.choose⟩
  let F : SWF ι α :=
    { R := fun P a b => count P b a ≤ count P a b
      total := fun P a b => le_total _ _
      trans := fun P {a b c} h1 h2 => hcon P a b c h1 h2 }
  refine no_fair_ranking h2 h3 F ⟨fun P a b h => ?_, fun P P' a b h => ?_, fun σ P a b => ?_⟩
  · have := maj_of_all P h
    unfold Maj at this
    show ¬ count P a b ≤ count P b a
    omega
  · show count P b a ≤ count P a b ↔ count P' b a ≤ count P' a b
    rw [count_congr fun i => (h i).1, count_congr fun i => (h i).2]
  · show count (fun i => P (σ i)) b a ≤ count (fun i => P (σ i)) a b ↔ count P b a ≤ count P a b
    rw [count_perm, count_perm]

theorem no_cycle (P : Profile ι α) {u m w : α} (hum : u ≠ m) (hmw : m ≠ w)
    (hnl : ∀ i, ¬ ((P i).rel u m ∧ (P i).rel w m)) (h1 : Maj P u m) : ¬ Maj P w u := by
  intro h2
  have s1 : count P u m ≤ count P u w := count_le_count fun i h =>
    (P i).trans h (((P i).total hmw).resolve_right fun h' => hnl i ⟨h, h'⟩)
  have s2 : count P w u ≤ count P m u := count_le_count fun i h => by
    rcases (P i).total hum with h' | h'
    · exfalso
      have hmw' := ((P i).total hmw).resolve_right fun h'' => hnl i ⟨h', h''⟩
      exact (P i).asymm h ((P i).trans h' hmw')
    · exact h'
  unfold Maj at h1 h2
  omega

theorem maj_pareto (hodd : Odd (Fintype.card ι)) (P : Profile ι α) {a b : α} (h : ∀ i, (P i).rel a b) :
    Maj P a b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 hodd.pos
  exact maj_of_all P h

theorem maj_iia {P Q : Profile ι α} {a b : α} (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) (hab : a ≠ b) :
    Maj P a b ↔ Maj Q a b := by
  have h' : ∀ i, (P i).rel b a ↔ (Q i).rel b a := fun i => by
    rw [(P i).rel_swap hab, (Q i).rel_swap hab, h i]
  unfold Maj
  rw [count_congr h, count_congr h']

theorem maj_anonymous (σ : Equiv.Perm ι) (P : Profile ι α) (a b : α) : Maj (fun i => P (σ i)) a b ↔ Maj P a b := by
  unfold Maj
  rw [count_perm, count_perm]

end Count

section Pair

variable {ι : Type u} {α : Type v} [Fintype ι]

noncomputable def pairMajority (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) : SWF ι α where
  R P a b := count P b a ≤ count P a b
  total _ _ _ := le_total _ _
  trans P {a b c} h1 h2 := by
    rcases hα a b c with rfl | rfl | rfl
    · exact h2
    · exact h1
    · exact le_refl _

theorem pairMajority_pareto [Nonempty ι] (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) :
    (pairMajority hα : SWF ι α).WeakPareto := by
  intro P a b h
  have := maj_of_all P h
  unfold Maj at this
  show ¬ count P a b ≤ count P b a
  omega

theorem pairMajority_iia (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) : (pairMajority hα : SWF ι α).IIA := by
  intro P P' a b h
  show count P b a ≤ count P a b ↔ count P' b a ≤ count P' a b
  rw [count_congr fun i => (h i).1, count_congr fun i => (h i).2]

theorem pairMajority_anonymous (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) :
    (pairMajority hα : SWF ι α).Anonymous := by
  intro σ P a b
  show count (fun i => P (σ i)) b a ≤ count (fun i => P (σ i)) a b ↔ count P b a ≤ count P a b
  rw [count_perm, count_perm]

theorem pairMajority_not_dictatorial (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) (h2 : 2 ≤ Fintype.card ι)
    (hab : ∃ a b : α, a ≠ b) : ¬ (pairMajority hα : SWF ι α).Dictatorial := by
  classical
  rintro ⟨d, hd⟩
  obtain ⟨a, b, hab⟩ := hab
  let P : Profile ι α := fun i => if i = d then (base α).toFirst a else (base α).toFirst b
  have h1 := hd P a b (by rw [show P d = (base α).toFirst a from ite_eq_left rfl]; exact toFirst_first _ a b (Ne.symm hab))
  have hc : (Finset.univ.erase d).card ≤ count P b a :=
    card_le_count P _ fun i hi => by
      rw [show P i = (base α).toFirst b from ite_eq_right (Finset.ne_of_mem_erase hi)]
      exact toFirst_first _ b a hab
  rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ] at hc
  have hs := count_add P hab
  exact h1 (show count P a b ≤ count P b a by omega)

end Pair

section Borda

variable {ι : Type u} {α : Type v} [Fintype ι] [Fintype α]

open Classical in

noncomputable def bordaPoints (p : Pref α) (a : α) : ℕ := (Finset.univ.filter fun x => p.rel a x).card

noncomputable def borda : SWF ι α where
  R P a b := ∑ i, bordaPoints (P i) b ≤ ∑ i, bordaPoints (P i) a
  total _ _ _ := le_total _ _
  trans _ {_ _ _} h1 h2 := h2.trans h1

theorem bordaPoints_lt (p : Pref α) {a b : α} (h : p.rel a b) : bordaPoints p b < bordaPoints p a := by
  classical
  unfold bordaPoints
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨b, ?_, ?_⟩)
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x, p.trans h (Finset.mem_filter.1 hx).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ b, h⟩
  · intro hb
    exact p.irrefl b (Finset.mem_filter.1 hb).2

theorem borda_pareto [Nonempty ι] : (borda : SWF ι α).WeakPareto := by
  intro P a b h
  show ¬ ∑ i, bordaPoints (P i) a ≤ ∑ i, bordaPoints (P i) b
  exact not_le.2 (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => bordaPoints_lt (P i) (h i))

theorem borda_anonymous : (borda : SWF ι α).Anonymous := by
  intro σ P a b
  show ∑ i, bordaPoints (P (σ i)) b ≤ ∑ i, bordaPoints (P (σ i)) a ↔
    ∑ i, bordaPoints (P i) b ≤ ∑ i, bordaPoints (P i) a
  rw [Equiv.sum_comp σ (fun i => bordaPoints (P i) b), Equiv.sum_comp σ (fun i => bordaPoints (P i) a)]

theorem borda_not_iia (h2 : 2 ≤ Fintype.card ι) (h3 : 3 ≤ Fintype.card α) : ¬ (borda : SWF ι α).IIA := by
  intro hI
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact no_fair_ranking_card h2 h3 borda ⟨borda_pareto, hI, borda_anonymous⟩

end Borda

section Condorcet

variable {α : Type v}

open Classical in

noncomputable def rank3 (a b c : α) (t : α) : ℕ :=
  if t = a then 0 else if t = b then 1 else if t = c then 2 else 3

noncomputable def condorcet (x y z : α) : Profile (Fin 3) α := fun i =>
  (base α).lex (if i = 0 then rank3 x y z else if i = 1 then rank3 y z x else rank3 z x y)

theorem maj_of_two (P : Profile (Fin 3) α) {a b : α} {i j : Fin 3} (hij : i ≠ j) (hi : (P i).rel a b)
    (hj : (P j).rel a b) : Maj P a b := by
  have h1 : ({i, j} : Finset (Fin 3)).card ≤ count P a b :=
    card_le_count P _ fun k hk => by
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hi
      · rw [Finset.mem_singleton.1 hk]; exact hj
  rw [Finset.card_pair_eq_two_iff.2 hij] at h1
  have h2 := count_add P ((P i).ne hi)
  simp only [Fintype.card_fin] at h2
  unfold Maj
  omega

theorem condorcet_cycle {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Maj (condorcet x y z) x y ∧ Maj (condorcet x y z) y z ∧ Maj (condorcet x y z) z x := by
  refine ⟨maj_of_two _ (i := 0) (j := 2) (by decide) ?_ ?_, maj_of_two _ (i := 0) (j := 1) (by decide) ?_ ?_,
    maj_of_two _ (i := 1) (j := 2) (by decide) ?_ ?_⟩ <;>
    refine Pref.lex_of_lt ?_ <;>
    simp [rank3, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]

theorem condorcet_not_transitive {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Maj (condorcet x y z) x y ∧ Maj (condorcet x y z) y z ∧ ¬ Maj (condorcet x y z) x z := by
  obtain ⟨h1, h2, h3⟩ := condorcet_cycle hxy hyz hxz
  exact ⟨h1, h2, h3.asymm⟩

theorem condorcet_no_winner {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (w : α) :
    ∃ v, Maj (condorcet x y z) v w := by
  obtain ⟨h1, h2, h3⟩ := condorcet_cycle hxy hyz hxz
  by_cases hwx : w = x
  · exact ⟨z, by rw [hwx]; exact h3⟩
  by_cases hwy : w = y
  · exact ⟨x, by rw [hwy]; exact h1⟩
  by_cases hwz : w = z
  · exact ⟨y, by rw [hwz]; exact h2⟩
  refine ⟨x, maj_of_two _ (i := 0) (j := 1) (by decide) ?_ ?_⟩ <;>
    refine Pref.lex_of_lt ?_ <;>
    simp [rank3, hwx, hwy, hwz, hxy, hxz]

open Classical in

noncomputable def duel {ι : Type u} [Fintype ι] (P : Profile ι α) (a b : α) : α := if Maj P a b then a else b

noncomputable def agenda {ι : Type u} [Fintype ι] (P : Profile ι α) (a b c : α) : α := duel P (duel P a b) c

theorem agenda_decides {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    agenda (condorcet x y z) x y z = z ∧ agenda (condorcet x y z) y z x = x ∧
      agenda (condorcet x y z) z x y = y := by
  obtain ⟨h1, h2, h3⟩ := condorcet_cycle hxy hyz hxz
  simp [agenda, duel, h1, h2, h3, h1.asymm, h2.asymm, h3.asymm]

end Condorcet

section SinglePeaked

variable {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder α]

def SinglePeaked (p : Pref α) (t : α) : Prop :=
  (∀ x y, y < x → x ≤ t → p.rel x y) ∧ (∀ x y, x < y → t ≤ x → p.rel x y)

theorem SinglePeaked.top {p : Pref α} {t : α} (h : SinglePeaked p t) {x : α} (hx : x ≠ t) : p.rel t x := by
  rcases hx.lt_or_gt with hx | hx
  · exact h.1 t x hx le_rfl
  · exact h.2 t x hx le_rfl

def Btw (u m w : α) : Prop := (u < m ∧ m < w) ∨ (w < m ∧ m < u)

theorem SinglePeaked.never_last {p : Pref α} {t : α} (h : SinglePeaked p t) {u m w : α} (hb : Btw u m w) :
    ¬ (p.rel u m ∧ p.rel w m) := by
  rintro ⟨hu, hw⟩
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt m t with hm | hm
    · exact p.asymm hu (h.1 m u h1 hm)
    · exact p.asymm hw (h.2 m w h2 hm.le)
  · rcases le_or_gt m t with hm | hm
    · exact p.asymm hw (h.1 m w h1 hm)
    · exact p.asymm hu (h.2 m u h2 hm.le)

theorem btw3 {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Btw a b c ∨ Btw b c a ∨ Btw c a b := by
  unfold Btw
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2 <;> rcases hac.lt_or_gt with h3 | h3 <;>
    first | (exfalso; order) | tauto

theorem maj_trans_sp (P : Profile ι α) (pk : ι → α) (hsp : ∀ i, SinglePeaked (P i) (pk i))
    (hodd : Odd (Fintype.card ι)) {a b c : α} (h1 : Maj P a b) (h2 : Maj P b c) : Maj P a c := by
  have hab := h1.ne
  have hbc := h2.ne
  have hac : a ≠ c := by
    rintro rfl
    exact h1.asymm h2
  rcases maj_or P hodd hac with h | h3
  · exact h
  exfalso
  rcases btw3 hab hbc hac with hm | hm | hm
  · exact no_cycle P hab hbc (fun i => (hsp i).never_last hm) h1 h3
  · exact no_cycle P hbc (Ne.symm hac) (fun i => (hsp i).never_last hm) h2 h1
  · exact no_cycle P (Ne.symm hac) hab (fun i => (hsp i).never_last hm) h3 h2

def majPref (P : Profile ι α) (pk : ι → α) (hsp : ∀ i, SinglePeaked (P i) (pk i)) (hodd : Odd (Fintype.card ι)) :
    Pref α where
  rel := Maj P
  irrefl _ h := lt_irrefl _ h
  trans h1 h2 := maj_trans_sp P pk hsp hodd h1 h2
  total hab := maj_or P hodd hab

def IsMedian (pk : ι → α) (m : α) : Prop :=
  Fintype.card ι < 2 * (Finset.univ.filter fun i => pk i ≤ m).card ∧
    Fintype.card ι < 2 * (Finset.univ.filter fun i => m ≤ pk i).card

theorem exists_median (pk : ι → α) (hodd : Odd (Fintype.card ι)) : ∃ m, IsMedian pk m := by
  obtain ⟨k, hk⟩ := hodd
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  let A := (Finset.univ.image pk).filter fun v => k < (Finset.univ.filter fun i => pk i ≤ v).card
  have hA : A.Nonempty := by
    obtain ⟨i0, -, hmax⟩ := Finset.univ.exists_max_image pk hne
    refine ⟨pk i0, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
    rw [Finset.filter_true_of_mem fun i _ => hmax i (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨m, hmA, hmin⟩ := A.exists_min_image id hA
  have hm1 : k < (Finset.univ.filter fun i => pk i ≤ m).card := (Finset.mem_filter.1 hmA).2
  refine ⟨m, by omega, ?_⟩
  have hlt : (Finset.univ.filter fun i => pk i < m).card ≤ k := by
    by_contra hcon
    push Not at hcon
    have hne' : (Finset.univ.filter fun i => pk i < m).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j, hj, hjmax⟩ := (Finset.univ.filter fun i => pk i < m).exists_max_image pk hne'
    have hjm : pk j < m := (Finset.mem_filter.1 hj).2
    have hsub : (Finset.univ.filter fun i => pk i < m) ⊆ Finset.univ.filter fun i => pk i ≤ pk j :=
      fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hjmax i hi⟩
    have hjA : pk j ∈ A := Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), lt_of_lt_of_le hcon (Finset.card_le_card hsub)⟩
    exact absurd (hmin _ hjA) (not_le.2 hjm)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => pk i < m)
  have e : (Finset.univ.filter fun i => ¬ pk i < m) = Finset.univ.filter fun i => m ≤ pk i :=
    Finset.filter_congr fun i _ => not_lt
  rw [e, Finset.card_univ] at hsplit
  omega

theorem median_beats (P : Profile ι α) (pk : ι → α) (hsp : ∀ i, SinglePeaked (P i) (pk i)) {m : α}
    (hm : IsMedian pk m) {x : α} (hx : x ≠ m) : Maj P m x := by
  have hc := count_add P (Ne.symm hx)
  rcases hx.lt_or_gt with h | h
  · have := card_le_count P (Finset.univ.filter fun i => m ≤ pk i) fun i hi =>
      (hsp i).1 m x h (Finset.mem_filter.1 hi).2
    have := hm.2
    unfold Maj
    omega
  · have := card_le_count P (Finset.univ.filter fun i => pk i ≤ m) fun i hi =>
      (hsp i).2 m x h (Finset.mem_filter.1 hi).2
    have := hm.1
    unfold Maj
    omega

theorem winner_unique (P : Profile ι α) {m m' : α} (hm : ∀ x, x ≠ m → Maj P m x) (hm' : ∀ x, x ≠ m' → Maj P m' x) :
    m = m' := by
  by_contra h
  exact (hm m' (Ne.symm h)).asymm (hm' m h)

theorem black (P : Profile ι α) (pk : ι → α) (hsp : ∀ i, SinglePeaked (P i) (pk i)) (hodd : Odd (Fintype.card ι)) :
    (∃ m, IsMedian pk m ∧ (∀ x, x ≠ m → Maj P m x) ∧ ∀ m', (∀ x, x ≠ m' → Maj P m' x) → m' = m) ∧
      ∀ a b c, Maj P a b → Maj P b c → Maj P a c := by
  obtain ⟨m, hm⟩ := exists_median pk hodd
  have hw := fun x (hx : x ≠ m) => median_beats P pk hsp hm hx
  exact ⟨⟨m, hm, hw, fun m' hm' => winner_unique P hm' hw⟩, fun a b c => maj_trans_sp P pk hsp hodd⟩

def leftFirst (t : α) : Pref α where
  rel x y := (x ≤ t ∧ (t < y ∨ y < x)) ∨ (t < x ∧ t < y ∧ x < y)
  irrefl x h := by
    rcases h with ⟨h1, h2 | h2⟩ | ⟨-, -, h2⟩
    · exact absurd h1 (not_le.2 h2)
    · exact lt_irrefl _ h2
    · exact lt_irrefl _ h2
  trans {x y z} h1 h2 := by
    rcases h1 with ⟨h1, h1' | h1'⟩ | ⟨h1, h1', h1''⟩ <;>
      rcases h2 with ⟨h2, h2' | h2'⟩ | ⟨h2, h2', h2''⟩ <;>
      first
        | (exfalso; order)
        | (refine Or.inl ⟨h1, Or.inl ?_⟩; order)
        | (refine Or.inl ⟨h1, Or.inr ?_⟩; order)
        | (refine Or.inr ⟨?_, ?_, ?_⟩ <;> order)
  total {x y} hxy := by
    rcases le_or_gt x t with hx | hx <;> rcases le_or_gt y t with hy | hy
    · rcases hxy.lt_or_gt with h | h
      · exact Or.inr (Or.inl ⟨hy, Or.inr h⟩)
      · exact Or.inl (Or.inl ⟨hx, Or.inr h⟩)
    · exact Or.inl (Or.inl ⟨hx, Or.inl hy⟩)
    · exact Or.inr (Or.inl ⟨hy, Or.inl hx⟩)
    · rcases hxy.lt_or_gt with h | h
      · exact Or.inl (Or.inr ⟨hx, hy, h⟩)
      · exact Or.inr (Or.inr ⟨hy, hx, h⟩)

theorem leftFirst_sp (t : α) : SinglePeaked (leftFirst t) t := by
  refine ⟨fun x y hyx hxt => Or.inl ⟨hxt, Or.inr hyx⟩, fun x y hxy htx => ?_⟩
  rcases le_or_gt x t with hx | hx
  · exact Or.inl ⟨hx, Or.inl (lt_of_le_of_lt htx hxy)⟩
  · exact Or.inr ⟨hx, hx.trans hxy, hxy⟩

theorem sp_not_dictatorial (h3 : 3 ≤ Fintype.card ι) (d : ι) {a b : α} (hab : a < b) :
    ∃ (P : Profile ι α) (pk : ι → α), (∀ i, SinglePeaked (P i) (pk i)) ∧ (P d).rel a b ∧ Maj P b a := by
  classical
  let pk : ι → α := fun i => if i = d then a else b
  refine ⟨fun i => leftFirst (pk i), pk, fun i => leftFirst_sp (pk i), ?_, ?_⟩
  · show (leftFirst (if d = d then a else b)).rel a b
    rw [ite_eq_left rfl]
    exact (leftFirst_sp a).top hab.ne'
  · have hc : (Finset.univ.erase d).card ≤ count (fun i => leftFirst (pk i)) b a :=
      card_le_count _ _ fun i hi => by
        show (leftFirst (if i = d then a else b)).rel b a
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
        exact (leftFirst_sp b).top hab.ne
    rw [Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ] at hc
    have hs := count_add (fun i => leftFirst (pk i)) hab.ne
    unfold Maj
    omega

theorem even_no_winner {a b : α} (hab : a < b) :
    ∃ (P : Profile (Fin 2) α) (pk : Fin 2 → α), (∀ i, SinglePeaked (P i) (pk i)) ∧
      ¬ ∃ m, ∀ x, x ≠ m → Maj P m x := by
  let pk : Fin 2 → α := ![a, b]
  refine ⟨fun i => leftFirst (pk i), pk, fun i => leftFirst_sp (pk i), ?_⟩
  rintro ⟨m, hm⟩
  have h0 : (leftFirst (pk 0)).rel a b := (leftFirst_sp a).top hab.ne'
  have h1 : (leftFirst (pk 1)).rel b a := (leftFirst_sp b).top hab.ne
  by_cases hma : m = a
  · have := hm b (by rw [hma]; exact hab.ne')
    rw [hma] at this
    have c1 : 1 ≤ count (fun i => leftFirst (pk i)) b a := by
      simpa using card_le_count (fun i => leftFirst (pk i)) {1} fun i hi => by
        rw [Finset.mem_singleton.1 hi]; exact h1
    have hs := count_add (fun i => leftFirst (pk i)) hab.ne
    simp only [Fintype.card_fin] at hs
    unfold Maj at this
    omega
  · have := hm a (Ne.symm hma)
    have c1 : 1 ≤ count (fun i => leftFirst (pk i)) a m := by
      simpa using card_le_count (fun i => leftFirst (pk i)) {0} fun i hi => by
        rw [Finset.mem_singleton.1 hi]; exact (leftFirst_sp a).top hma
    have hs := count_add (fun i => leftFirst (pk i)) hma
    simp only [Fintype.card_fin] at hs
    unfold Maj at this
    omega

end SinglePeaked

section GS

variable {ι : Type u} {α : Type v}

abbrev SCF (ι : Type u) (α : Type v) := Profile ι α → α

def StrategyProof [DecidableEq ι] (f : SCF ι α) : Prop :=
  ∀ (P : Profile ι α) (i : ι) (q : Pref α), ¬ (P i).rel (f (Function.update P i q)) (f P)

def Onto (f : SCF ι α) : Prop := ∀ a, ∃ P, f P = a

def ChoiceDictator (f : SCF ι α) (d : ι) : Prop := ∀ (P : Profile ι α) x, x ≠ f P → (P d).rel (f P) x

theorem ChoiceDictator.not_anonymous {f : SCF ι α} {d : ι} (hd : ChoiceDictator f d) (hι : ∃ i j : ι, i ≠ j)
    (hα : ∃ a b : α, a ≠ b) : ¬ ∀ (σ : Equiv.Perm ι) (P : Profile ι α), f (fun i => P (σ i)) = f P := by
  classical
  intro hA
  obtain ⟨a, b, hab⟩ := hα
  obtain ⟨e, he⟩ : ∃ e, e ≠ d := by
    obtain ⟨i, j, hij⟩ := hι
    by_cases hi : i = d
    · exact ⟨j, fun h => hij (hi.trans h.symm)⟩
    · exact ⟨i, hi⟩
  have top : ∀ (Q : Profile ι α) (t : α), (Q d).First t → f Q = t := fun Q t ht => by
    by_contra hne
    exact (Q d).asymm (ht (f Q) hne) (hd Q t (Ne.symm hne))
  let P : Profile ι α := fun i => if i = d then (base α).toFirst a else (base α).toFirst b
  have hPd : P d = (base α).toFirst a := ite_eq_left rfl
  have hPe : P e = (base α).toFirst b := ite_eq_right he
  have h1 : f P = a := top P a (by rw [hPd]; exact toFirst_first _ a)
  have h2 : f (fun i => P (Equiv.swap d e i)) = b := top _ b (by
    show (P (Equiv.swap d e d)).First b
    rw [Equiv.swap_apply_left, hPe]
    exact toFirst_first _ b)
  exact hab (h1.symm.trans ((hA _ P).symm.trans h2))

def lift [DecidableEq α] (P : Profile ι α) (S : Finset α) : Profile ι α :=
  fun i => (P i).lex fun x => if x ∈ S then 0 else 1

theorem lift_in [DecidableEq α] (P : Profile ι α) (S : Finset α) (i : ι) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    (lift P S i).rel x y ↔ (P i).rel x y :=
  Pref.lex_iff_of_eq (by simp [hx, hy])

theorem lift_out [DecidableEq α] (P : Profile ι α) (S : Finset α) (i : ι) {x y : α} (hx : x ∈ S) (hy : y ∉ S) :
    (lift P S i).rel x y :=
  Pref.lex_of_lt (by simp [hx, hy])

theorem lift_of_rel [DecidableEq α] (P : Profile ι α) {S : Finset α} {i : ι} {x y : α} (hx : x ∈ S)
    (h : (P i).rel x y) : (lift P S i).rel x y := by
  by_cases hy : y ∈ S
  · exact (lift_in P S i hx hy).2 h
  · exact lift_out P S i hx hy

theorem lift_mono [DecidableEq α] (P : Profile ι α) {S T : Finset α} (hST : S ⊆ T) {i : ι} {x y : α} (hx : x ∈ S)
    (h : (lift P T i).rel x y) : (lift P S i).rel x y := by
  by_cases hy : y ∈ S
  · exact (lift_in P S i hx hy).2 ((lift_in P T i (hST hx) (hST hy)).1 h)
  · exact lift_out P S i hx hy

variable [DecidableEq ι] {f : SCF ι α}

theorem sp_mono_one (hf : StrategyProof f) {P : Profile ι α} {i : ι} {q : Pref α} {a : α} (ha : f P = a)
    (hq : ∀ x, (P i).rel a x → q.rel a x) : f (Function.update P i q) = a := by
  by_contra hb
  have h1 : ¬ (P i).rel (f (Function.update P i q)) a := by
    have := hf P i q
    rwa [ha] at this
  have h2 : (P i).rel a (f (Function.update P i q)) := ((P i).total (Ne.symm hb)).resolve_right h1
  have h4 := hf (Function.update P i q) i (P i)
  rw [Function.update_idem, Function.update_eq_self, Function.update_self, ha] at h4
  exact h4 (hq _ h2)

theorem sp_mono [Fintype ι] (hf : StrategyProof f) {P P' : Profile ι α} {a : α} (ha : f P = a)
    (h : ∀ i x, (P i).rel a x → (P' i).rel a x) : f P' = a := by
  have key : ∀ S : Finset ι, f (fun i => if i ∈ S then P' i else P i) = a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using ha
    | insert j S hj ih =>
      have e : (fun i => if i ∈ insert j S then P' i else P i) =
          Function.update (fun i => if i ∈ S then P' i else P i) j (P' j) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp
        · simp [hi]
      rw [e]
      exact sp_mono_one hf ih fun x hx => h j x (by simpa [hj] using hx)
  simpa using key Finset.univ

theorem sp_unanimous [Fintype ι] (hf : StrategyProof f) (hon : Onto f) {P : Profile ι α} {a : α}
    (h : ∀ i, (P i).First a) : f P = a := by
  obtain ⟨P0, hP0⟩ := hon a
  exact sp_mono hf hP0 fun i x hx => h i x (Ne.symm ((P0 i).ne hx))

theorem sp_weakPareto [Fintype ι] [DecidableEq α] (hf : StrategyProof f) (hon : Onto f) {P : Profile ι α}
    {a b : α} (hab : a ≠ b) (h : ∀ i, (P i).rel a b) : f P ≠ b := by
  intro hb
  let Q : Profile ι α := fun i => ((P i).toFirst b).toFirst a
  have h1 : f Q = a := sp_unanimous hf hon fun i => toFirst_first _ a
  have h2 : f Q = b := sp_mono hf hb fun i x hx => by
    have hxb : x ≠ b := Ne.symm ((P i).ne hx)
    have hxa : x ≠ a := by
      rintro rfl
      exact (P i).asymm (h i) hx
    exact ((((P i).toFirst b).toFirst_rel (Ne.symm hab) hxa)).2 (toFirst_first _ b x hxb)
  exact hab (h1.symm.trans h2)

theorem lift_mem [Fintype ι] [DecidableEq α] (hf : StrategyProof f) (hon : Onto f) (P : Profile ι α)
    {S : Finset α} {x : α} (hx : x ∈ S) : f (lift P S) ∈ S := by
  by_contra hy
  exact sp_weakPareto hf hon (fun h : x = f (lift P S) => hy (h ▸ hx)) (fun i => lift_out P S i hx hy) rfl

noncomputable def gsSWF [Fintype ι] [DecidableEq α] (f : SCF ι α) (hf : StrategyProof f) (hon : Onto f) :
    SWF ι α where
  R P a b := a = b ∨ f (lift P {a, b}) = a
  total P a b := by
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    rcases Finset.mem_insert.1 (lift_mem hf hon P (Finset.mem_insert_self a {b})) with h | h
    · exact Or.inl (Or.inr h)
    · refine Or.inr (Or.inr ?_)
      rw [Finset.pair_comm]
      exact Finset.mem_singleton.1 h
  trans P {a b c} h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    by_cases hab : a = b
    · subst hab
      exact Or.inr h2
    by_cases hbc : b = c
    · subst hbc
      exact Or.inr h1
    by_cases hac : a = c
    · exact Or.inl hac
    right
    have hT := lift_mem hf hon P (S := {a, b, c}) (Finset.mem_insert_self a _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with hy | hy | hy
    · exact sp_mono hf hy fun i x hx => lift_mono P (S := {a, c})
        (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto) (by simp) hx
    · exact absurd ((sp_mono hf hy fun i x hx => lift_mono P (S := {a, b})
        (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto) (by simp) hx).symm.trans
        h1) (Ne.symm hab)
    · exact absurd ((sp_mono hf hy fun i x hx => lift_mono P (S := {b, c})
        (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto) (by simp) hx).symm.trans
        h2) (Ne.symm hbc)

theorem gsSWF_pareto [Fintype ι] [DecidableEq α] [Nonempty ι] (hf : StrategyProof f) (hon : Onto f) :
    (gsSWF f hf hon).WeakPareto := by
  intro P a b h
  have hab : a ≠ b := (P (Classical.arbitrary ι)).ne (h _)
  rintro (hba | hba)
  · exact hab hba.symm
  · rw [Finset.pair_comm] at hba
    exact sp_weakPareto hf hon hab (fun i => (lift_in P {a, b} i (by simp) (by simp)).2 (h i)) hba

theorem gsSWF_iia [Fintype ι] [DecidableEq α] (hf : StrategyProof f) (hon : Onto f) :
    (gsSWF f hf hon).IIA := by
  intro P P' a b h
  show (a = b ∨ f (lift P {a, b}) = a) ↔ (a = b ∨ f (lift P' {a, b}) = a)
  by_cases hab : a = b
  · simp [hab]
  have key : ∀ Q Q' : Profile ι α, (∀ i, (Q i).rel a b ↔ (Q' i).rel a b) →
      f (lift Q {a, b}) = a → f (lift Q' {a, b}) = a := by
    intro Q Q' hQ hq
    refine sp_mono hf hq fun i x hx => ?_
    by_cases hx' : x ∈ ({a, b} : Finset α)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact absurd hx ((lift Q _ i).irrefl _)
      · exact (lift_in Q' _ i (by simp) (by simp)).2 ((hQ i).1 ((lift_in Q _ i (by simp) (by simp)).1 hx))
    · exact lift_out Q' _ i (by simp) hx'
  constructor
  · rintro (h' | h')
    · exact absurd h' hab
    · exact Or.inr (key P P' (fun i => (h i).1) h')
  · rintro (h' | h')
    · exact absurd h' hab
    · exact Or.inr (key P' P (fun i => (h i).1.symm) h')

theorem gs_dictator [Fintype ι] [DecidableEq α] (hf : StrategyProof f) (hon : Onto f) {d : ι}
    (hd : (gsSWF f hf hon).Dictator d) : ChoiceDictator f d := by
  intro P x hx
  by_contra hn
  have h1 : (P d).rel x (f P) := ((P d).total hx).resolve_right hn
  exact hd P x (f P) h1 (Or.inr (sp_mono hf rfl fun i y hy => lift_of_rel P (Finset.mem_insert_self _ _) hy))

theorem gibbard_satterthwaite [Fintype ι] (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (f : SCF ι α)
    (hon : Onto f) (hf : StrategyProof f) : ∃ d, ChoiceDictator f d := by
  classical
  obtain ⟨a0, b0, c0, h01, h12, h02⟩ := h3
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    obtain ⟨P, hP⟩ := hon a0
    obtain ⟨P', hP'⟩ := hon b0
    have e : P = P' := funext fun i => (IsEmpty.false i).elim
    exact h01 (hP.symm.trans ((congrArg f e).trans hP'))
  obtain ⟨d, hd⟩ := arrow ⟨a0, b0, c0, h01, h12, h02⟩ (gsSWF f hf hon) (gsSWF_pareto hf hon) (gsSWF_iia hf hon)
  exact ⟨d, gs_dictator hf hon hd⟩

theorem manipulable [Fintype ι] (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (f : SCF ι α) (hon : Onto f)
    (hnd : ∀ d, ¬ ChoiceDictator f d) :
    ∃ (P : Profile ι α) (i : ι) (q : Pref α), (P i).rel (f (Function.update P i q)) (f P) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ := gibbard_satterthwaite h3 f hon hcon
  exact hnd d hd

theorem manipulable_of_anonymous [Fintype ι] (h2 : ∃ i j : ι, i ≠ j) (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (f : SCF ι α) (hon : Onto f) (hA : ∀ (σ : Equiv.Perm ι) (P : Profile ι α), f (fun i => P (σ i)) = f P) :
    ∃ (P : Profile ι α) (i : ι) (q : Pref α), (P i).rel (f (Function.update P i q)) (f P) := by
  refine manipulable h3 f hon fun d hd => hd.not_anonymous h2 ?_ hA
  obtain ⟨a, b, -, hab, -, -⟩ := h3
  exact ⟨a, b, hab⟩

end GS

end Lex.Arrow
