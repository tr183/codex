/-
Lex.Arrow: deciding among three or more options.

Groundwork for the constitutional chapter on collective decisions. Pure mathematics over a
finite electorate `ι` and a set of alternatives `α`; nothing here uses `Contract.Justified`, and no premise about the
world is added. Voters hold strict (linear) preferences (`Pref`); a social welfare function (`SWF`) turns every
profile of them into a social weak order (ties allowed), so the impossibility below is the strong form.

(a) Arrow's impossibility theorem (`arrow`). With at least three alternatives and a finite electorate, every social
welfare function on the unrestricted domain of strict profiles that satisfies weak Pareto and independence of
irrelevant alternatives (IIA) is dictatorial. Proof: Geanakoplos's pivotal voter (extremal lemma `extremal`, pivotal
voter `pivotal`, the pivot dictates every pair `arrow`). A dictator violates equal standing: with two or more
voters no dictatorial rule is anonymous (`Dictator.not_anonymous`), so no rule ranking three or more options is
Pareto, IIA and anonymous at once (`no_fair_ranking`, `no_fair_ranking_card`). Each of Arrow's conditions is needed:
- Pareto: the rule that ties everything is IIA, anonymous and not dictatorial (`tie_iia`, `tie_anonymous`,
  `tie_not_dictatorial`, `tie_not_pareto`);
- IIA: the Borda count is Pareto and anonymous (`borda_pareto`, `borda_anonymous`), hence by Arrow not IIA
  (`borda_not_iia`);
- three alternatives: with at most two, pairwise majority is a social welfare function that is Pareto, IIA,
  anonymous and not dictatorial (`pairMajority_*`);
- the unrestricted domain: on single-peaked profiles majority is a strict linear order that is Pareto, IIA, anonymous
  and not dictatorial ((c) below).
A corollary for every electorate of two or more: pairwise majority (with ties) is not transitive on some profile
(`majority_intransitive`), since it is Pareto, IIA and anonymous.

(b) Condorcet's paradox (`condorcet_cycle`). Three voters ranking any three distinct options x, y, z as
xyz, yzx, zxy give strict majorities x over y, y over z and z over x. So majority is not transitive
(`condorcet_not_transitive`) and no option is unbeaten (`condorcet_no_winner`). Pairwise majority therefore needs an
agenda or a completion rule, and the agenda decides: voting the three in successive pairs, each option wins under
some order of the agenda (`agenda_decides`). Whoever sets the agenda picks the outcome.

(c) Black's median voter theorem. Preferences single-peaked on a line (`SinglePeaked`): on each side of a voter's
peak, nearer is better. With an odd electorate a median peak exists (`exists_median`); it beats every other option
by a strict majority (`median_beats`), so it is the unique Condorcet winner (`black`, `winner_unique`); and strict
majority is transitive (`maj_trans_sp`), indeed a strict linear order (`majPref`). That majority rule on this domain
is Pareto, IIA, anonymous (`maj_pareto`, `maj_iia`, `maj_anonymous`) and, with three or more voters, not dictatorial
(`sp_not_dictatorial`): the domain where majority over many options works. Oddness is needed for the median
(`even_no_winner`: two voters, no strict Condorcet winner); single-peakedness is needed (the Condorcet profile).
Consistency: every peak carries a single-peaked preference (`leftFirst`, `leftFirst_sp`).

(d) The Gibbard–Satterthwaite theorem (`gibbard_satterthwaite`). With a finite electorate and at least three
alternatives, every onto, strategy-proof social choice function on the unrestricted domain has a dictator. Proof by
reduction to (a): strategy-proofness gives Maskin monotonicity (`sp_mono`), unanimity and weak Pareto for choice
(`sp_unanimous`, `sp_weakPareto`); lifting a pair to the top of every ballot turns the rule into a ranking
(`gsSWF`) that is Pareto and IIA (`gsSWF_pareto`, `gsSWF_iia`); Arrow gives it a dictator, who dictates the choice
(`gs_dictator`). Hence every onto non-dictatorial rule, and every onto anonymous rule with two or more voters, is
manipulable (`manipulable`, `manipulable_of_anonymous`; a dictated choice is not anonymous,
`ChoiceDictator.not_anonymous`).

Every result is about all strict preferences; the veil, choosers and welfare do not enter, so "every chooser" does
not arise. Axioms used: propext, Classical.choice, Quot.sound only.

Not derivable: which of Arrow's conditions the constitution relaxes. The mathematics says only that one must go.
Suggested priority rule (below the veil, as a tie-break among procedures): keep weak Pareto (the veil's efficiency)
and anonymity (equal standing) and relax IIA, by a Condorcet-consistent rule whose completion rule for cycles and
whose agenda are fixed in advance by law; decide one-dimensional questions (amounts, rates, dates) issue by issue by
majority, which there picks the median and is coherent (c). By (d) no such rule is immune to strategic voting over
three or more options, so the code should not rely on sincere ballots there; on one-dimensional issues the median
rule is the exception (a known result, Moulin 1980, not proved here).
-/
import Lex.Axioms

namespace Lex.Arrow

universe u v

/-- A strict (linear) preference over the alternatives `α`: `rel a b` says `a` is strictly preferred to `b`. It is
irreflexive, transitive and total on distinct alternatives. -/
structure Pref (α : Type v) where
  rel : α → α → Prop
  irrefl : ∀ a, ¬ rel a a
  trans : ∀ {a b c}, rel a b → rel b c → rel a c
  total : ∀ {a b}, a ≠ b → rel a b ∨ rel b a

namespace Pref

variable {α : Type v}

/-- A strict preference is asymmetric. -/
theorem asymm (p : Pref α) {a b : α} (h : p.rel a b) : ¬ p.rel b a :=
  fun h' => p.irrefl a (p.trans h h')

/-- Only distinct alternatives are strictly ranked. -/
theorem ne (p : Pref α) {a b : α} (h : p.rel a b) : a ≠ b := by
  rintro rfl
  exact p.irrefl a h

/-- For distinct alternatives, `b` is preferred to `a` exactly when `a` is not preferred to `b`. -/
theorem rel_swap (p : Pref α) {a b : α} (hab : a ≠ b) : p.rel b a ↔ ¬ p.rel a b :=
  ⟨p.asymm, fun h => (p.total hab).resolve_left h⟩

/-- `lex f p` ranks by `f` first (a lower value is better) and breaks ties by `p`. Every modified ballot in this
module is built this way. -/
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

/-- Under `lex f p`, a lower `f` value is preferred. -/
theorem lex_of_lt {f : α → ℕ} {p : Pref α} {a b : α} (h : f a < f b) : (lex f p).rel a b := Or.inl h

/-- Under `lex f p`, alternatives with equal `f` values keep their order under `p`. -/
theorem lex_iff_of_eq {f : α → ℕ} {p : Pref α} {a b : α} (h : f a = f b) : (lex f p).rel a b ↔ p.rel a b :=
  ⟨fun h' => h'.elim (fun h' => absurd h' (by omega)) And.right, fun h' => Or.inr ⟨h, h'⟩⟩

/-- The strict preference pulled back from an injective map into a linear order. -/
def ofEmb {β : Type*} [LinearOrder β] (e : α ↪ β) : Pref α where
  rel a b := e a < e b
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total hab := lt_or_gt_of_ne (e.injective.ne hab)

/-- Some strict preference over any set of alternatives (from the well-ordering theorem). -/
noncomputable def base (α : Type v) : Pref α := ofEmb embeddingToCardinal

/-- `b` is ranked first. -/
def First (p : Pref α) (b : α) : Prop := ∀ x, x ≠ b → p.rel b x

/-- `b` is ranked last. -/
def Last (p : Pref α) (b : α) : Prop := ∀ x, x ≠ b → p.rel x b

variable [DecidableEq α]

/-- `p` with `b` moved to the top, the rest in their order. -/
def toFirst (p : Pref α) (b : α) : Pref α := lex (fun x => if x = b then 0 else 1) p

/-- `p` with `b` moved to the bottom, the rest in their order. -/
def toLast (p : Pref α) (b : α) : Pref α := lex (fun x => if x = b then 1 else 0) p

/-- Moving `b` to the top puts it first. -/
theorem toFirst_first (p : Pref α) (b : α) : (p.toFirst b).First b :=
  fun x hx => lex_of_lt (by simp [hx])

/-- Moving `b` to the bottom puts it last. -/
theorem toLast_last (p : Pref α) (b : α) : (p.toLast b).Last b :=
  fun x hx => lex_of_lt (by simp [hx])

/-- Moving `b` to the top keeps the order of every pair not involving `b`. -/
theorem toFirst_rel (p : Pref α) {b x y : α} (hx : x ≠ b) (hy : y ≠ b) : (p.toFirst b).rel x y ↔ p.rel x y :=
  lex_iff_of_eq (by simp [hx, hy])

/-- Moving `b` to the bottom keeps the order of every pair not involving `b`. -/
theorem toLast_rel (p : Pref α) {b x y : α} (hx : x ≠ b) (hy : y ≠ b) : (p.toLast b).rel x y ↔ p.rel x y :=
  lex_iff_of_eq (by simp [hx, hy])

end Pref

open Pref

/-- A profile: one strict preference for each voter. -/
abbrev Profile (ι : Type u) (α : Type v) := ι → Pref α

/-- A social welfare function on the unrestricted domain: every profile of strict preferences is turned into a
social weak order `R P` (`R P a b`: society ranks `a` at least as high as `b`), complete and transitive. Ties are
allowed, so impossibility results for it are the strong form. -/
structure SWF (ι : Type u) (α : Type v) where
  R : Profile ι α → α → α → Prop
  total : ∀ P a b, R P a b ∨ R P b a
  trans : ∀ P {a b c}, R P a b → R P b c → R P a c

namespace SWF

variable {ι : Type u} {α : Type v} (F : SWF ι α)

/-- Weak Pareto: if every voter prefers `a` to `b`, society strictly prefers `a` to `b`. -/
def WeakPareto : Prop := ∀ (P : Profile ι α) a b, (∀ i, (P i).rel a b) → ¬ F.R P b a

/-- Independence of irrelevant alternatives: society's ranking of `a` and `b` depends only on how each voter ranks
`a` and `b`. -/
def IIA : Prop :=
  ∀ (P P' : Profile ι α) a b, (∀ i, ((P i).rel a b ↔ (P' i).rel a b) ∧ ((P i).rel b a ↔ (P' i).rel b a)) →
    (F.R P a b ↔ F.R P' a b)

/-- Voter `d` is a dictator: society strictly prefers whatever `d` strictly prefers. -/
def Dictator (d : ι) : Prop := ∀ (P : Profile ι α) a b, (P d).rel a b → ¬ F.R P b a

/-- The rule has a dictator. -/
def Dictatorial : Prop := ∃ d, F.Dictator d

/-- Anonymity (equal standing of voters): permuting the voters' ballots does not change society's ranking. -/
def Anonymous : Prop := ∀ (σ : Equiv.Perm ι) (P : Profile ι α) a b, F.R (fun i => P (σ i)) a b ↔ F.R P a b

variable {F}

/-- IIA, used: if every voter ranks `a` against `b` alike in two profiles, society ranks `b` against `a` alike. -/
theorem IIA.agree (hI : F.IIA) {P P' : Profile ι α} {a b : α} (hab : a ≠ b)
    (h : ∀ i, (P i).rel a b ↔ (P' i).rel a b) : F.R P b a ↔ F.R P' b a :=
  hI P P' b a fun i => ⟨by rw [(P i).rel_swap hab, (P' i).rel_swap hab, h i], h i⟩

/-- IIA, used: if every voter ranks `a` against `b` alike in two profiles, society ranks `a` against `b` alike. -/
theorem IIA.agree' (hI : F.IIA) {P P' : Profile ι α} {a b : α} (hab : a ≠ b)
    (h : ∀ i, (P i).rel a b ↔ (P' i).rel a b) : F.R P a b ↔ F.R P' a b :=
  hI P P' a b fun i => ⟨h i, by rw [(P i).rel_swap hab, (P' i).rel_swap hab, h i]⟩

end SWF

open SWF

section Arrow

variable {ι : Type u} {α : Type v} {F : SWF ι α}

/-- Society ranks `b` strictly above every other alternative. -/
def SocFirst (F : SWF ι α) (P : Profile ι α) (b : α) : Prop := ∀ x, x ≠ b → ¬ F.R P x b

/-- Society ranks `b` strictly below every other alternative. -/
def SocLast (F : SWF ι α) (P : Profile ι α) (b : α) : Prop := ∀ x, x ≠ b → ¬ F.R P b x

/-- The core of the extremal lemma: if every voter ranks `b` first or last, society cannot rank some `a` at least as
high as `b` and `b` at least as high as some other `c`. (Move `c` above `a` for everyone, keeping `b` where it is:
by IIA society still has `a ≥ b ≥ c`, so `a ≥ c`, against Pareto.) -/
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

/-- **The extremal lemma.** With three or more alternatives, if every voter ranks `b` first or last, society ranks
`b` strictly first or strictly last. -/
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

/-- The profile in which the voters in `S` move `b` to the top of their ballots in `P0` and the others move it to
the bottom. -/
def split [DecidableEq ι] [DecidableEq α] (P0 : Profile ι α) (b : α) (S : Finset ι) : Profile ι α :=
  fun i => if i ∈ S then (P0 i).toFirst b else (P0 i).toLast b

/-- In a split profile every voter ranks `b` first or last. -/
theorem split_ext [DecidableEq ι] [DecidableEq α] (P0 : Profile ι α) (b : α) (S : Finset ι) (i : ι) :
    (split P0 b S i).First b ∨ (split P0 b S i).Last b := by
  unfold split
  split_ifs
  · exact Or.inl (toFirst_first _ b)
  · exact Or.inr (toLast_last _ b)

/-- In two split profiles with the same set `S`, every voter ranks each `x` against `b` alike. -/
theorem split_rel_b [DecidableEq ι] [DecidableEq α] (P P0 : Profile ι α) (b : α) (S : Finset ι) (i : ι) {x : α}
    (hx : x ≠ b) : (split P b S i).rel x b ↔ (split P0 b S i).rel x b := by
  unfold split
  split_ifs
  · exact iff_of_false (((P i).toFirst b).asymm (toFirst_first _ b x hx))
      (((P0 i).toFirst b).asymm (toFirst_first _ b x hx))
  · exact iff_of_true (toLast_last _ b x hx) (toLast_last _ b x hx)

/-- A split profile keeps every voter's order of pairs not involving `b`. -/
theorem split_rel_off [DecidableEq ι] [DecidableEq α] (P : Profile ι α) (b : α) (S : Finset ι) (i : ι) {x y : α}
    (hx : x ≠ b) (hy : y ≠ b) : (split P b S i).rel x y ↔ (P i).rel x y := by
  unfold split
  split_ifs
  · exact toFirst_rel _ hx hy
  · exact toLast_rel _ hx hy

/-- Moving `b` to the top voter by voter: if society ranks `b` first once the voters in `S` have moved it up, some
voter `d` is pivotal: with `T` moved up society ranks `b` not first, with `d` added it ranks `b` first. -/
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

/-- The pivotal voter dictates every pair not involving `b`. Given a profile `P` in which `d` prefers `a` to `c`,
build one in which `d` ranks `a`, then `b`, then `c`, and every other voter moves `b` to where it is in the split
profiles: by IIA society has `a` above `b` (as in the profile before `d`'s move) and `b` above `c` (as after it), so
`a` above `c`, and by IIA again in `P`. -/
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

/-- **The pivotal voter.** For every alternative `b` there is a voter `d` who dictates every pair not involving `b`,
and two profiles that differ only in `d`'s ballot, with society ranking `b` last in the first and first in the
second. -/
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

/-- **Arrow's impossibility theorem.** With at least three alternatives and a finite electorate, every social
welfare function on the unrestricted domain of strict preference profiles that satisfies weak Pareto and
independence of irrelevant alternatives has a dictator. (The social ranking may have ties; the electorate may have
any finite size, and with one voter that voter is the dictator.) -/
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
  -- the pivot for `c` is the pivot for `b0`, whenever `c` differs from `b0` and from some `z ≠ b0`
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

/-- **Arrow's theorem, by count.** With at least three alternatives and a finite electorate, every Pareto and IIA
social welfare function is dictatorial. -/
theorem arrow_card [Fintype ι] [Fintype α] (h3 : 3 ≤ Fintype.card α) (F : SWF ι α) (hPar : F.WeakPareto)
    (hI : F.IIA) : F.Dictatorial := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := (Fintype.two_lt_card_iff (α := α)).1 (by omega)
  exact arrow ⟨a, b, c, hab, hbc, hac⟩ F hPar hI

/-- **A dictatorship violates equal standing.** With two or more voters and two or more alternatives, a rule with a
dictator is not anonymous: swapping the dictator's ballot with another voter's changes the outcome. -/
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

/-- **No fair ranking of three or more options.** With at least two voters and at least three alternatives, no
social welfare function is weakly Pareto, IIA and anonymous at once: the constitution must choose which condition to
relax. -/
theorem no_fair_ranking [Fintype ι] (h2 : ∃ i j : ι, i ≠ j) (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ F.Anonymous) := by
  rintro ⟨hPar, hI, hA⟩
  obtain ⟨d, hd⟩ := arrow h3 F hPar hI
  obtain ⟨a, b, -, hab, -, -⟩ := h3
  exact hd.not_anonymous h2 ⟨a, b, hab⟩ hA

/-- **No fair ranking, by count.** With at least two voters and at least three alternatives, no social welfare
function is weakly Pareto, IIA and anonymous. -/
theorem no_fair_ranking_card [Fintype ι] [Fintype α] (h2 : 2 ≤ Fintype.card ι) (h3 : 3 ≤ Fintype.card α)
    (F : SWF ι α) : ¬ (F.WeakPareto ∧ F.IIA ∧ F.Anonymous) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := (Fintype.two_lt_card_iff (α := α)).1 (by omega)
  exact no_fair_ranking ((Fintype.one_lt_card_iff (α := ι)).1 (by omega)) ⟨a, b, c, hab, hbc, hac⟩ F

end Arrow

/-! ### Pareto is needed: the rule that ties everything -/

section Tie

variable {ι : Type u} {α : Type v}

/-- The rule that ties every pair of alternatives, whatever the ballots. -/
def tie : SWF ι α where
  R _ _ _ := True
  total _ _ _ := Or.inl trivial
  trans _ {_ _ _} _ _ := trivial

/-- The tie rule satisfies IIA. -/
theorem tie_iia : (tie : SWF ι α).IIA := fun _ _ _ _ _ => Iff.rfl

/-- The tie rule is anonymous. -/
theorem tie_anonymous : (tie : SWF ι α).Anonymous := fun _ _ _ _ => Iff.rfl

/-- With two alternatives, the tie rule has no dictator. -/
theorem tie_not_dictatorial (hα : ∃ a b : α, a ≠ b) : ¬ (tie : SWF ι α).Dictatorial := by
  classical
  rintro ⟨d, hd⟩
  obtain ⟨a, b, hab⟩ := hα
  exact hd (fun _ => (base α).toFirst a) a b (toFirst_first _ a b (Ne.symm hab)) trivial

/-- With two alternatives, the tie rule violates weak Pareto: so Arrow's theorem needs Pareto. -/
theorem tie_not_pareto (hα : ∃ a b : α, a ≠ b) : ¬ (tie : SWF ι α).WeakPareto := by
  classical
  intro hP
  obtain ⟨a, b, hab⟩ := hα
  exact hP (fun _ => (base α).toFirst a) a b (fun _ => toFirst_first _ a b (Ne.symm hab)) trivial

end Tie

/-! ### Counting voters, and pairwise majority -/

section Count

variable {ι : Type u} {α : Type v} [Fintype ι]

open Classical in
/-- The number of voters who strictly prefer `a` to `b`. -/
noncomputable def count (P : Profile ι α) (a b : α) : ℕ :=
  (Finset.univ.filter fun i => (P i).rel a b).card

/-- Every voter prefers `a` to `b`, or `b` to `a`, so the two counts add up to the electorate. -/
theorem count_add (P : Profile ι α) {a b : α} (hab : a ≠ b) : count P a b + count P b a = Fintype.card ι := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => (P i).rel a b)
  have e : (Finset.univ.filter fun i => ¬ (P i).rel a b) = Finset.univ.filter fun i => (P i).rel b a :=
    Finset.filter_congr fun i _ => ((P i).rel_swap hab).symm
  rw [e, Finset.card_univ] at h
  unfold count
  convert h using 3

/-- A set of voters who all prefer `a` to `b` is no larger than the count of such voters. -/
theorem card_le_count (P : Profile ι α) {a b : α} (S : Finset ι) (h : ∀ i ∈ S, (P i).rel a b) :
    S.card ≤ count P a b := by
  classical
  unfold count
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, h i hi⟩

/-- If every voter who prefers `a` to `b` under `P` prefers `c` to `d` under `Q`, the first count is no larger. -/
theorem count_le_count {P Q : Profile ι α} {a b c d : α} (h : ∀ i, (P i).rel a b → (Q i).rel c d) :
    count P a b ≤ count Q c d := by
  classical
  unfold count
  exact Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, h i (Finset.mem_filter.1 hi).2⟩

/-- The count depends only on how each voter ranks the pair. -/
theorem count_congr {P Q : Profile ι α} {a b : α} (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) :
    count P a b = count Q a b :=
  le_antisymm (count_le_count fun i => (h i).1) (count_le_count fun i => (h i).2)

/-- If every voter prefers `a` to `b`, the count is the whole electorate. -/
theorem count_all (P : Profile ι α) {a b : α} (h : ∀ i, (P i).rel a b) : count P a b = Fintype.card ι :=
  le_antisymm (by unfold count; exact Finset.card_le_univ _)
    (by simpa using card_le_count P Finset.univ fun i _ => h i)

/-- Permuting the ballots does not change any count. -/
theorem count_perm (σ : Equiv.Perm ι) (P : Profile ι α) (a b : α) :
    count (fun i => P (σ i)) a b = count P a b := by
  unfold count
  exact Finset.card_equiv σ fun i => by simp

/-- Strict pairwise majority: more voters prefer `a` to `b` than `b` to `a`. -/
def Maj (P : Profile ι α) (a b : α) : Prop := count P b a < count P a b

/-- Strict majority is asymmetric. -/
theorem Maj.asymm {P : Profile ι α} {a b : α} (h : Maj P a b) : ¬ Maj P b a := fun h' => lt_asymm h h'

/-- Strict majority holds only between distinct alternatives. -/
theorem Maj.ne {P : Profile ι α} {a b : α} (h : Maj P a b) : a ≠ b := by
  rintro rfl
  exact lt_irrefl _ h

/-- With an odd electorate there are no majority ties: between distinct alternatives one has a strict majority. -/
theorem maj_or (P : Profile ι α) (hodd : Odd (Fintype.card ι)) {a b : α} (hab : a ≠ b) : Maj P a b ∨ Maj P b a := by
  have := count_add P hab
  obtain ⟨k, hk⟩ := hodd
  unfold Maj
  omega

/-- If every voter prefers `a` to `b` (and there is a voter), a strict majority prefers `a` to `b`. -/
theorem maj_of_all [Nonempty ι] (P : Profile ι α) {a b : α} (h : ∀ i, (P i).rel a b) : Maj P a b := by
  have h1 := count_all P h
  have h2 := count_add P ((P (Classical.arbitrary ι)).ne (h _))
  have h3 : 0 < Fintype.card ι := Fintype.card_pos
  unfold Maj
  omega

/-- **Pairwise majority (with ties) is not transitive** for any electorate of two or more and any three
alternatives: on some profile `a` ties or beats `b`, `b` ties or beats `c`, and `c` strictly beats `a`. Otherwise it
would be a social welfare function that is Pareto, IIA and anonymous, against `no_fair_ranking`. -/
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

/-- **No majority cycle through an option nobody ranks last.** If no voter ranks `m` below both `u` and `w`, then a
strict majority for `u` over `m` rules out a strict majority for `w` over `u`. (Any voter for `u` over `m` is for
`u` over `w`, and any voter for `w` over `u` is for `m` over `u`.) -/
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

/-- Majority is weakly Pareto with an odd electorate (which has a voter): on every domain, single-peaked or not. -/
theorem maj_pareto (hodd : Odd (Fintype.card ι)) (P : Profile ι α) {a b : α} (h : ∀ i, (P i).rel a b) :
    Maj P a b := by
  have : Nonempty ι := Fintype.card_pos_iff.1 hodd.pos
  exact maj_of_all P h

/-- Majority satisfies IIA: the majority between `a` and `b` depends only on how each voter ranks `a` and `b`. -/
theorem maj_iia {P Q : Profile ι α} {a b : α} (h : ∀ i, (P i).rel a b ↔ (Q i).rel a b) (hab : a ≠ b) :
    Maj P a b ↔ Maj Q a b := by
  have h' : ∀ i, (P i).rel b a ↔ (Q i).rel b a := fun i => by
    rw [(P i).rel_swap hab, (Q i).rel_swap hab, h i]
  unfold Maj
  rw [count_congr h, count_congr h']

/-- Majority is anonymous: permuting the ballots changes no majority. -/
theorem maj_anonymous (σ : Equiv.Perm ι) (P : Profile ι α) (a b : α) : Maj (fun i => P (σ i)) a b ↔ Maj P a b := by
  unfold Maj
  rw [count_perm, count_perm]

end Count

/-! ### Three alternatives are needed: pairwise majority on two -/

section Pair

variable {ι : Type u} {α : Type v} [Fintype ι]

/-- Pairwise majority with ties, as a social welfare function where among any three alternatives two coincide
(at most two alternatives). -/
noncomputable def pairMajority (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) : SWF ι α where
  R P a b := count P b a ≤ count P a b
  total _ _ _ := le_total _ _
  trans P {a b c} h1 h2 := by
    rcases hα a b c with rfl | rfl | rfl
    · exact h2
    · exact h1
    · exact le_refl _

/-- With at most two alternatives, majority is weakly Pareto (given a voter). -/
theorem pairMajority_pareto [Nonempty ι] (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) :
    (pairMajority hα : SWF ι α).WeakPareto := by
  intro P a b h
  have := maj_of_all P h
  unfold Maj at this
  show ¬ count P a b ≤ count P b a
  omega

/-- With at most two alternatives, majority satisfies IIA. -/
theorem pairMajority_iia (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) : (pairMajority hα : SWF ι α).IIA := by
  intro P P' a b h
  show count P b a ≤ count P a b ↔ count P' b a ≤ count P' a b
  rw [count_congr fun i => (h i).1, count_congr fun i => (h i).2]

/-- With at most two alternatives, majority is anonymous. -/
theorem pairMajority_anonymous (hα : ∀ a b c : α, a = b ∨ b = c ∨ a = c) :
    (pairMajority hα : SWF ι α).Anonymous := by
  intro σ P a b
  show count (fun i => P (σ i)) b a ≤ count (fun i => P (σ i)) a b ↔ count P b a ≤ count P a b
  rw [count_perm, count_perm]

/-- With two voters or more, majority has no dictator: so Arrow's theorem needs three alternatives. -/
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

/-! ### IIA is needed: the Borda count -/

section Borda

variable {ι : Type u} {α : Type v} [Fintype ι] [Fintype α]

open Classical in
/-- A voter's Borda score for `a`: the number of alternatives it ranks below `a`. -/
noncomputable def bordaPoints (p : Pref α) (a : α) : ℕ := (Finset.univ.filter fun x => p.rel a x).card

/-- The Borda count: society ranks alternatives by their total Borda score. -/
noncomputable def borda : SWF ι α where
  R P a b := ∑ i, bordaPoints (P i) b ≤ ∑ i, bordaPoints (P i) a
  total _ _ _ := le_total _ _
  trans _ {_ _ _} h1 h2 := h2.trans h1

/-- A voter who prefers `a` to `b` gives `a` more Borda points than `b`. -/
theorem bordaPoints_lt (p : Pref α) {a b : α} (h : p.rel a b) : bordaPoints p b < bordaPoints p a := by
  classical
  unfold bordaPoints
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨b, ?_, ?_⟩)
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ x, p.trans h (Finset.mem_filter.1 hx).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ b, h⟩
  · intro hb
    exact p.irrefl b (Finset.mem_filter.1 hb).2

/-- The Borda count is weakly Pareto (given a voter). -/
theorem borda_pareto [Nonempty ι] : (borda : SWF ι α).WeakPareto := by
  intro P a b h
  show ¬ ∑ i, bordaPoints (P i) a ≤ ∑ i, bordaPoints (P i) b
  exact not_le.2 (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => bordaPoints_lt (P i) (h i))

/-- The Borda count is anonymous. -/
theorem borda_anonymous : (borda : SWF ι α).Anonymous := by
  intro σ P a b
  show ∑ i, bordaPoints (P (σ i)) b ≤ ∑ i, bordaPoints (P (σ i)) a ↔
    ∑ i, bordaPoints (P i) b ≤ ∑ i, bordaPoints (P i) a
  rw [Equiv.sum_comp σ (fun i => bordaPoints (P i) b), Equiv.sum_comp σ (fun i => bordaPoints (P i) a)]

/-- **The Borda count violates IIA** with two or more voters and three or more alternatives: it is Pareto and
anonymous, so by Arrow's theorem it cannot be IIA. So Arrow's theorem needs IIA. -/
theorem borda_not_iia (h2 : 2 ≤ Fintype.card ι) (h3 : 3 ≤ Fintype.card α) : ¬ (borda : SWF ι α).IIA := by
  intro hI
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact no_fair_ranking_card h2 h3 borda ⟨borda_pareto, hI, borda_anonymous⟩

end Borda

/-! ### (b) Condorcet's paradox -/

section Condorcet

variable {α : Type v}

open Classical in
/-- Ranks `a`, `b`, `c` first, second and third, everything else after. -/
noncomputable def rank3 (a b c : α) (t : α) : ℕ :=
  if t = a then 0 else if t = b then 1 else if t = c then 2 else 3

/-- The Condorcet profile: three voters ranking `x y z`, `y z x` and `z x y`. -/
noncomputable def condorcet (x y z : α) : Profile (Fin 3) α := fun i =>
  (base α).lex (if i = 0 then rank3 x y z else if i = 1 then rank3 y z x else rank3 z x y)

/-- Among three voters, two who prefer `a` to `b` make a strict majority. -/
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

/-- **Condorcet's paradox.** With three voters ranking three distinct options `x y z`, `y z x` and `z x y`, strict
majorities prefer `x` to `y`, `y` to `z`, and `z` to `x`: pairwise majority cycles. -/
theorem condorcet_cycle {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Maj (condorcet x y z) x y ∧ Maj (condorcet x y z) y z ∧ Maj (condorcet x y z) z x := by
  refine ⟨maj_of_two _ (i := 0) (j := 2) (by decide) ?_ ?_, maj_of_two _ (i := 0) (j := 1) (by decide) ?_ ?_,
    maj_of_two _ (i := 1) (j := 2) (by decide) ?_ ?_⟩ <;>
    refine Pref.lex_of_lt ?_ <;>
    simp [rank3, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]

/-- **Pairwise majority is not transitive**: in the Condorcet profile `x` beats `y` and `y` beats `z`, but `x` does
not beat `z`. -/
theorem condorcet_not_transitive {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Maj (condorcet x y z) x y ∧ Maj (condorcet x y z) y z ∧ ¬ Maj (condorcet x y z) x z := by
  obtain ⟨h1, h2, h3⟩ := condorcet_cycle hxy hyz hxz
  exact ⟨h1, h2, h3.asymm⟩

/-- **No Condorcet winner**: in the Condorcet profile every option is beaten by some option by a strict majority. So
"choose the option no majority rejects" chooses nothing. -/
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
/-- A vote between two options: `a` wins if a strict majority prefers it, otherwise `b`. -/
noncomputable def duel {ι : Type u} [Fintype ι] (P : Profile ι α) (a b : α) : α := if Maj P a b then a else b

/-- A successive-pairs agenda: `a` against `b`, then the winner against `c`. -/
noncomputable def agenda {ι : Type u} [Fintype ι] (P : Profile ι α) (a b c : α) : α := duel P (duel P a b) c

/-- **The agenda decides.** In the Condorcet profile, voting in successive pairs, each of the three options wins under
some order of the agenda: `x, y` then `z` gives `z`; `y, z` then `x` gives `x`; `z, x` then `y` gives `y`. So
pairwise majority over three or more options needs an agenda or a completion rule, and whoever sets the agenda picks
the outcome. -/
theorem agenda_decides {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    agenda (condorcet x y z) x y z = z ∧ agenda (condorcet x y z) y z x = x ∧
      agenda (condorcet x y z) z x y = y := by
  obtain ⟨h1, h2, h3⟩ := condorcet_cycle hxy hyz hxz
  simp [agenda, duel, h1, h2, h3, h1.asymm, h2.asymm, h3.asymm]

end Condorcet

/-! ### (c) Single-peaked preferences: Black's median voter theorem -/

section SinglePeaked

variable {ι : Type u} {α : Type v} [Fintype ι] [LinearOrder α]

/-- `p` is single-peaked on the line `α` with peak `t`: on each side of `t`, an alternative nearer to `t` is
preferred. -/
def SinglePeaked (p : Pref α) (t : α) : Prop :=
  (∀ x y, y < x → x ≤ t → p.rel x y) ∧ (∀ x y, x < y → t ≤ x → p.rel x y)

/-- The peak is the voter's favourite. -/
theorem SinglePeaked.top {p : Pref α} {t : α} (h : SinglePeaked p t) {x : α} (hx : x ≠ t) : p.rel t x := by
  rcases hx.lt_or_gt with hx | hx
  · exact h.1 t x hx le_rfl
  · exact h.2 t x hx le_rfl

/-- `m` lies strictly between `u` and `w` on the line. -/
def Btw (u m w : α) : Prop := (u < m ∧ m < w) ∨ (w < m ∧ m < u)

/-- A single-peaked voter never ranks the middle one of three alternatives last. -/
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

/-- Of three distinct points on a line, one lies between the other two. -/
theorem btw3 {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Btw a b c ∨ Btw b c a ∨ Btw c a b := by
  unfold Btw
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2 <;> rcases hac.lt_or_gt with h3 | h3 <;>
    first | (exfalso; order) | tauto

/-- **Majority is transitive on single-peaked profiles** with an odd electorate: if strict majorities prefer `a` to
`b` and `b` to `c`, a strict majority prefers `a` to `c`. -/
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

/-- **Majority is a strict linear order** on single-peaked profiles with an odd electorate: the social ranking that
pairwise majority gives is irreflexive, transitive and complete. -/
def majPref (P : Profile ι α) (pk : ι → α) (hsp : ∀ i, SinglePeaked (P i) (pk i)) (hodd : Odd (Fintype.card ι)) :
    Pref α where
  rel := Maj P
  irrefl _ h := lt_irrefl _ h
  trans h1 h2 := maj_trans_sp P pk hsp hodd h1 h2
  total hab := maj_or P hodd hab

/-- `m` is a median of the peaks: more than half of the peaks lie at or left of `m`, and more than half at or right
of it. -/
def IsMedian (pk : ι → α) (m : α) : Prop :=
  Fintype.card ι < 2 * (Finset.univ.filter fun i => pk i ≤ m).card ∧
    Fintype.card ι < 2 * (Finset.univ.filter fun i => m ≤ pk i).card

/-- **A median peak exists** when the electorate is odd. -/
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

/-- **The median beats every other option.** If preferences are single-peaked and `m` is a median of the peaks, a
strict majority prefers `m` to every other alternative. -/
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

/-- A Condorcet winner (an option a strict majority prefers to each other option) is unique. -/
theorem winner_unique (P : Profile ι α) {m m' : α} (hm : ∀ x, x ≠ m → Maj P m x) (hm' : ∀ x, x ≠ m' → Maj P m' x) :
    m = m' := by
  by_contra h
  exact (hm m' (Ne.symm h)).asymm (hm' m h)

/-- **Black's median voter theorem.** If preferences are single-peaked on a line and the electorate is odd, pairwise
majority has a Condorcet winner, the median peak, which is the only one; and strict majority is transitive. -/
theorem black (P : Profile ι α) (pk : ι → α) (hsp : ∀ i, SinglePeaked (P i) (pk i)) (hodd : Odd (Fintype.card ι)) :
    (∃ m, IsMedian pk m ∧ (∀ x, x ≠ m → Maj P m x) ∧ ∀ m', (∀ x, x ≠ m' → Maj P m' x) → m' = m) ∧
      ∀ a b c, Maj P a b → Maj P b c → Maj P a c := by
  obtain ⟨m, hm⟩ := exists_median pk hodd
  have hw := fun x (hx : x ≠ m) => median_beats P pk hsp hm hx
  exact ⟨⟨m, hm, hw, fun m' hm' => winner_unique P hm' hw⟩, fun a b c => maj_trans_sp P pk hsp hodd⟩

/-- The single-peaked preference with peak `t` that ranks everything at or left of `t` (nearest first) above
everything right of it (nearest first). -/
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

/-- `leftFirst t` is single-peaked with peak `t`: single-peaked profiles exist for every choice of peaks, so the
premise of Black's theorem is consistent. -/
theorem leftFirst_sp (t : α) : SinglePeaked (leftFirst t) t := by
  refine ⟨fun x y hyx hxt => Or.inl ⟨hxt, Or.inr hyx⟩, fun x y hxy htx => ?_⟩
  rcases le_or_gt x t with hx | hx
  · exact Or.inl ⟨hx, Or.inl (lt_of_le_of_lt htx hxy)⟩
  · exact Or.inr ⟨hx, hx.trans hxy, hxy⟩

/-- **Majority on single-peaked profiles has no dictator** with three or more voters: for every voter `d` and any
two options `a < b`, there is a single-peaked profile in which `d` prefers `a` to `b` and a strict majority prefers
`b` to `a`. -/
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

/-- **Oddness is needed.** With two voters whose peaks are `a < b` (each single-peaked), no option is a strict
Condorcet winner: `a` and `b` tie, and every other option loses to `a` or to `b`. -/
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

/-! ### (d) Gibbard–Satterthwaite -/

section GS

variable {ι : Type u} {α : Type v}

/-- A social choice function: one outcome for every profile of strict preferences (the unrestricted domain). -/
abbrev SCF (ι : Type u) (α : Type v) := Profile ι α → α

/-- Strategy-proofness: no voter can obtain an outcome it strictly prefers by reporting a ballot other than its
own preference. -/
def StrategyProof [DecidableEq ι] (f : SCF ι α) : Prop :=
  ∀ (P : Profile ι α) (i : ι) (q : Pref α), ¬ (P i).rel (f (Function.update P i q)) (f P)

/-- The rule is onto: every alternative is chosen at some profile. -/
def Onto (f : SCF ι α) : Prop := ∀ a, ∃ P, f P = a

/-- Voter `d` dictates the choice: the outcome is always `d`'s favourite. -/
def ChoiceDictator (f : SCF ι α) (d : ι) : Prop := ∀ (P : Profile ι α) x, x ≠ f P → (P d).rel (f P) x

/-- **A dictated choice violates equal standing.** With two or more voters and two or more alternatives, a social
choice function with a dictator is not anonymous. -/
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

/-- Each voter moves the alternatives in `S` to the top of its ballot, keeping its order within `S` and below. -/
def lift [DecidableEq α] (P : Profile ι α) (S : Finset α) : Profile ι α :=
  fun i => (P i).lex fun x => if x ∈ S then 0 else 1

/-- Lifting keeps the order within `S`. -/
theorem lift_in [DecidableEq α] (P : Profile ι α) (S : Finset α) (i : ι) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    (lift P S i).rel x y ↔ (P i).rel x y :=
  Pref.lex_iff_of_eq (by simp [hx, hy])

/-- After lifting, everything in `S` is above everything outside it. -/
theorem lift_out [DecidableEq α] (P : Profile ι α) (S : Finset α) (i : ι) {x y : α} (hx : x ∈ S) (hy : y ∉ S) :
    (lift P S i).rel x y :=
  Pref.lex_of_lt (by simp [hx, hy])

/-- An alternative of `S` that a voter prefers to `y` stays preferred to `y` after lifting `S`. -/
theorem lift_of_rel [DecidableEq α] (P : Profile ι α) {S : Finset α} {i : ι} {x y : α} (hx : x ∈ S)
    (h : (P i).rel x y) : (lift P S i).rel x y := by
  by_cases hy : y ∈ S
  · exact (lift_in P S i hx hy).2 h
  · exact lift_out P S i hx hy

/-- Lifting a smaller set `S ⊆ T` keeps every alternative of `S` above whatever it was above after lifting `T`. -/
theorem lift_mono [DecidableEq α] (P : Profile ι α) {S T : Finset α} (hST : S ⊆ T) {i : ι} {x y : α} (hx : x ∈ S)
    (h : (lift P T i).rel x y) : (lift P S i).rel x y := by
  by_cases hy : y ∈ S
  · exact (lift_in P S i hx hy).2 ((lift_in P T i (hST hx) (hST hy)).1 h)
  · exact lift_out P S i hx hy

variable [DecidableEq ι] {f : SCF ι α}

/-- **Monotonicity, one voter.** Under a strategy-proof rule, if `a` is chosen and one voter changes its ballot so
that everything it ranked below `a` stays below `a`, then `a` is still chosen. -/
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

/-- **Monotonicity (Maskin).** Under a strategy-proof rule, if `a` is chosen at `P` and in `P'` every voter still
ranks `a` above everything it ranked `a` above in `P`, then `a` is chosen at `P'`. -/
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

/-- **Unanimity.** An onto strategy-proof rule chooses `a` whenever every voter ranks `a` first. -/
theorem sp_unanimous [Fintype ι] (hf : StrategyProof f) (hon : Onto f) {P : Profile ι α} {a : α}
    (h : ∀ i, (P i).First a) : f P = a := by
  obtain ⟨P0, hP0⟩ := hon a
  exact sp_mono hf hP0 fun i x hx => h i x (Ne.symm ((P0 i).ne hx))

/-- **Weak Pareto for choice.** An onto strategy-proof rule never chooses `b` when every voter prefers some `a`
to `b`. -/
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

/-- An onto strategy-proof rule chooses from the lifted set. -/
theorem lift_mem [Fintype ι] [DecidableEq α] (hf : StrategyProof f) (hon : Onto f) (P : Profile ι α)
    {S : Finset α} {x : α} (hx : x ∈ S) : f (lift P S) ∈ S := by
  by_contra hy
  exact sp_weakPareto hf hon (fun h : x = f (lift P S) => hy (h ▸ hx)) (fun i => lift_out P S i hx hy) rfl

/-- The ranking an onto strategy-proof rule induces: `a` is ranked at least as high as `b` when the rule chooses
`a` once every voter lifts `a` and `b` to the top. -/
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

/-- The induced ranking is weakly Pareto. -/
theorem gsSWF_pareto [Fintype ι] [DecidableEq α] [Nonempty ι] (hf : StrategyProof f) (hon : Onto f) :
    (gsSWF f hf hon).WeakPareto := by
  intro P a b h
  have hab : a ≠ b := (P (Classical.arbitrary ι)).ne (h _)
  rintro (hba | hba)
  · exact hab hba.symm
  · rw [Finset.pair_comm] at hba
    exact sp_weakPareto hf hon hab (fun i => (lift_in P {a, b} i (by simp) (by simp)).2 (h i)) hba

/-- The induced ranking satisfies IIA. -/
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

/-- A dictator of the induced ranking dictates the choice. -/
theorem gs_dictator [Fintype ι] [DecidableEq α] (hf : StrategyProof f) (hon : Onto f) {d : ι}
    (hd : (gsSWF f hf hon).Dictator d) : ChoiceDictator f d := by
  intro P x hx
  by_contra hn
  have h1 : (P d).rel x (f P) := ((P d).total hx).resolve_right hn
  exact hd P x (f P) h1 (Or.inr (sp_mono hf rfl fun i y hy => lift_of_rel P (Finset.mem_insert_self _ _) hy))

/-- **The Gibbard–Satterthwaite theorem.** With a finite electorate and at least three alternatives, every onto,
strategy-proof social choice function on the unrestricted domain of strict preferences has a dictator. Proof: the
rule induces a ranking (`gsSWF`) that is Pareto and IIA, Arrow's theorem gives it a dictator, and that voter
dictates the choice. -/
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

/-- **Every fair choice among three or more options is manipulable.** With a finite electorate and at least three
alternatives, an onto social choice function without a dictator can be manipulated: at some profile some voter gets
an outcome it strictly prefers by misreporting. -/
theorem manipulable [Fintype ι] (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c) (f : SCF ι α) (hon : Onto f)
    (hnd : ∀ d, ¬ ChoiceDictator f d) :
    ∃ (P : Profile ι α) (i : ι) (q : Pref α), (P i).rel (f (Function.update P i q)) (f P) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd⟩ := gibbard_satterthwaite h3 f hon hcon
  exact hnd d hd

/-- **Every anonymous onto choice among three or more options is manipulable**, with two or more voters: anonymity
(equal standing) rules out a dictator. -/
theorem manipulable_of_anonymous [Fintype ι] (h2 : ∃ i j : ι, i ≠ j) (h3 : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    (f : SCF ι α) (hon : Onto f) (hA : ∀ (σ : Equiv.Perm ι) (P : Profile ι α), f (fun i => P (σ i)) = f P) :
    ∃ (P : Profile ι α) (i : ι) (q : Pref α), (P i).rel (f (Function.update P i q)) (f P) := by
  refine manipulable h3 f hon fun d hd => hd.not_anonymous h2 ?_ hA
  obtain ⟨a, b, -, hab, -, -⟩ := h3
  exact ⟨a, b, hab⟩

end GS

end Lex.Arrow
