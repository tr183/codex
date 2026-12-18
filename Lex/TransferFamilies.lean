import Lex.OrdinalSuffering

namespace Lex.TransferFamilies

open Contract MenuModels

variable {W : World} {C : Contract W} {S : Set C.Law} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} (fam : C.Law → Prop)

def Same (a b : C.Law) : Prop := (fam a ↔ fam b)

theorem iff_of_two {p q r : Prop} (h₁ : ¬ (p ↔ q)) (h₂ : ¬ (q ↔ r)) : (p ↔ r) := by
  tauto

theorem suff_family (hneg : ∀ a ∈ S, ∀ b ∈ S, Same fam a b → negS C a = negS C b)
    (hx : ∀ a ∈ S, ∀ b ∈ S, ¬ Same fam a b → ¬ ExcusedV C id a b)
    {a b : C.Law} (ha : a ∈ S) (hb : b ∈ S) (hab : ¬ Same fam a b) :
    SufferingTest C id S a ↔ ¬ SuperiorP C (negS C b) (negS C a) := by
  constructor
  · intro h hsup
    exact hx a ha b hb hab (h b hb hsup)
  · intro hn l hl hsup
    exfalso
    by_cases hla : Same fam l a
    · rw [hneg l hl a ha hla] at hsup
      exact OrdinalSuffering.not_superiorP_self _ hsup
    · have hlb : Same fam l b := iff_of_two hla hab
      rw [hneg l hl b hb hlb] at hsup
      exact hn hsup

theorem suff_pair (hx : ∀ a ∈ S, ∀ b ∈ S, ¬ Same fam a b → ¬ ExcusedV C id a b)
    {a b : C.Law} (ha : a ∈ S) (hb : b ∈ S) (hab : ¬ Same fam a b) :
    SufferingTest C id {a, b} a ↔ ¬ SuperiorP C (negS C b) (negS C a) := by
  constructor
  · intro h hsup
    exact hx a ha b hb hab (h b (Or.inr rfl) hsup)
  · intro hn l hl hsup
    rcases hl with rfl | hl
    · exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · rw [Set.mem_singleton_iff.1 hl] at hsup
      exact absurd hsup hn

theorem outdoes_same {s f r fl : C.Law → Prop} {a b : C.Law} (hs : s a ↔ s b) (hf : f a ↔ f b) (hr : r a ↔ r b) :
    Outdoes s f r fl a b ↔ (fl b ∧ ¬ fl a) := by
  unfold Outdoes
  constructor
  · rintro ⟨-, h | h | h | h⟩
    · exact absurd (hs.2 h.1) h.2
    · exact absurd (hf.2 h.1) h.2
    · exact absurd (hr.2 h.1) h.2
    · exact h
  · intro h
    exact ⟨⟨hs.1, hf.1, hr.1, fun _ => h.1⟩, Or.inr (Or.inr (Or.inr h))⟩

theorem outdoes_irrefl {s f r fl : C.Law → Prop} {a : C.Law} : ¬ Outdoes s f r fl a a := by
  rintro ⟨-, h | h | h | h⟩ <;> exact h.2 h.1

theorem outdone_rep {s f r fl : C.Law → Prop} (Y : Set C.Law) {a b₀ : C.Law} (hb₀ : b₀ ∈ Y)
    (hc : ∀ b ∈ Y, (s b ↔ s b₀) ∧ (f b ↔ f b₀) ∧ (r b ↔ r b₀)) (hrep : fl b₀ ↔ ∃ b ∈ Y, fl b) :
    (∃ b ∈ Y, Outdoes s f r fl a b) ↔ Outdoes s f r fl a b₀ := by
  constructor
  · rintro ⟨b, hb, ⟨h1, h2⟩⟩
    obtain ⟨hs, hf, hr⟩ := hc b hb
    have hfl : fl b → fl b₀ := fun h => hrep.2 ⟨b, hb, h⟩
    refine ⟨⟨fun x => hs.1 (h1.1 x), fun x => hf.1 (h1.2.1 x), fun x => hr.1 (h1.2.2.1 x),
      fun x => hfl (h1.2.2.2 x)⟩, ?_⟩
    rcases h2 with h | h | h | h
    · exact Or.inl ⟨hs.1 h.1, h.2⟩
    · exact Or.inr (Or.inl ⟨hf.1 h.1, h.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hr.1 h.1, h.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hfl h.1, h.2⟩))
  · intro h
    exact ⟨b₀, hb₀, h⟩

structure TwoFamilies (S : Set C.Law) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : Prop where
  neg : ∀ a ∈ S, ∀ b ∈ S, Same fam a b → negS C a = negS C b
  noExcuse : ∀ a ∈ S, ∀ b ∈ S, ¬ Same fam a b → ¬ ExcusedV C id a b
  free : ∀ a ∈ S, ∀ b ∈ S, Same fam a b → (WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b)
  rights : ∀ a ∈ S, ∀ b ∈ S, Same fam a b → (RightsTest C a ↔ RightsTest C b)

variable {fam}

theorem TwoFamilies.suff (H : TwoFamilies fam S compt lift) {a b : C.Law} (ha : a ∈ S) (hb : b ∈ S)
    (hab : Same fam a b) : SufferingTest C id S a ↔ SufferingTest C id S b := by
  constructor
  · intro h l hl hsup
    by_cases hlb : Same fam l b
    · rw [H.neg l hl b hb hlb] at hsup
      exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · have hsup' : SuperiorP C (id (negS C l)) (id (negS C a)) := by
        rw [H.neg a ha b hb hab]; exact hsup
      exact absurd (h l hl hsup') (H.noExcuse a ha l hl fun e => hlb (e.symm.trans hab))
  · intro h l hl hsup
    by_cases hla : Same fam l a
    · rw [H.neg l hl a ha hla] at hsup
      exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · have hsup' : SuperiorP C (id (negS C l)) (id (negS C b)) := by
        rw [← H.neg a ha b hb hab]; exact hsup
      exact absurd (h l hl hsup') (H.noExcuse b hb l hl fun e => hla (e.symm.trans hab.symm))

theorem family_od (H : TwoFamilies fam S compt lift) (a : C.Law) :
    a ∈ OrderOfDecision C id S compt lift t ↔
      a ∈ S ∧ (Floor C t a ∨ ∀ b ∈ S, Same fam b a → ¬ Floor C t b) ∧
        ∀ b ∈ S, ¬ Same fam b a → ¬ Outdoes (SufferingTest C id S) (WeighedFreedomStrict C compt lift)
          (RightsTest C) (Floor C t) a b := by
  rw [od_eq_of_results (SufferingTest C id S) (WeighedFreedomStrict C compt lift) (RightsTest C) (Floor C t)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_, fun b hb _ => h b hb⟩
    by_cases hfa : Floor C t a
    · exact Or.inl hfa
    · refine Or.inr fun b hb hba hfb => h b hb ?_
      exact (outdoes_same (H.suff ha hb hba.symm) (H.free a ha b hb hba.symm) (H.rights a ha b hb hba.symm)).2
        ⟨hfb, hfa⟩
  · rintro ⟨ha, hfl, hx⟩
    refine ⟨ha, fun b hb hd => ?_⟩
    by_cases hba : Same fam b a
    · have := (outdoes_same (H.suff ha hb hba.symm) (H.free a ha b hb hba.symm) (H.rights a ha b hb hba.symm)).1 hd
      rcases hfl with h | h
      · exact this.2 h
      · exact h b hb hba this.1
    · exact hx b hb hba hd

theorem family_od_pair (H : TwoFamilies fam S compt lift) {a b₀ : C.Law} (ha : a ∈ S) (hb₀ : b₀ ∈ S)
    (hab : ¬ Same fam a b₀) (hrep : Floor C t b₀ ↔ ∃ b ∈ S, Same fam b b₀ ∧ Floor C t b) :
    a ∈ OrderOfDecision C id S compt lift t ↔
      (Floor C t a ∨ ∀ b ∈ S, Same fam b a → ¬ Floor C t b) ∧
        a ∈ OrderOfDecision C id {a, b₀} compt lift t := by
  have hsa : SufferingTest C id S a ↔ SufferingTest C id {a, b₀} a :=
    (suff_family fam H.neg H.noExcuse ha hb₀ hab).trans (suff_pair fam H.noExcuse ha hb₀ hab).symm
  have hba : ¬ Same fam b₀ a := fun h => hab h.symm
  have hsb : SufferingTest C id S b₀ ↔ SufferingTest C id {a, b₀} b₀ := by
    have h1 := suff_family fam H.neg H.noExcuse hb₀ ha hba
    have h2 : SufferingTest C id {a, b₀} b₀ ↔ ¬ SuperiorP C (negS C a) (negS C b₀) := by
      rw [Set.pair_comm]
      exact suff_pair fam H.noExcuse hb₀ ha hba
    exact h1.trans h2.symm

  set Y := {b | b ∈ S ∧ Same fam b b₀}
  have hcY : ∀ b ∈ Y, (SufferingTest C id S b ↔ SufferingTest C id S b₀) ∧
      (WeighedFreedomStrict C compt lift b ↔ WeighedFreedomStrict C compt lift b₀) ∧
        (RightsTest C b ↔ RightsTest C b₀) := fun b hb =>
    ⟨H.suff hb.1 hb₀ hb.2, H.free b hb.1 b₀ hb₀ hb.2, H.rights b hb.1 b₀ hb₀ hb.2⟩
  have hrepY : Floor C t b₀ ↔ ∃ b ∈ Y, Floor C t b := by
    rw [hrep]
    constructor
    · rintro ⟨b, hb, hs, hf⟩; exact ⟨b, ⟨hb, hs⟩, hf⟩
    · rintro ⟨b, ⟨hb, hs⟩, hf⟩; exact ⟨b, hb, hs, hf⟩
  have hrepOut := outdone_rep (s := SufferingTest C id S) (f := WeighedFreedomStrict C compt lift)
    (r := RightsTest C) (fl := Floor C t) (a := a) Y ⟨hb₀, (Iff.rfl : fam b₀ ↔ fam b₀)⟩ hcY hrepY

  have hpair : a ∈ OrderOfDecision C id {a, b₀} compt lift t ↔
      ¬ Outdoes (SufferingTest C id S) (WeighedFreedomStrict C compt lift) (RightsTest C) (Floor C t) a b₀ := by
    rw [od_eq_of_results (S := {a, b₀}) (SufferingTest C id S) (WeighedFreedomStrict C compt lift) (RightsTest C)
      (Floor C t) (fun l hl => by
        rcases hl with rfl | hl
        · exact hsa.symm
        · rw [Set.mem_singleton_iff.1 hl]; exact hsb.symm)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
    constructor
    · rintro ⟨-, h⟩
      exact h b₀ (Or.inr rfl)
    · intro h
      refine ⟨Or.inl rfl, fun b hb hd => ?_⟩
      rcases hb with rfl | hb
      · exact outdoes_irrefl hd
      · rw [Set.mem_singleton_iff.1 hb] at hd
        exact h hd
  rw [family_od H a, hpair]
  constructor
  · rintro ⟨-, hfl, hx⟩
    exact ⟨hfl, hx b₀ hb₀ hba⟩
  · rintro ⟨hfl, hx⟩
    exact ⟨ha, hfl, fun b hb hbn hd => hx (hrepOut.1 ⟨b, ⟨hb, iff_of_two hbn hab⟩, hd⟩)⟩

theorem family_od_single (H : TwoFamilies fam S compt lift) (hone : ∀ a ∈ S, ∀ b ∈ S, Same fam a b) (a : C.Law) :
    a ∈ OrderOfDecision C id S compt lift t ↔
      a ∈ S ∧ (Floor C t a ∨ ∀ b ∈ S, ¬ Floor C t b) := by
  rw [family_od H a]
  constructor
  · rintro ⟨ha, hfl, -⟩
    refine ⟨ha, hfl.imp id fun h b hb => h b hb (hone b hb a ha)⟩
  · rintro ⟨ha, hfl⟩
    exact ⟨ha, hfl.imp id fun h b hb _ => h b hb, fun b hb hn => absurd (hone b hb a ha) hn⟩

end Lex.TransferFamilies
