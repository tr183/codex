import Lex.Bridges
import Lex.Assemble
import Lex.Lineages
import Lex.Family
import Lex.Torts

open Finset Filter

namespace Lex.CopiesPair

open RetreatRegion (GainCovers gain_covers_iff)

section Weights

variable {W : World} {C : Contract W}

theorem gainCovers_scale {k P Q P' Q' f c wA wD : ℝ} (hk : 0 < k) (hP : P' = k * P) (hQ : Q' = k * Q) :
    GainCovers P' Q' f c wA wD ↔ GainCovers P Q f c wA wD := by
  subst hP; subst hQ; exact Bridges.Shift.gainCovers_smul hk

theorem chance_mul_copies' {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) :
    C.chance a * (copies a : ℝ) = C.chance d * (copies d : ℝ) :=
  Contract.chance_mul_copies_eq C ha hd

theorem gainCovers_copies {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) {f c wA wD : ℝ} :
    GainCovers (C.chance a) (C.chance d) f c wA wD ↔ GainCovers (copies d : ℝ) (copies a : ℝ) f c wA wD := by
  have e := chance_mul_copies' (C := C) ha hd
  have hca := C.chance_pos a
  have hkd : (0 : ℝ) < copies d := by exact_mod_cast copies_pos d
  have hca' := hca.ne'
  refine (gainCovers_scale (k := (copies d : ℝ) / C.chance a) (div_pos hkd hca) ?_ ?_).symm
  · field_simp
  · field_simp
    linarith

theorem chance_lt_iff_copies {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) {u v : ℝ} :
    C.chance a * u < C.chance d * v ↔ (copies d : ℝ) * u < (copies a : ℝ) * v := by
  have e := chance_mul_copies' (C := C) ha hd
  have hka : (0 : ℝ) < copies a := by exact_mod_cast copies_pos a
  have hkd : (0 : ℝ) < copies d := by exact_mod_cast copies_pos d
  have hS : 0 < C.chance a * (copies a : ℝ) := mul_pos (C.chance_pos a) hka
  have e1 : C.chance a * u * ((copies a : ℝ) * copies d) = (C.chance a * copies a) * (copies d * u) := by ring
  have e2 : C.chance d * v * ((copies a : ℝ) * copies d) = (C.chance a * copies a) * (copies a * v) := by
    rw [e]; ring
  rw [← mul_lt_mul_iff_of_pos_right (mul_pos hka hkd), e1, e2]
  exact mul_lt_mul_iff_of_pos_left hS

theorem chance_le_iff_copies {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) {u v : ℝ} :
    C.chance a * u ≤ C.chance d * v ↔ (copies d : ℝ) * u ≤ (copies a : ℝ) * v := by
  rw [← not_lt, ← not_lt, chance_lt_iff_copies hd ha]

theorem chance_le_iff_copies_ge {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) :
    C.chance a ≤ C.chance d ↔ copies d ≤ copies a := by
  have k := chance_le_iff_copies (C := C) ha hd (u := 1) (v := 1)
  simp only [mul_one] at k
  rw [k]; exact Nat.cast_le

theorem chance_lt_iff_copies_gt {a d : W.Being} (ha : W.kind a ≠ .animal) (hd : W.kind d ≠ .animal) :
    C.chance a < C.chance d ↔ copies d < copies a := by
  have k := chance_lt_iff_copies (C := C) ha hd (u := 1) (v := 1)
  simp only [mul_one] at k
  rw [k]; exact Nat.cast_lt

end Weights

section PairOn

variable {W : World} {C : Contract W}

open Classical in

noncomputable def emass (C : Contract W) (E : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states, if E s then C.prob s else 0

theorem emass_pos {E : C.State → Prop} (h : ∃ s, E s) : 0 < emass C E := by
  obtain ⟨s₀, hs₀⟩ := h
  unfold emass
  refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · split_ifs
    · exact (C.prob_pos s).le
    · exact le_rfl
  · simp only [hs₀, ↓reduceIte]; exact C.prob_pos s₀

structure PairOn (C : Contract W) (l l' : C.Law) (E : C.State → Prop) (a d : W.Being) (ba bd f c : ℝ) : Prop where
  ne : a ≠ d
  gain : 0 ≤ f
  loss : 0 ≤ c
  happens : ∃ s, E s
  a_before : ∀ s, E s → C.welfare l' s a = ba
  a_after : ∀ s, E s → C.welfare l s a = ba + f
  d_before : ∀ s, E s → C.welfare l' s d = bd
  d_after : ∀ s, E s → C.welfare l s d = bd - c
  off : ∀ s b, ¬ E s → C.welfare l s b = C.welfare l' s b
  rest : ∀ s b, b ≠ a → b ≠ d → C.welfare l s b = C.welfare l' s b

variable {l l' : C.Law} {E : C.State → Prop} {a d : W.Being} {ba bd f c : ℝ}

theorem PairOn.value_sub_unif (h : PairOn C l l' E a d ba bd f c) :
    ∀ᶠ T in atTop, ∀ φ : ℝ → ℝ, C.value T φ l - C.value T φ l' =
      (emass C E * C.chance a) * (φ (ba + f) - φ (ba + f - f)) -
        (emass C E * C.chance d) * (φ bd - φ (bd - c)) := by
  classical
  have hS : ∀ s b, b ∉ ({a, d} : Finset W.Being) → C.welfare l s b = C.welfare l' s b := fun s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact h.rest s b hb.1 hb.2
  refine (Filter.eventually_ge_atTop (({a, d} : Finset W.Being).sup W.gen)).mono fun T hT' φ => ?_
  have hT := Contract.value_sub_eq_delta _ hS φ fun _ hb => (Finset.le_sup hb).trans hT'
  rw [hT, add_sub_cancel_right]
  unfold Contract.delta emass
  have key : ∀ s ∈ C.states, ∑ b ∈ ({a, d} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) =
      (if E s then C.prob s else 0) * (C.chance a * (φ (ba + f) - φ ba) - C.chance d * (φ bd - φ (bd - c))) := by
    intro s _
    rw [Finset.sum_pair h.ne]
    by_cases hs : E s
    · simp only [hs, ↓reduceIte]
      rw [h.a_after s hs, h.a_before s hs, h.d_after s hs, h.d_before s hs]; ring
    · simp only [hs, ↓reduceIte]
      rw [h.off s a hs, h.off s d hs]; ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul]
  ring

theorem PairOn.value_sub (h : PairOn C l l' E a d ba bd f c) (φ : ℝ → ℝ) :
    ∀ᶠ T in atTop, C.value T φ l - C.value T φ l' =
      (emass C E * C.chance a) * (φ (ba + f) - φ (ba + f - f)) -
        (emass C E * C.chance d) * (φ bd - φ (bd - c)) :=
  h.value_sub_unif.mono fun _ hT => hT φ

theorem PairOn.exact (h : PairOn C l l' E a d ba bd f c) :
    (C.Prefers l l' ↔ GainCovers (C.chance a) (C.chance d) f c (ba + f) bd) ∧
    (C.Prefers l' l ↔ GainCovers (C.chance d) (C.chance a) c f bd (ba + f)) ∧
    (C.Superior l l' ↔ GainCovers (C.chance a) (C.chance d) f c (ba + f) bd ∧
        ¬ GainCovers (C.chance d) (C.chance a) c f bd (ba + f)) ∧
    (C.Superior l' l ↔ GainCovers (C.chance d) (C.chance a) c f bd (ba + f) ∧
        ¬ GainCovers (C.chance a) (C.chance d) f c (ba + f) bd) := by
  have hm := emass_pos (C := C) h.happens
  have k := RetreatRegion.superior_iff_of_eq (mul_pos hm (C.chance_pos a)).le (mul_pos hm (C.chance_pos d)).le
    h.gain h.loss (wA := ba + f) (wD := bd) h.value_sub_unif
  simp only [Bridges.Shift.gainCovers_smul hm] at k
  exact k

theorem PairOn.exact_copies (h : PairOn C l l' E a d ba bd f c) (ha : W.kind a ≠ .animal)
    (hd : W.kind d ≠ .animal) :
    (C.Prefers l l' ↔ GainCovers (copies d : ℝ) (copies a : ℝ) f c (ba + f) bd) ∧
    (C.Prefers l' l ↔ GainCovers (copies a : ℝ) (copies d : ℝ) c f bd (ba + f)) ∧
    (C.Superior l l' ↔ GainCovers (copies d : ℝ) (copies a : ℝ) f c (ba + f) bd ∧
        ¬ GainCovers (copies a : ℝ) (copies d : ℝ) c f bd (ba + f)) ∧
    (C.Superior l' l ↔ GainCovers (copies a : ℝ) (copies d : ℝ) c f bd (ba + f) ∧
        ¬ GainCovers (copies d : ℝ) (copies a : ℝ) f c (ba + f) bd) := by
  have k := h.exact
  rw [gainCovers_copies ha hd, gainCovers_copies hd ha] at k
  exact k

end PairOn

section Fraud

variable {W : World} {C : Contract W}
variable {lE lV : C.Law} {x y : W.Being} {vE pE lose take : ℝ}

theorem PairOn.consentDefect (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hng : take ≤ lose)
    (hlow : vE ≤ pE - take) : Contracts.ConsentDefect C x y lE lV := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b hbx hby => (h.rest s b hby hbx).ge⟩
  · rw [h.a_before s hs, h.d_after s hs, h.a_after s hs]
    exact ⟨hlow, by linarith [h.gain]⟩
  · rw [h.a_before s hs, h.d_after s hs, h.a_after s hs, h.d_before s hs]
    linarith
  · exact ⟨(h.off s x hs).ge, (h.off s y hs).ge⟩

theorem voidable_prefers_iff (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) :
    C.Prefers lV lE ↔ GainCovers (C.chance y) (C.chance x) lose take (vE + lose) pE :=
  h.exact.1

theorem voidable_prefers_iff_copies (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) :
    C.Prefers lV lE ↔ GainCovers (copies x : ℝ) (copies y : ℝ) lose take (vE + lose) pE :=
  (h.exact_copies hy hx).1

theorem not_gainCovers_of_lt {P Q f c wA wD : ℝ} (hP : 0 ≤ P) (hf : 0 ≤ f) (hlt : P * f < Q * c) :
    ¬ GainCovers P Q f c wA wD := by
  rintro (h0 | ⟨-, hle⟩)
  · nlinarith [mul_nonneg hP hf]
  · have : P * (f - max (wA - wD) 0) ≤ P * f :=
      mul_le_mul_of_nonneg_left (by linarith [le_max_right (wA - wD) 0]) hP
    linarith

theorem voidable_not_prefers (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hlt : C.chance y * lose < C.chance x * take) : ¬ C.Prefers lV lE := by
  rw [voidable_prefers_iff h]
  exact not_gainCovers_of_lt (C.chance_pos y).le h.gain hlt

theorem voidable_not_prefers_copies (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hlt : (copies x : ℝ) * lose < (copies y : ℝ) * take) :
    ¬ C.Prefers lV lE :=
  voidable_not_prefers h ((chance_lt_iff_copies hy hx).2 hlt)

theorem enforcement_superior (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hng : take ≤ lose)
    (hpoor : pE - take ≤ vE) (hlt : C.chance y * lose < C.chance x * take) : C.Superior lE lV := by
  refine h.exact.2.2.2.2 ⟨Or.inr ⟨by rw [add_sub_cancel_right]; exact hpoor, ?_⟩,
    not_gainCovers_of_lt (C.chance_pos y).le h.gain hlt⟩
  rw [max_eq_right (by linarith)]
  rw [sub_zero]; exact hlt.le

theorem voidable_not_justified_copies (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hng : take ≤ lose) (hpoor : pE - take ≤ vE)
    (hlt : (copies x : ℝ) * lose < (copies y : ℝ) * take) (hlE : lE ∈ C.feasible) :
    C.Superior lE lV ∧ ¬ C.Justified lV := by
  have hs := enforcement_superior h hng hpoor ((chance_lt_iff_copies hy hx).2 hlt)
  exact ⟨hs, Contract.not_justified_of_superior hlE hs⟩

theorem consentDefect_reversed (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take)
    (hx : W.kind x ≠ .animal) (hy : W.kind y ≠ .animal) (hng : take ≤ lose) (hb : vE = pE - take)
    (hlt : (copies x : ℝ) * lose < (copies y : ℝ) * take) (hlE : lE ∈ C.feasible) :
    Contracts.ConsentDefect C x y lE lV ∧ C.Superior lE lV ∧ ¬ C.Justified lV :=
  ⟨h.consentDefect hng hb.le, voidable_not_justified_copies h hx hy hng hb.ge hlt hlE⟩

theorem fraud_split (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hng : take ≤ lose)
    (htake : 0 < take) (hlow : vE < pE - take) (hlt : C.chance y * lose < C.chance x * take) :
    ¬ C.Superior lV lE ∧ ¬ C.Superior lE lV := by
  refine ⟨fun hs => voidable_not_prefers h hlt hs.1, fun hs => ?_⟩
  have k := h.exact.2.1.1 hs.1
  rcases k with h0 | ⟨hle, -⟩
  · have : 0 < C.chance y * lose := mul_pos (C.chance_pos y) (by linarith)
    linarith
  · rw [add_sub_cancel_right] at hle
    linarith

theorem voidable_superior (h : PairOn C lV lE (fun s => C.bad s x) y x vE pE lose take) (hlose : 0 < lose)
    (hlow : vE < pE - take)
    (hcov : C.chance x * take + C.chance y * max (vE + lose - pE) 0 ≤ C.chance y * lose)
    (hlV : lV ∈ C.feasible) : C.Superior lV lE ∧ ¬ C.Justified lE := by
  have hs : C.Superior lV lE := by
    refine h.exact.2.2.1.2 ⟨Or.inr ⟨by rw [add_sub_cancel_right]; exact hlow.le, by rw [mul_sub]; linarith⟩, ?_⟩
    rintro (h0 | ⟨hle, -⟩)
    · have : 0 < C.chance y * lose := mul_pos (C.chance_pos y) hlose
      linarith
    · rw [add_sub_cancel_right] at hle
      linarith
  exact ⟨hs, Contract.not_justified_of_superior hlV hs⟩

end Fraud

section Transfers

variable {W : World} {C : Contract W}

theorem sum_pair_le_w {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hpair : w x * f x + w y * f y ≤ w x * g x + w y * g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b ≤ ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

theorem sum_pair_lt_w {β : Type*} [DecidableEq β] {U : Finset β} {x y : β} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hpair : w x * f x + w y * f y < w x * g x + w y * g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b := by
  have hy' : y ∈ U.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
  have ef := Finset.add_sum_erase U (fun b => w b * f b) hx
  have eg := Finset.add_sum_erase U (fun b => w b * g b) hx
  have ef' := Finset.add_sum_erase (U.erase x) (fun b => w b * f b) hy'
  have eg' := Finset.add_sum_erase (U.erase x) (fun b => w b * g b) hy'
  have h2 : ∑ b ∈ (U.erase x).erase y, w b * f b ≤ ∑ b ∈ (U.erase x).erase y, w b * g b :=
    Finset.sum_le_sum fun b hb => by
      obtain ⟨hby, hb'⟩ := Finset.mem_erase.1 hb
      obtain ⟨hbx, hbU⟩ := Finset.mem_erase.1 hb'
      exact mul_le_mul_of_nonneg_left (hrest b hbU hbx hby) (hw b)
  linarith

structure PairsW (C : Contract W) (l l' : C.Law) (a d : C.State → W.Being) : Prop where
  ne : ∀ s, a s ≠ d s
  up : ∀ s, C.welfare l s (a s) ≤ C.welfare l' s (a s)
  down : ∀ s, C.welfare l' s (d s) ≤ C.welfare l s (d s)
  covers : ∀ s, GainCovers (C.chance (a s)) (C.chance (d s)) (C.welfare l' s (a s) - C.welfare l s (a s))
    (C.welfare l s (d s) - C.welfare l' s (d s)) (C.welfare l' s (a s)) (C.welfare l s (d s))
  rest : ∀ s b, b ≠ a s → b ≠ d s → C.welfare l s b ≤ C.welfare l' s b

variable {l l' : C.Law} {a d : C.State → W.Being}

theorem PairsW.pair (h : PairsW C l l' a d) {φ : ℝ → ℝ} (hφ : Chooser φ) (s : C.State) :
    C.chance (a s) * φ (C.welfare l s (a s)) + C.chance (d s) * φ (C.welfare l s (d s)) ≤
      C.chance (a s) * φ (C.welfare l' s (a s)) + C.chance (d s) * φ (C.welfare l' s (d s)) := by
  have k := (gain_covers_iff (C.chance_pos (a s)).le (C.chance_pos (d s)).le (sub_nonneg.2 (h.up s))
    (sub_nonneg.2 (h.down s))).2 (h.covers s) φ hφ
  rw [sub_sub_cancel, sub_sub_cancel] at k
  linarith

theorem PairsW.prefers (h : PairsW C l l' a d) : C.Prefers l' l := by
  classical
  refine (Contract.eventually_mem_pairs a d).mono fun T hT φ hφ => ?_
  unfold Contract.value
  refine Finset.sum_le_sum fun s _ => ?_
  have hw : ∀ b, 0 ≤ C.prob s * C.chance b := fun b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le
  have k := sum_pair_le_w (hT s).1 (hT s).2 (h.ne s) (fun b => C.prob s * C.chance b)
    (fun b => φ (C.welfare l s b)) (fun b => φ (C.welfare l' s b)) hw (by
      have := mul_le_mul_of_nonneg_left (h.pair hφ s) (C.prob_pos s).le
      linarith)
    (fun b _ hba hbd => hφ.1 (h.rest s b hba hbd))
  exact k

variable {lN lS : C.Law} {p r : W.Being} {t : C.State → ℝ}

structure Transfer (C : Contract W) (lN lS : C.Law) (p r : W.Being) (t : C.State → ℝ) : Prop where
  ne : p ≠ r
  pays : ∀ s, C.welfare lS s p = C.welfare lN s p - t s
  gets : ∀ s, C.welfare lS s r = C.welfare lN s r + t s
  nonneg : ∀ s, 0 ≤ t s
  means : ∀ s, C.welfare lN s r ≤ C.welfare lN s p - t s
  rest : ∀ s b, b ≠ p → b ≠ r → C.welfare lN s b ≤ C.welfare lS s b

theorem transfer_prefers_of_chance_le (h : Transfer C lN lS p r t) (hch : C.chance p ≤ C.chance r) :
    C.Prefers lS lN := by
  refine PairsW.prefers (a := fun _ => r) (d := fun _ => p) ⟨fun _ => h.ne.symm, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s b hbr hbp => h.rest s b hbp hbr⟩
  · rw [h.gets]; linarith [h.nonneg s]
  · rw [h.pays]; linarith [h.nonneg s]
  · rw [h.gets, h.pays]
    right
    refine ⟨by linarith [h.means s], ?_⟩
    rw [max_eq_right (by linarith [h.means s])]
    have e1 : C.welfare lN s r + t s - C.welfare lN s r - 0 = t s := by ring
    have e2 : C.welfare lN s p - (C.welfare lN s p - t s) = t s := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hch (h.nonneg s)

theorem transfer_superior_of_chance_lt (h : Transfer C lN lS p r t) (hch : C.chance p < C.chance r)
    (hpos : ∃ s, 0 < t s) : C.Superior lS lN := by
  classical
  refine ⟨transfer_prefers_of_chance_le h hch.le, id, chooser_id, ?_⟩
  obtain ⟨s₀, hs₀⟩ := hpos
  refine (Contract.eventually_mem_pair p r).mono fun T ⟨hp, hr⟩ => ?_
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
  · have hw : ∀ b, 0 ≤ C.prob s * C.chance b := fun b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le
    refine sum_pair_le_w hp hr h.ne (fun b => C.prob s * C.chance b) _ _ hw ?_ fun b _ hbp hbr => h.rest s b hbp hbr
    simp only [id, h.pays s, h.gets s]
    have := mul_nonneg (C.prob_pos s).le (mul_nonneg (sub_nonneg.2 hch.le) (h.nonneg s))
    linarith
  · have hw : ∀ b, 0 ≤ C.prob s₀ * C.chance b := fun b => (mul_pos (C.prob_pos s₀) (C.chance_pos b)).le
    refine sum_pair_lt_w hp hr h.ne (fun b => C.prob s₀ * C.chance b) _ _ hw ?_
      fun b _ hbp hbr => h.rest s₀ b hbp hbr
    simp only [id, h.pays s₀, h.gets s₀]
    have := mul_pos (C.prob_pos s₀) (mul_pos (sub_pos.2 hch) hs₀)
    linarith

theorem transfer_not_prefers_of_chance_lt (h : Transfer C lN lS p r t) (hch : C.chance r < C.chance p)
    (hpos : ∃ s, 0 < t s) (hsame : ∀ s b, b ≠ p → b ≠ r → C.welfare lS s b = C.welfare lN s b) :
    ¬ C.Prefers lS lN := by
  classical
  intro hP
  have hS : ∀ s b, b ∉ ({p, r} : Finset W.Being) → C.welfare lS s b = C.welfare lN s b := fun s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    exact hsame s b hb.1 hb.2
  obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and (Contract.eventually_value_sub _ hS id)).exists
  have hd : Contract.delta C {p, r} id lS lN = ∑ s ∈ C.states, C.prob s * ((C.chance r - C.chance p) * t s) := by
    unfold Contract.delta
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_pair h.ne]
    simp only [id, h.pays s, h.gets s]
    ring
  obtain ⟨s₀, hs₀⟩ := hpos
  have hneg : ∑ s ∈ C.states, C.prob s * ((C.chance r - C.chance p) * t s) < 0 := by
    refine Finset.sum_neg' (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (h.nonneg s))
    · exact mul_neg_of_pos_of_neg (C.prob_pos s₀) (mul_neg_of_neg_of_pos (by linarith) hs₀)
  rw [hd] at h2
  linarith

theorem transfer_prefers_copies (h : Transfer C lN lS p r t) (hp : W.kind p ≠ .animal) (hr : W.kind r ≠ .animal)
    (hk : copies r ≤ copies p) : C.Prefers lS lN :=
  transfer_prefers_of_chance_le h ((chance_le_iff_copies_ge hp hr).2 hk)

theorem transfer_superior_copies (h : Transfer C lN lS p r t) (hp : W.kind p ≠ .animal) (hr : W.kind r ≠ .animal)
    (hk : copies r < copies p) (hpos : ∃ s, 0 < t s) : C.Superior lS lN :=
  transfer_superior_of_chance_lt h ((chance_lt_iff_copies_gt hp hr).2 hk) hpos

theorem transfer_not_prefers_copies (h : Transfer C lN lS p r t) (hp : W.kind p ≠ .animal)
    (hr : W.kind r ≠ .animal) (hk : copies p < copies r) (hpos : ∃ s, 0 < t s)
    (hsame : ∀ s b, b ≠ p → b ≠ r → C.welfare lS s b = C.welfare lN s b) : ¬ C.Prefers lS lN :=
  transfer_not_prefers_of_chance_lt h ((chance_lt_iff_copies_gt hr hp).2 hk) hpos hsame

end Transfers

section Liability

variable {W : World} {C : Contract W} {l l' : C.Law} {k : W.Being} {R : Finset W.Being} {y d : ℝ}

theorem payer_prefers_iff (hC : Torts.Compensation C l l' k R y d) :
    C.Prefers l' l ↔ C.chance k * Contract.mass C * d ≤ ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) := by
  classical
  have hS : ∀ s b, b ∉ insert k R → C.welfare l' s b = C.welfare l s b := hC.out
  constructor
  · intro hP
    obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and (Contract.eventually_value_sub _ hS id)).exists
    have := hC.gap_id
    linarith
  · intro hU
    exact Contract.prefers_of_delta _ hS fun _ hφ => hC.gap_nonneg hU hφ

theorem copy_payer_superior (hC : Torts.Compensation C l l' k R y d) (hk : W.kind k ≠ .animal)
    (hR : ∀ v ∈ R, W.kind v ≠ .animal) (hle : ∀ v ∈ R, copies v ≤ copies k)
    (hgain : Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v))
    (hl' : l' ∈ C.feasible) : C.Superior l' l ∧ ¬ C.Justified l := by
  have hU : C.chance k * Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) := by
    have e : C.chance k * ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v) ≤
        ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hch : C.chance k ≤ C.chance v := (chance_le_iff_copies_ge hk (hR v hv)).2 (hle v hv)
      have hg : 0 ≤ C.welfare l' s v - C.welfare l s v := sub_nonneg.2 (hC.gain s v hv)
      have := mul_le_mul_of_nonneg_right hch (mul_nonneg (C.prob_pos s).le hg)
      linarith
    have := mul_lt_mul_of_pos_left hgain (C.chance_pos k)
    linarith
  have hsup := Torts.payer_superior hC hU
  exact ⟨hsup, Contract.not_justified_of_superior hl' hsup⟩

end Liability

section Division

variable {W : World} {C : Contract W}

structure Division (C : Contract W) (L : ℝ → C.Law) (a d : W.Being) (ua ud e : ℝ) : Prop where
  ne : a ≠ d
  a_gets : ∀ x, 0 ≤ x → x ≤ e → ∀ s, C.welfare (L x) s a = ua + x
  d_gets : ∀ x, 0 ≤ x → x ≤ e → ∀ s, C.welfare (L x) s d = ud + (e - x)
  rest : ∀ x x' s b, b ≠ a → b ≠ d → C.welfare (L x) s b = C.welfare (L x') s b

variable {L : ℝ → C.Law} {a d : W.Being} {ua ud e : ℝ}

theorem Division.pairOn [Nonempty C.State] (h : Division C L a d ua ud e) {x x' : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ x')
    (hx'e : x' ≤ e) :
    PairOn C (L x') (L x) (fun _ => True) a d (ua + x) (ud + (e - x)) (x' - x) (x' - x) := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty C.State)
  refine ⟨h.ne, by linarith, by linarith, ⟨s₀, trivial⟩, fun s _ => h.a_gets x hx0 (by linarith) s,
    fun s _ => ?_, fun s _ => h.d_gets x hx0 (by linarith) s, fun s _ => ?_, fun s b hs => absurd trivial hs,
    fun s b hba hbd => h.rest x' x s b hba hbd⟩
  · rw [h.a_gets x' (by linarith) hx'e]; ring
  · rw [h.d_gets x' (by linarith) hx'e]; ring

theorem division_superior [Nonempty C.State] (h : Division C L a d ua ud e) (hch : C.chance d < C.chance a)
    {x x' : ℝ} (hx0 : 0 ≤ x) (hxx : x < x') (hx'e : x' ≤ e) (hlev : ua + x + x' ≤ ud + e) :
    C.Superior (L x') (L x) := by
  have hp := h.pairOn hx0 hxx.le hx'e
  have hδ : 0 < x' - x := by linarith
  refine hp.exact.2.2.1.2 ⟨Or.inr ⟨by linarith, ?_⟩, ?_⟩
  · rw [max_eq_right (by linarith), sub_zero]
    exact mul_le_mul_of_nonneg_right hch.le hδ.le
  · rintro (h0 | ⟨-, hle⟩)
    · have : 0 < C.chance a * (x' - x) := mul_pos (C.chance_pos a) hδ
      linarith
    · have hM := mul_nonneg (C.chance_pos d).le (le_max_right (ud + (e - x) - (ua + x + (x' - x))) 0)
      have hlt := mul_lt_mul_of_pos_right hch hδ
      rw [mul_sub] at hle
      linarith

theorem division_unbeaten [Nonempty C.State] (h : Division C L a d ua ud e) (hch : C.chance d < C.chance a)
    {x : ℝ} (hx0 : 0 ≤ x) (hxe : x ≤ e) (hlev : ud + (e - x) ≤ ua + x) (x' : ℝ) (hx'0 : 0 ≤ x') (hx'e : x' ≤ e) :
    ¬ C.Superior (L x') (L x) := by
  intro hs
  rcases lt_trichotomy x x' with hxx | rfl | hxx
  ·
    have k := (h.pairOn hx0 hxx.le hx'e).exact.1.1 hs.1
    rcases k with h0 | ⟨hle, -⟩
    · have : 0 < C.chance d * (x' - x) := mul_pos (C.chance_pos d) (by linarith)
      linarith
    · linarith
  · exact Contract.superior_irrefl _ hs
  ·
    have k := (h.pairOn hx'0 hxx.le hxe).exact.2.1.1 hs.1
    rcases k with h0 | ⟨-, hle⟩
    · have : 0 < C.chance a * (x - x') := mul_pos (C.chance_pos a) (by linarith)
      linarith
    · have hM := mul_nonneg (C.chance_pos d).le (le_max_right (ud + (e - x') - (ua + x' + (x - x'))) 0)
      have hlt := mul_lt_mul_of_pos_right hch (by linarith : (0 : ℝ) < x - x')
      rw [mul_sub] at hle
      linarith

theorem division_range [Nonempty C.State] (h : Division C L a d ua ua e) (hch : C.chance d < C.chance a) {x : ℝ}
    (hx0 : 0 ≤ x) (hxe : x ≤ e) :
    (x < e / 2 → C.Superior (L (e / 2)) (L x)) ∧
      (e / 2 ≤ x → ∀ x', 0 ≤ x' → x' ≤ e → ¬ C.Superior (L x') (L x)) :=
  ⟨fun hx => division_superior h hch hx0 hx (by linarith) (by linarith),
    fun hx x' h0 h1 => division_unbeaten h hch hx0 hxe (by linarith) x' h0 h1⟩

end Division

section Pools

variable {W : World} {C : Contract W} {G : Finset W.Being} {lR lP : C.Law} {v : ℝ}

structure PerPolicy (C : Contract W) (G : Finset W.Being) (lR lP : C.Law) (v : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare lP s b = v
  budget : ∑ b ∈ G, ∑ s ∈ C.states, C.prob s * (C.welfare lR s b - v) = 0
  others : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lP s b

noncomputable def margin (C : Contract W) (lR : C.Law) (v : ℝ) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states, C.prob s * (C.welfare lR s b - v)

theorem perPolicy_pool_iff (h : PerPolicy C G lR lP v) :
    Contract.Pool C G lR lP v ↔ ∑ b ∈ G, C.chance b * margin C lR v b ≤ 0 := by
  have e : ∑ b ∈ G, ∑ s ∈ C.states, C.chance b * C.prob s * (C.welfare lR s b - v) =
      ∑ b ∈ G, C.chance b * margin C lR v b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold margin
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  constructor
  · intro hp; rw [← e]; exact hp.mean
  · intro hm; exact ⟨h.sure, by rw [e]; exact hm, h.others⟩

theorem perPolicy_pool_of_equal (h : PerPolicy C G lR lP v) {c : ℝ} (hc : ∀ b ∈ G, C.chance b = c) :
    Contract.Pool C G lR lP v := by
  rw [perPolicy_pool_iff h]
  have e : ∑ b ∈ G, C.chance b * margin C lR v b = c * ∑ b ∈ G, margin C lR v b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb => by rw [hc b hb]
  rw [e]
  have : ∑ b ∈ G, margin C lR v b = 0 := h.budget
  rw [this, mul_zero]

theorem perPolicy_pool_of_antivary (h : PerPolicy C G lR lP v)
    (hav : AntivaryOn (fun b => C.chance b) (margin C lR v) (G : Set W.Being)) : Contract.Pool C G lR lP v := by
  rw [perPolicy_pool_iff h]
  have k := hav.card_mul_sum_le_sum_mul_sum
  have hb : ∑ b ∈ G, margin C lR v b = 0 := h.budget
  rw [hb, mul_zero] at k
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
  · have hc : (0 : ℝ) < G.card := by exact_mod_cast hpos
    by_contra hn
    have := mul_pos hc (not_le.1 hn)
    linarith

theorem perPolicy_not_prefers (h : PerPolicy C G lR lP v) (hpos : 0 < ∑ b ∈ G, C.chance b * margin C lR v b) :
    ¬ C.Prefers lP lR := by
  intro hP
  have hS : ∀ s b, b ∉ G → C.welfare lP s b = C.welfare lR s b := fun s b hb => (h.others s b hb).symm
  obtain ⟨T, h1, h2⟩ := ((hP.apply id chooser_id).and (Contract.eventually_value_sub _ hS id)).exists
  have hd : Contract.delta C G id lP lR = -∑ b ∈ G, C.chance b * margin C lR v b := by
    unfold Contract.delta margin
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [id, h.sure s b hb]
    ring
  rw [hd] at h2
  linarith

theorem perPolicy_rating_not_superior (h : PerPolicy C G lR lP v) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare lR s₀ b₀ < v) : ¬ C.Superior lR lP := by
  refine Contract.not_superior_of_lt (chooser_min v) ((Filter.eventually_ge_atTop (G.sup W.gen)).mono fun T hT => ?_)
  have h1 := Contract.value_sub_eq_gsum G h.others hT (fun x => min x v)
  have h2 : Contract.gsum C G (fun x => min x v) lR < Contract.gsum C G (fun x => min x v) lP := by
    rw [Contract.gsum_eq, Contract.gsum_eq]
    refine Finset.sum_lt_sum (fun b hb => Finset.sum_le_sum fun s _ => ?_) ⟨b₀, hb₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b) (C.prob_pos s)).le
      show min (C.welfare lR s b) v ≤ min (C.welfare lP s b) v
      rw [h.sure s b hb, min_self]
      exact min_le_right _ _
    · refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s)).le
        show min (C.welfare lR s b₀) v ≤ min (C.welfare lP s b₀) v
        rw [h.sure s b₀ hb₀, min_self]
        exact min_le_right _ _
      · refine mul_lt_mul_of_pos_left ?_ (mul_pos (C.chance_pos b₀) (C.prob_pos s₀))
        show min (C.welfare lR s₀ b₀) v < min (C.welfare lP s₀ b₀) v
        rw [h.sure s₀ b₀ hb₀, min_self, min_eq_left hlow.le]
        exact hlow
  linarith

end Pools

namespace Models

open Lineages.M (linM linM_split)

abbrev B := Fin 5

def kindQ : B → Kind := ![.human, .human, .human, .merged, .merged]

def substQ : B → Substrate := ![.body, .body, .body, .cyber, .robot]

noncomputable def chanceQ : B → ℝ := ![1, 1, 1, 1 / 2, 1 / 2]

abbrev world : World where
  Being := B
  Entity := Empty
  kind := kindQ
  substrate := substQ
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := ∅
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 4
  lineage := linM
  lives b := by fin_cases b <;> simp [kindQ, substQ, Kind.Lives]
  entity_backed e := e.elim
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindQ]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindQ]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h hk := by fin_cases b <;> fin_cases b' <;> simp_all [linM, kindQ]

def badQ (s : Fin 4) (b : B) : Prop := linM b = s

theorem chanceQ_split (L : Fin 4) : ∑ b ∈ Finset.univ.filter (fun b => linM b = L), chanceQ b = 1 := by
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases L <;> norm_num [linM, chanceQ]

noncomputable abbrev con (L : Type) (σ : L → Fin 4 → B → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin 4, states := univ, bad := badQ
      some_bad := fun s => by
        fin_cases s
        exacts [⟨0, by unfold badQ; decide⟩, ⟨1, by unfold badQ; decide⟩, ⟨2, by unfold badQ; decide⟩,
          ⟨3, by unfold badQ; decide⟩]
      some_good := fun s => by
        fin_cases s
        exacts [⟨1, trivial, by unfold badQ; decide⟩, ⟨0, trivial, by unfold badQ; decide⟩,
          ⟨0, trivial, by unfold badQ; decide⟩, ⟨0, trivial, by unfold badQ; decide⟩]
      bad_possible := fun b _ => by
        refine ⟨⟨linM b, rfl⟩, ?_⟩
        fin_cases b
        exacts [⟨1, by unfold badQ; decide⟩, ⟨0, by unfold badQ; decide⟩, ⟨0, by unfold badQ; decide⟩,
          ⟨0, by unfold badQ; decide⟩, ⟨0, by unfold badQ; decide⟩]
      chance := chanceQ, chance_pos := fun b => by fin_cases b <;> norm_num [chanceQ]
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = Finset.univ.filter (fun b => linM b = L) by ext b; simp]
        exact chanceQ_split L
      copies_equal := fun b b' h => by fin_cases b <;> fin_cases b' <;> simp_all [linM, chanceQ]
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindQ] }
    (.pain σ hσ fun _ _ _ h => absurd trivial h)
    (N := .basic (chk := False) (nd := ∅))

theorem copies_three : copies (W := world) (3 : B) = 2 := by
  unfold copies
  rw [show (world.finite_lineage (world.lineage 3)).toFinset = Finset.univ.filter (fun b => linM b = linM 3) by
    ext b; simp]
  decide

noncomputable def fraudσ (l : Fin 2) (s : Fin 4) (b : B) : ℝ :=
  if s = 0 ∧ b = 0 then (if l = 0 then 1 / 2 else 2) else if s = 0 ∧ b = 3 then (if l = 0 then 2 else 0) else 0

theorem fraudσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ fraudσ l s b := by
  unfold fraudσ; split_ifs <;> norm_num

noncomputable abbrev fraudC : Contract world := con (Fin 2) fraudσ fraudσ_nonneg

theorem fraud_pairOn :
    PairOn fraudC (1 : Fin 2) (0 : Fin 2) (fun s => fraudC.bad s (0 : B)) (3 : B) (0 : B) (-2) (-1 / 2) 2
      (3 / 2) := by
  have hE : ∀ s : Fin 4, fraudC.bad s (0 : B) ↔ s = 0 := fun s => by
    show linM 0 = s ↔ s = 0
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨by decide, by norm_num, by norm_num, ⟨0, (hE 0).2 rfl⟩, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, fun s b hs => ?_, fun s b hb3 hb0 => ?_⟩
  · rw [(hE s).1 hs]; show -fraudσ 0 0 3 = -2; norm_num [fraudσ]
  · rw [(hE s).1 hs]; show -fraudσ 1 0 3 = -2 + 2; norm_num [fraudσ]
  · rw [(hE s).1 hs]; show -fraudσ 0 0 0 = -1 / 2; norm_num [fraudσ]
  · rw [(hE s).1 hs]; show -fraudσ 1 0 0 = -1 / 2 - 3 / 2; norm_num [fraudσ]
  · have : s ≠ 0 := fun h => hs ((hE s).2 h)
    show -fraudσ 1 s b = -fraudσ 0 s b
    simp [fraudσ, this]
  · show -fraudσ 1 s b = -fraudσ 0 s b
    simp [fraudσ, hb3, hb0]

theorem fraud_results :
    copies (W := world) (3 : B) = 2 ∧ copies (W := world) (0 : B) = 1 ∧
    Contracts.ConsentDefect fraudC (0 : B) (3 : B) (0 : Fin 2) (1 : Fin 2) ∧ world.actor (0 : B) ∧
    (∀ s, fraudC.bad s (0 : B) → fraudC.welfare 0 s 0 + fraudC.welfare 0 s 3 <
      fraudC.welfare 1 s 0 + fraudC.welfare 1 s 3) ∧
    fraudC.Superior (0 : Fin 2) (1 : Fin 2) ∧ ¬ fraudC.Justified (1 : Fin 2) := by
  have hc0 : copies (W := world) (0 : B) = 1 := Contract.copies_of_single (W := world) (b := (0 : B))
    (fun b' h => by fin_cases b' <;> simp_all [world, linM])
  have h := consentDefect_reversed fraud_pairOn (by decide) (by decide) (by norm_num) (by norm_num)
    (by rw [copies_three, hc0]; norm_num) (Set.mem_univ _)
  refine ⟨copies_three, hc0, h.1, trivial, fun s hs => ?_, h.2.1, h.2.2⟩
  have hs0 : s = 0 := (show linM 0 = s from hs).symm
  subst hs0
  show -fraudσ 0 0 0 + -fraudσ 0 0 3 < -fraudσ 1 0 0 + -fraudσ 1 0 3
  norm_num [fraudσ]

noncomputable def supportσ (l : Fin 2) (_s : Fin 4) (b : B) : ℝ :=
  if b = 0 then (if l = 0 then 0 else 1) else if b = 3 then (if l = 0 then 2 else 1) else 0

theorem supportσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ supportσ l s b := by
  unfold supportσ; split_ifs <;> norm_num

noncomputable abbrev supportC : Contract world := con (Fin 2) supportσ supportσ_nonneg

theorem support_pairOn :
    PairOn supportC (1 : Fin 2) (0 : Fin 2) (fun _ => True) (3 : B) (0 : B) (-2) 0 1 1 := by
  refine ⟨by decide, by norm_num, by norm_num, ⟨0, trivial⟩, fun s _ => ?_, fun s _ => ?_, fun s _ => ?_,
    fun s _ => ?_, fun s b hs => absurd trivial hs, fun s b hb3 hb0 => ?_⟩
  · show -supportσ 0 s 3 = -2; norm_num [supportσ]
  · show -supportσ 1 s 3 = -2 + 1; norm_num [supportσ]
  · show -supportσ 0 s 0 = 0; norm_num [supportσ]
  · show -supportσ 1 s 0 = 0 - 1; norm_num [supportσ]
  · show -supportσ 1 s b = -supportσ 0 s b
    simp [supportσ, hb3, hb0]

theorem support_results :
    ¬ supportC.Prefers (1 : Fin 2) (0 : Fin 2) ∧ ¬ supportC.Superior (1 : Fin 2) (0 : Fin 2) ∧
      ¬ supportC.Superior (0 : Fin 2) (1 : Fin 2) ∧ supportC.Justified (0 : Fin 2) ∧
      supportC.Justified (1 : Fin 2) := by
  have k := support_pairOn.exact
  have hch3 : supportC.chance (3 : B) = 1 / 2 := by show chanceQ 3 = 1 / 2; rfl
  have hch0 : supportC.chance (0 : B) = 1 := by show chanceQ 0 = 1; rfl
  have hfwd : ¬ GainCovers (supportC.chance (3 : B)) (supportC.chance (0 : B)) 1 1 (-2 + 1) 0 := by
    rw [hch3, hch0]; unfold GainCovers; norm_num
  have hrev : ¬ GainCovers (supportC.chance (0 : B)) (supportC.chance (3 : B)) 1 1 0 (-2 + 1) := by
    rw [hch3, hch0]; unfold GainCovers; norm_num
  have n10 : ¬ supportC.Superior (1 : Fin 2) (0 : Fin 2) := fun hs => hfwd (k.1.1 hs.1)
  have n01 : ¬ supportC.Superior (0 : Fin 2) (1 : Fin 2) := fun hs => hrev (k.2.1.1 hs.1)
  refine ⟨fun hp => hfwd (k.1.1 hp), n10, n01, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · fin_cases l'
    · exact Contract.superior_irrefl _
    · exact n10
  · fin_cases l'
    · exact n01
    · exact Contract.superior_irrefl _

noncomputable def lighterσ (l : Fin 2) (_s : Fin 4) (b : B) : ℝ :=
  if b = 3 then (if l = 0 then 0 else 1) else if b = 1 then (if l = 0 then 2 else 1) else 0

theorem lighterσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ lighterσ l s b := by
  unfold lighterσ; split_ifs <;> norm_num

noncomputable abbrev lighterC : Contract world := con (Fin 2) lighterσ lighterσ_nonneg

theorem lighter_payer_results :
    lighterC.Superior (1 : Fin 2) (0 : Fin 2) ∧ ¬ lighterC.Justified (0 : Fin 2) := by
  have ht : Transfer lighterC (0 : Fin 2) (1 : Fin 2) (3 : B) (1 : B) (fun _ => 1) := by
    refine ⟨by decide, fun s => ?_, fun s => ?_, fun _ => by norm_num, fun s => ?_, fun s b hb3 hb1 => ?_⟩
    · show -lighterσ 1 s 3 = -lighterσ 0 s 3 - 1; norm_num [lighterσ]
    · show -lighterσ 1 s 1 = -lighterσ 0 s 1 + 1; norm_num [lighterσ]
    · show -lighterσ 0 s 1 ≤ -lighterσ 0 s 3 - 1; norm_num [lighterσ]
    · show -lighterσ 0 s b ≤ -lighterσ 1 s b
      simp [lighterσ, hb3, hb1]
  have hs := transfer_superior_copies ht (by decide) (by decide)
    (by rw [copies_three, Contract.copies_of_single (W := world) (b := (1 : B))
      (fun b' h => by fin_cases b' <;> simp_all [world, linM])]; norm_num) ⟨0, one_pos⟩
  exact ⟨hs, Contract.not_justified_of_superior (Set.mem_univ _) hs⟩

noncomputable def divσ (x : ℝ) (_s : Fin 4) (b : B) : ℝ :=
  if b = 1 then max (1 - x) 0 else if b = 4 then max x 0 else 0

theorem divσ_nonneg (x : ℝ) (s : Fin 4) (b : B) : 0 ≤ divσ x s b := by
  unfold divσ; split_ifs <;> simp

noncomputable abbrev divC : Contract world := con ℝ divσ divσ_nonneg

theorem div_division : Division divC (fun x => x) (1 : B) (4 : B) (-1) (-1) 1 := by
  refine ⟨by decide, fun x h0 h1 s => ?_, fun x h0 h1 s => ?_, fun x x' s b hb1 hb4 => ?_⟩
  · show -divσ x s 1 = -1 + x
    simp only [divσ, ↓reduceIte, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - x)]; ring
  · show -divσ x s 4 = -1 + (1 - x)
    have : ((4 : B) = 1) = False := by decide
    simp only [divσ, this, ↓reduceIte, max_eq_left h0]; ring
  · show -divσ x s b = -divσ x' s b
    simp [divσ, hb1, hb4]

theorem division_results :
    divC.Superior (1 / 2 : ℝ) (0 : ℝ) ∧ (∀ x', 0 ≤ x' → x' ≤ 1 → ¬ divC.Superior x' (1 / 2 : ℝ)) ∧
      (∀ x', 0 ≤ x' → x' ≤ 1 → ¬ divC.Superior x' (1 : ℝ)) := by
  have hch : divC.chance (4 : B) < divC.chance (1 : B) := by
    show chanceQ 4 < chanceQ 1; norm_num [chanceQ]
  have r0 := division_range div_division hch (x := 0) le_rfl zero_le_one
  have r1 := division_range div_division hch (x := 1 / 2) (by norm_num) (by norm_num)
  have r2 := division_range div_division hch (x := 1) zero_le_one le_rfl
  refine ⟨r0.1 (by norm_num), fun x' h0 h1 => r1.2 (by norm_num) x' h0 h1, fun x' h0 h1 => r2.2 (by norm_num) x' h0 h1⟩

noncomputable def poolσ (l : Fin 2) (_s : Fin 4) (b : B) : ℝ :=
  if l = 0 then (if b = 3 then 2 else 0) else (if b = 1 ∨ b = 3 then 1 else 0)

theorem poolσ_nonneg (l : Fin 2) (s : Fin 4) (b : B) : 0 ≤ poolσ l s b := by
  unfold poolσ; split_ifs <;> norm_num

noncomputable abbrev poolC : Contract world := con (Fin 2) poolσ poolσ_nonneg

theorem pool_results :
    PerPolicy poolC {1, 3} (0 : Fin 2) (1 : Fin 2) (-1) ∧ ¬ Contract.Pool poolC {1, 3} (0 : Fin 2) (1 : Fin 2) (-1) ∧
      ¬ poolC.Prefers (1 : Fin 2) (0 : Fin 2) ∧ ¬ poolC.Superior (0 : Fin 2) (1 : Fin 2) ∧
      poolC.Justified (0 : Fin 2) ∧ poolC.Justified (1 : Fin 2) := by
  have h13 : (1 : B) ≠ 3 := by decide
  have hP : PerPolicy poolC {1, 3} (0 : Fin 2) (1 : Fin 2) (-1) := by
    refine ⟨fun s b hb => ?_, ?_, fun s b hb => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      show -poolσ 1 s b = -1
      rcases hb with rfl | rfl <;> simp [poolσ]
    · rw [Finset.sum_pair h13]
      show ∑ s : Fin 4, 1 * (-poolσ 0 s 1 - -1) + ∑ s : Fin 4, 1 * (-poolσ 0 s 3 - -1) = 0
      simp [poolσ]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      show -poolσ 0 s b = -poolσ 1 s b
      simp [poolσ, hb.1, hb.2]
  have hm : 0 < ∑ b ∈ ({1, 3} : Finset B), poolC.chance b * margin poolC (0 : Fin 2) (-1) b := by
    rw [Finset.sum_pair h13]
    show 0 < chanceQ 1 * ∑ s : Fin 4, 1 * (-poolσ 0 s 1 - -1) + chanceQ 3 * ∑ s : Fin 4, 1 * (-poolσ 0 s 3 - -1)
    simp [poolσ, chanceQ]; norm_num
  have np : ¬ poolC.Prefers (1 : Fin 2) (0 : Fin 2) := perPolicy_not_prefers hP hm
  have ns : ¬ poolC.Superior (0 : Fin 2) (1 : Fin 2) :=
    perPolicy_rating_not_superior hP (s₀ := 0) (b₀ := 3) (by simp) (by
      show -poolσ 0 0 3 < -1; norm_num [poolσ])
  refine ⟨hP, fun hpool => by rw [perPolicy_pool_iff hP] at hpool; linarith, np, ns,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · fin_cases l'
    · exact Contract.superior_irrefl _
    · exact fun hs => np hs.1
  · fin_cases l'
    · exact ns
    · exact Contract.superior_irrefl _

end Models

end Lex.CopiesPair
