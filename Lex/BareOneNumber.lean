import Lex.BareHarm
import Lex.Finance
import Lex.PublicDebt
import Lex.Polities
import Lex.TradeII
import Lex.Treaties
import Lex.SmallTable

namespace Lex.BareOneNumber

open Finset Contract Filter BareHarm

variable {W : World} {C : Contract W} {u v κ : C.State → W.Being → ℝ} {a : ℝ} {l l' : C.Law} {G : Finset W.Being}

theorem scale_superiorP_iff (h : ∀ s b, u s b = v s b + κ s b * a) (hκ : ∀ s b, 0 ≤ κ s b) (hp : ∃ s b, 0 < κ s b) :
    SuperiorP C u v ↔ 0 < a := by
  obtain ⟨s, b, hb⟩ := hp
  constructor
  · intro hS
    by_contra hn
    push Not at hn
    have hle : ∀ s b, u s b ≤ v s b := fun s b => by
      rw [h s b]; linarith [mul_nonpos_of_nonneg_of_nonpos (hκ s b) hn]
    obtain ⟨-, φ, hφ, hev⟩ := hS
    obtain ⟨T, hT⟩ := hev.exists
    exact absurd hT (not_lt.2 (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hle s b)) (C.weight_pos s b).le))
  · intro ha
    exact (better_superiorP_iff fun s b => by rw [h s b]; linarith [mul_nonneg (hκ s b) ha.le]).2
      ⟨s, b, by rw [h s b]; linarith [mul_pos hb ha]⟩

theorem scale_same (h : ∀ s b, u s b = v s b + κ s b * a) (ha : a = 0) : u = v :=
  funext fun s => funext fun b => by rw [h s b, ha, mul_zero, add_zero]

theorem scale_superior_iff {κ : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare l' s b = C.welfare l s b + κ s b * a)
    (hκ : ∀ s b, 0 ≤ κ s b) (hp : ∃ s b, 0 < κ s b) :
    (C.Superior l' l ↔ 0 < a) ∧ (C.Superior l l' ↔ a < 0) ∧ ((∀ s b, C.welfare l' s b = C.welfare l s b) ↔ a = 0) := by
  refine ⟨scale_superiorP_iff h hκ hp, ?_, fun he => ?_, fun ha s b => by rw [h s b, ha, mul_zero, add_zero]⟩
  · have := scale_superiorP_iff (C := C) (u := C.welfare l) (v := C.welfare l') (κ := κ) (a := -a)
      (fun s b => by rw [h s b]; ring) hκ hp
    exact this.trans neg_pos
  · obtain ⟨s, b, hb⟩ := hp
    have := h s b
    rw [he s b] at this
    exact (mul_eq_zero.1 (by linarith : κ s b * a = 0)).resolve_left hb.ne'

theorem group_iff [Nonempty C.State] (hG : G.Nonempty) (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b + a)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) :
    (C.Superior l' l ↔ 0 < a) ∧ (C.Superior l l' ↔ a < 0) ∧ ((∀ s b, C.welfare l' s b = C.welfare l s b) ↔ a = 0) := by
  classical
  obtain ⟨b, hb⟩ := hG
  refine scale_superior_iff (κ := fun _ b => if b ∈ G then 1 else 0) (fun s b => ?_)
    (fun s b => by split_ifs <;> norm_num) ⟨Classical.arbitrary _, b, by simp [hb]⟩
  by_cases h : b ∈ G
  · simp [h, hin s b h]
  · simp [h, hout s b h]

theorem softBudget_iff [Nonempty C.State] {lS lH : C.Law} {R ρ : ℝ} {base : C.State → W.Being → ℝ}
    (h : Polities.SoftBudget C lS lH G R ρ base) (hG : G.Nonempty) :
    (C.Superior lH lS ↔ ρ ≠ R) ∧ ¬ C.Superior lS lH := by
  obtain ⟨h1, h2, -⟩ := group_iff (l := lS) (l' := lH) (a := (R - ρ) ^ 2 / 2) hG
    (fun s b hb => by rw [h.hard s b hb, h.soft s b hb]; linarith [Polities.soft_loss R ρ])
    fun s b hb => (h.out s b hb).symm
  refine ⟨h1.trans ⟨fun hp e => by rw [e] at hp; norm_num at hp, fun hne => ?_⟩, fun hS => absurd (h2.1 hS) (not_lt.2 (by positivity))⟩
  have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hne))
  linarith

theorem invest_iff [Nonempty C.State] {l0 lI : C.Law} {ρ c : ℝ} (h : PublicDebt.Invest C G l0 lI ρ c) (hG : G.Nonempty) :
    (C.Superior lI l0 ↔ c < ρ) ∧ (C.Superior l0 lI ↔ ρ < c) := by
  obtain ⟨h1, h2, -⟩ := group_iff (l := l0) (l' := lI) (a := ρ - c) hG h.later h.rest
  exact ⟨h1.trans sub_pos, h2.trans sub_neg⟩

theorem smoothing_iff [Nonempty C.State] {lB lS : C.Law} {ι : Type} {Y : Finset ι} {w g : ι → ℝ} {m : ℝ} {c : ℝ → ℝ}
    {κ base : W.Being → ℝ} (h : PublicDebt.Smoothing C G lB lS Y w g m c κ base) (hκ : ∃ b ∈ G, 0 < κ b) :
    (C.Superior lS lB ↔ c m < ∑ t ∈ Y, w t * c (g t)) ∧ (C.Superior lB lS ↔ ∑ t ∈ Y, w t * c (g t) < c m) := by
  classical
  obtain ⟨b, hb, hpos⟩ := hκ
  have e : ∀ s b, C.welfare lS s b = C.welfare lB s b + (if b ∈ G then κ b else 0) * (∑ t ∈ Y, w t * c (g t) - c m) :=
    fun s b => by
      by_cases hb : b ∈ G
      · simp only [hb, ite_true, h.smooth s b hb, h.balanced s b hb]; ring
      · simp only [hb, ite_false, h.outside s b hb]; ring
  obtain ⟨h1, h2, -⟩ := scale_superior_iff (κ := fun _ b => if b ∈ G then κ b else 0) e
    (fun s b => by split_ifs with hb; exacts [h.κ_nonneg b hb, le_rfl]) ⟨Classical.arbitrary _, b, by simpa [hb] using hpos⟩
  exact ⟨h1.trans sub_pos, h2.trans sub_neg⟩

theorem monetary_iff [Nonempty C.State] {lD lI : C.Law} {base : W.Being → ℝ} {b : ℝ} (h : Finance.Monetary C G lD lI base b)
    (hG : G.Nonempty) : (C.Superior lI lD ↔ b ≠ 0) ∧ ¬ C.Superior lD lI := by
  obtain ⟨h1, h2, -⟩ := group_iff (l := lD) (l' := lI) (a := b ^ 2 / 2) hG
    (fun s x hx => by rw [h.independent s x hx, h.discretion s x hx]; unfold Finance.bgLoss; ring) h.outside
  refine ⟨h1.trans ⟨fun hp e => by rw [e] at hp; norm_num at hp, fun hne => ?_⟩, fun hS => absurd (h2.1 hS) (not_lt.2 (by positivity))⟩
  have := sq_pos_of_ne_zero hne
  linarith

theorem prices_superior_iff {lD lI : C.Law} {base cD cI : C.State → W.Being → ℝ} (hD : ∀ s b, C.welfare lD s b = base s b - cD s b)
    (hI : ∀ s b, C.welfare lI s b = base s b - cI s b) (hle : ∀ s b, cI s b ≤ cD s b) :
    C.Superior lI lD ↔ ∃ s b, cI s b < cD s b := by
  rw [better_superior_iff fun s b => by rw [hD, hI]; linarith [hle s b]]
  exact exists_congr fun s => exists_congr fun b => by rw [hD, hI]; exact sub_lt_sub_iff_left _

theorem double_iff [Nonempty C.State] {lX lR : C.Law} {use : W.Being → ℝ} {c₂ : ℝ} (h : TradeII.DoubleCompliance C lX lR use c₂)
    (hu : ∃ b, 0 < use b) : (C.Superior lR lX ↔ 0 < c₂) ∧ (C.Superior lX lR ↔ c₂ < 0) := by
  obtain ⟨b, hb⟩ := hu
  obtain ⟨h1, h2, -⟩ := scale_superior_iff (l := lX) (l' := lR) (a := c₂) (κ := fun _ b => use b)
    (fun s b => by rw [h.double s b]; ring) (fun _ b => h.use_nonneg b) ⟨Classical.arbitrary _, b, hb⟩
  exact ⟨h1, h2⟩

theorem standards_iff [Nonempty C.State] {lD lU lN : C.Law} {base : C.State → W.Being → ℝ} {use : W.Being → ℝ} {h c qd qf : ℝ}
    (H : TradeII.Standards C lD lU lN base use h c qd qf) (hu : ∃ b, 0 < use b) (hd : 0 < qd) (hf : 0 < qf) :
    (C.Superior lU lD ↔ c < h) ∧ (C.Superior lN lD ↔ h < c) ∧
      (h = c → ∀ s b, C.welfare lU s b = C.welfare lD s b ∧ C.welfare lN s b = C.welfare lD s b) := by
  obtain ⟨b, hb⟩ := hu
  have h1 := (scale_superior_iff (l := lD) (l' := lU) (a := h - c) (κ := fun _ b => use b * qd)
    (fun s b => by rw [H.unif s b, H.disc s b]; ring) (fun _ b => mul_nonneg (H.use_nonneg b) hd.le)
    ⟨Classical.arbitrary _, b, mul_pos hb hd⟩).1
  have h2 := (scale_superior_iff (l := lD) (l' := lN) (a := c - h) (κ := fun _ b => use b * qf)
    (fun s b => by rw [H.none s b, H.disc s b]; ring) (fun _ b => mul_nonneg (H.use_nonneg b) hf.le)
    ⟨Classical.arbitrary _, b, mul_pos hb hf⟩).1
  exact ⟨h1.trans sub_pos, h2.trans sub_pos, fun e s b => by
    rw [H.unif s b, H.none s b, H.disc s b, e]; constructor <;> ring⟩

theorem union_iff {lS lU : C.Law} {net : C.State → ℝ} (h : TradeII.Union C G lS lU net) (hG : G.Nonempty) (hn : ∀ s, 0 ≤ net s) :
    C.Superior lU lS ↔ ∃ s, 0 < net s := by
  obtain ⟨b, hb⟩ := hG
  rw [better_superior_iff fun s b => by
    by_cases hb : b ∈ G
    · rw [h.members s b hb]; linarith [hn s]
    · rw [h.outside s b hb]]
  constructor
  · rintro ⟨s, b, hlt⟩
    by_cases hb : b ∈ G
    · rw [h.members s b hb] at hlt; exact ⟨s, by linarith⟩
    · rw [h.outside s b hb] at hlt; exact absurd hlt (lt_irrefl _)
  · rintro ⟨s, hs⟩
    exact ⟨s, b, by rw [h.members s b hb]; linarith⟩

theorem share_iff {β : Type*} {G : Finset β} (hG : G.Nonempty) (v : β → ℝ) (T : ℝ) :
    (∃ x : β → ℝ, ∑ b ∈ G, x b = T ∧ (∀ b ∈ G, v b ≤ x b) ∧ ∃ b ∈ G, v b < x b) ↔ ∑ b ∈ G, v b < T := by
  constructor
  · rintro ⟨x, rfl, h1, h2⟩
    exact Finset.sum_lt_sum h1 h2
  · intro h
    have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
    have hd : 0 < (T - ∑ b ∈ G, v b) / G.card := div_pos (sub_pos.2 h) hc
    obtain ⟨b, hb⟩ := hG
    refine ⟨fun b => v b + (T - ∑ b ∈ G, v b) / G.card, ?_, fun b _ => by linarith, b, hb, by linarith⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
    ring

theorem handed_out_superior_iff (hin : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) :
    C.Superior l' l ↔ ∃ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare l' s b := by
  rw [better_superior_iff fun s b => (em (b ∈ G)).elim (hin s b) fun h => (hout s b h).ge]
  refine exists_congr fun s => ⟨?_, fun h => ?_⟩
  · rintro ⟨b, hb⟩
    by_cases h : b ∈ G
    · exact Finset.sum_lt_sum (hin s) ⟨b, h, hb⟩
    · rw [hout s b h] at hb; exact absurd hb (lt_irrefl _)
  · obtain ⟨b, -, hb⟩ := Finset.exists_lt_of_sum_lt h
    exact ⟨b, hb⟩

theorem trade_iff {lR lC : C.Law} {SF : C.State → ℝ} (hG : G.Nonempty)
    (hC : ∀ s b, b ∈ G → C.welfare lC s b = C.welfare lR s b + (SF s - ∑ c ∈ G, C.welfare lR s c) / G.card)
    (ho : ∀ s b, b ∉ G → C.welfare lC s b = C.welfare lR s b) (hge : ∀ s, ∑ b ∈ G, C.welfare lR s b ≤ SF s) :
    C.Superior lC lR ↔ ∃ s, ∑ b ∈ G, C.welfare lR s b < SF s := by
  have hc : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  rw [handed_out_superior_iff (G := G) (fun s b hb => by
    rw [hC s b hb]; linarith [div_nonneg (sub_nonneg.2 (hge s)) hc.le]) ho]
  refine exists_congr fun s => ?_
  rw [Finset.sum_congr rfl fun b hb => hC s b hb, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']
  constructor <;> intro h <;> linarith

section Numbers

open SmallTable

noncomputable def tradeTab (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 5 else 4) else if b = 1 then (if l then 13 else 10) else 7

example : (mk tradeTab).Superior true false := by
  refine (handed_out_superior_iff (C := mk tradeTab) (l := false) (l' := true) (G := ({0, 1} : Finset (Fin 5)))
    (fun s b _ => ?_) fun s b hb => ?_).2 ⟨(0 : Fin 3), ?_⟩
  · show tradeTab false s b ≤ tradeTab true s b
    unfold tradeTab
    by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> simp [h0, h1] <;> norm_num
  · have h0 : b ≠ (0 : Fin 5) := fun e => hb (by rw [e]; decide)
    have h1 : b ≠ (1 : Fin 5) := fun e => hb (by rw [e]; decide)
    show tradeTab true s b = tradeTab false s b
    simp [tradeTab, h0, h1]
  · show ∑ b ∈ ({0, 1} : Finset (Fin 5)), tradeTab false 0 b < ∑ b ∈ ({0, 1} : Finset (Fin 5)), tradeTab true 0 b
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num [tradeTab]

noncomputable def priceTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  10 - if l then 0 else if s = 0 then (b : ℕ) else 0

example : (mk priceTab).Superior true false := by
  refine (prices_superior_iff (C := mk priceTab) (base := fun _ _ => 10)
    (cD := fun (s : Fin 3) (b : Fin 5) => if s = 0 then ((b : ℕ) : ℝ) else 0) (cI := fun _ _ => 0) (fun s b => ?_) (fun s b => ?_)
    fun s b => ?_).2 ⟨(0 : Fin 3), (1 : Fin 5), ?_⟩
  · show priceTab false s b = _
    simp [priceTab]
  · show priceTab true s b = _
    simp [priceTab]
  · split_ifs <;> positivity
  · norm_num

end Numbers

end Lex.BareOneNumber
