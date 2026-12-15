import Lex.Contracts
import Lex.Freedom
import Lex.Worlds
import Lex.SharesGain

open Finset Filter

namespace Lex.Family

open Contract (prefers_of_progressive superior_of_progressive transfer_superior not_justified_of_pairTotal
  not_superior_of_pairTotal noDisapproval protectsExAnte_of_zero not_protectsExAnte_of_spared
  not_mem_cascadeSuffering not_mem_cascade Harmless GuardianCheck)

section Unions

variable {W : World} {C : Contract W}

variable {D : Disapproval C} {P : Finset W.Being} {l l' : C.Law}

theorem equal_shares_superior {G : Finset W.Being} {l l' : C.Law} {m : C.State → ℝ} {w0 : ℝ}
    (hch : ∀ b ∈ G, C.chance b = w0) (heq : ∀ s, ∀ b ∈ G, C.welfare l' s b = m s)
    (hmean : ∀ s, ∑ b ∈ G, C.welfare l s b ≤ G.card * m s)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b)
    (hstrict : ∃ s₀, ∃ b₀ ∈ G, C.welfare l s₀ b₀ < m s₀) : C.Superior l' l :=
  Contract.superior_of_equalize hch heq hmean hout hstrict

structure IncapableUnion (C : Contract W) (k t : W.Being) (lA lB : C.Law) : Prop where
  ward_le : ∀ s, C.welfare lA s t ≤ C.welfare lB s t
  harm : ∀ s, C.bad s k → C.welfare lA s t < C.welfare lB s t
  no_gain : ∀ s, C.welfare lA s k ≤ C.welfare lB s k
  rest : ∀ s b, b ≠ k → b ≠ t → C.welfare lA s b ≤ C.welfare lB s b

theorem IncapableUnion.paretoBetter {k t : W.Being} {lA lB : C.Law} (h : IncapableUnion C k t lA lB)
    (hk : W.actor k) : C.ParetoBetter lB lA :=
  let ⟨s, hs⟩ := Contract.exists_bad (C := C) hk
  Contract.paretoBetter_of_pair h.no_gain h.ward_le h.rest ⟨s, Or.inr (h.harm s hs)⟩

theorem IncapableUnion.not_justified {k t : W.Being} {lA lB : C.Law} (h : IncapableUnion C k t lA lB)
    (hk : W.actor k) (hlB : lB ∈ C.feasible) : ¬ C.Justified lA :=
  fun hj => hj.2 lB hlB (Contract.superior_of_paretoBetter (h.paretoBetter hk))

end Unions

section Divorce

def MutualDivorce (u₁ u₂ o₁ o₂ : ℝ) : Prop := ∃ τ, u₁ < o₁ - τ ∧ u₂ < o₂ + τ

def UnilateralDivorce (u₁ u₂ o₁ o₂ : ℝ) : Prop := ¬ ∃ τ, o₁ ≤ u₁ + τ ∧ o₂ ≤ u₂ - τ

theorem peters (u₁ u₂ o₁ o₂ : ℝ) :
    (MutualDivorce u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂) ∧ (UnilateralDivorce u₁ u₂ o₁ o₂ ↔ u₁ + u₂ < o₁ + o₂) := by
  refine ⟨⟨fun ⟨τ, h1, h2⟩ => by linarith, fun h => ⟨(o₁ - u₁ - o₂ + u₂) / 2, by linarith, by linarith⟩⟩,
    ⟨fun h => ?_, fun h ⟨τ, h1, h2⟩ => by linarith⟩⟩
  by_contra hn
  have hn' := not_lt.1 hn
  exact h ⟨o₁ - u₁, by linarith, by linarith⟩

theorem mutual_holdout {u₁ u₂ o₁ o₂ μ : ℝ} (h : o₁ + o₂ ≤ u₁ + u₂ + μ) :
    ¬ ∃ τ, u₁ < o₁ - τ ∧ u₂ + μ < o₂ + τ :=
  fun ⟨τ, h1, h2⟩ => by linarith

theorem unilateral_compensated (u₁ u₂ o₁ o₂ : ℝ) :
    (u₁ < o₁ - (u₂ - o₂) ↔ u₁ + u₂ < o₁ + o₂) ∧ o₂ + (u₂ - o₂) = u₂ :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, by ring⟩

variable {W : World} {C : Contract W}

structure DivorceRules (C : Contract W) (x y : W.Being) (lM lU : C.Law) : Prop where
  total_le : ∀ s, C.welfare lM s x + C.welfare lM s y ≤ C.welfare lU s x + C.welfare lU s y
  holdout : ∃ s, C.bad s y ∧ C.welfare lM s x + C.welfare lM s y < C.welfare lU s x + C.welfare lU s y
  rest : ∀ s b, b ≠ x → b ≠ y → C.welfare lM s b ≤ C.welfare lU s b

theorem DivorceRules.not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law}
    (h : DivorceRules C x y lM lU) (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lM lU) : ¬ C.Justified lM :=
  hS.not_justified_of_pairTotal hxy h.rest (h.holdout.imp fun _ hs => hs.2)

theorem DivorceRules.not_justified [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law} (h : DivorceRules C x y lM lU) (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hlU : lU ∈ C.feasible) : ¬ C.Justified lM :=
  DivorceRules.not_justified_of_sharesGain h hxy (hT.sharesGain hlU fun s => by
    rw [Contract.total, Contract.total, Finset.sum_pair hxy, Finset.sum_pair hxy]; exact h.total_le s)

theorem DivorceRules.not_superior {x y : W.Being} {lM lU : C.Law} (h : DivorceRules C x y lM lU) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) : ¬ C.Superior lM lU :=
  not_superior_of_pairTotal hxy hch h.rest h.total_le (h.holdout.imp fun _ hs => hs.2)

theorem cohen {q R : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hR : 0 < R) :
    ∃ k, 0 < k ∧ k < R ∧ (1 - q) * R - k < 0 ∧ 0 < R - k := by
  have h := mul_pos hq hR
  refine ⟨(1 - q / 2) * R, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem compensation_required_of_sharesGain [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being}
    {gain : C.State → ℝ} (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lN lC)
    (htot : ∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hpos : ∃ s, 0 < gain s) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) :
    ¬ C.Justified lN :=
  hS.not_justified_of_pairTotal hxy hrest (hpos.imp fun s hs => by rw [htot]; linarith)

theorem compensation_required [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being} {gain : C.State → ℝ} (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hlC : lC ∈ C.feasible)
    (htot : ∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hgain : ∀ s, 0 ≤ gain s) (hpos : ∃ s, 0 < gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) : ¬ C.Justified lN :=
  compensation_required_of_sharesGain hxy (hT.sharesGain hlC fun s => by
    rw [Contract.total, Contract.total, Finset.sum_pair hxy, Finset.sum_pair hxy, htot]; linarith [hgain s]) htot hpos
    hrest

theorem lumpSum {w τ : ℝ} (hτ : τ ≠ 0) (hw : w ≠ 0) :
    (∀ e, (1 - τ) * w * e - e ^ 2 / 2 ≤ (1 - τ) ^ 2 * w ^ 2 / 2) ∧
    (1 - τ) * w * ((1 - τ) * w) - ((1 - τ) * w) ^ 2 / 2 = (1 - τ) ^ 2 * w ^ 2 / 2 ∧
    (∀ e, w * e - e ^ 2 / 2 ≤ w ^ 2 / 2) ∧
    (w ^ 2 / 2 - τ * (1 - τ) * w ^ 2) - (1 - τ) ^ 2 * w ^ 2 / 2 = τ ^ 2 * w ^ 2 / 2 ∧
    0 < τ ^ 2 * w ^ 2 / 2 := by
  have h1 : 0 < τ ^ 2 := lt_of_le_of_ne (sq_nonneg τ) (Ne.symm (pow_ne_zero 2 hτ))
  have h2 : 0 < w ^ 2 := lt_of_le_of_ne (sq_nonneg w) (Ne.symm (pow_ne_zero 2 hw))
  refine ⟨fun e => by nlinarith [sq_nonneg (e - (1 - τ) * w)], by ring, fun e => by nlinarith [sq_nonneg (e - w)],
    by ring, by positivity⟩

theorem maintenance_lumpSum {lS lL : C.Law} {x y : W.Being} {τ : ℝ} {wage : C.State → ℝ}
    (hx : ∀ s, C.welfare lL s x - C.welfare lS s x = τ ^ 2 * wage s ^ 2 / 2)
    (hy : ∀ s, C.welfare lS s y ≤ C.welfare lL s y)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lS s b ≤ C.welfare lL s b)
    (hτ : τ ≠ 0) (hw : ∃ s, wage s ≠ 0) (hlL : lL ∈ C.feasible) : ¬ C.Justified lS := by
  obtain ⟨s₁, hs⟩ := hw
  have h1 : 0 < τ ^ 2 := lt_of_le_of_ne (sq_nonneg τ) (Ne.symm (pow_ne_zero 2 hτ))
  have h2 : 0 < wage s₁ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have h3 : 0 < τ ^ 2 * wage s₁ ^ 2 / 2 := by positivity
  have hp := Contract.paretoBetter_of_pair (x := x) (y := y) (fun s => by
      have : 0 ≤ τ ^ 2 * wage s ^ 2 / 2 := by positivity
      linarith [hx s]) hy hrest ⟨s₁, Or.inl (by linarith [hx s₁])⟩
  exact Contract.not_justified_of_better hlL hp.1 hp.2

theorem no_barred_exit {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop}
    {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) (hxy : x ≠ y) (hx : W.actor x)
    (habuse : ∀ s, C.bad s x → v < cost s) (hlD : lD ∈ C.feasible)
    (hby : bySurrender lS y z) (hirr : irreversible lS y z)
    (hrev : ∀ b w, bySurrender lD b w → ¬ irreversible lD b w) :
    ¬ C.Justified lS ∧ ¬ Contract.NoSurrenderEnforced C bySurrender irreversible lS ∧
      Contract.NoSurrenderEnforced C bySurrender irreversible lD ∧ (∀ b w, C.free lS b w → C.free lD b w) :=
  ⟨h.not_justified hxy hx habuse hlD, h.breaks_rule hby hirr, (h.reversible_ok hrev hby hirr).1, h.keeps⟩

end Divorce

section Parentage

theorem care_choice {c D₀ D₁ : ℝ} (hc : 0 < c) : (-D₀ ≤ -(c + D₁) ↔ c + D₁ ≤ D₀) ∧ -c < 0 :=
  ⟨⟨fun h => by linarith, fun h => by linarith⟩, by linarith⟩

theorem duty_tracks_dependency {d₀ d₁ D₀ D₁ : ℝ} (hd : 0 ≤ d₀ - d₁) (hD : 0 ≤ D₀ - D₁)
    (h : ∀ c, 0 ≤ c → (c + d₁ ≤ d₀ ↔ c + D₁ ≤ D₀)) : d₀ - d₁ = D₀ - D₁ := by
  rcases lt_trichotomy (d₀ - d₁) (D₀ - D₁) with hlt | heq | hgt
  · have := (h ((d₀ - d₁ + (D₀ - D₁)) / 2) (by linarith)).2 (by linarith)
    linarith
  · exact heq
  · have := (h ((d₀ - d₁ + (D₀ - D₁)) / 2) (by linarith)).1 (by linarith)
    linarith

variable {W : World} {C : Contract W}

theorem decider_duty_of_sharesGain [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain : C.State → ℝ}
    (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lO lD)
    (htot : ∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hpos : ∃ s, 0 < gain s) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) :
    ¬ C.Justified lO :=
  compensation_required_of_sharesGain hxy hS htot hpos hrest

theorem decider_duty [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain : C.State → ℝ} (hxy : x ≠ y)
    (hT : Contract.Transfers C {x, y}) (hlD : lD ∈ C.feasible)
    (htot : ∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hgain : ∀ s, 0 ≤ gain s) (hpos : ∃ s, 0 < gain s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) : ¬ C.Justified lO :=
  decider_duty_of_sharesGain hxy (hT.sharesGain hlD fun s => by
    rw [Contract.total, Contract.total, Finset.sum_pair hxy, Finset.sum_pair hxy, htot]; linarith [hgain s]) htot hpos
    hrest

theorem guardianship_ends {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b) (hx : ¬ C.free l b x)
    (hf : lift l b x ∈ C.feasible) (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ Contract.ExAnteFreedom C compt lift l :=
  Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf hothers hgain

theorem guardianship_ward {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} (h : C.Justified l) {b : W.Being} {x : W.Liberty} (hb : ∀ s, ¬ compt s b)
    (hf : lift l b x ∈ C.feasible) :
    ¬ Contract.SuperiorP C (Contract.judged C compt l (lift l b x) b) (C.welfare l) :=
  Freedom.guardianship h hb hf

end Parentage

section Support

theorem weiss_willis {a g g' h : ℝ} (ha : a < 1) (hg : g < g') : -g' + a * (g' + h) < -g + a * (g + h) := by
  nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hg)]

variable {W : World} {C : Contract W}

theorem child_support {lN lS : C.Law} {p c : W.Being} {t : C.State → ℝ} (hpc : p ≠ c)
    (hch : C.chance p = C.chance c)
    (hp : ∀ s, C.welfare lS s p = C.welfare lN s p - t s) (hc : ∀ s, C.welfare lS s c = C.welfare lN s c + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b)
    (hneed : ∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) : C.Superior lS lN :=
  transfer_superior hpc hch hp hc ht hmeans hrest hneed

end Support

section Custody

variable {W : World} {C : Contract W}

theorem best_interest {lP lI : C.Law} {p c : W.Being} (hpc : p ≠ c) (hch : C.chance p = C.chance c)
    (hgive : ∀ s, C.welfare lP s c ≤ C.welfare lI s p) (hget : ∀ s, C.welfare lP s c ≤ C.welfare lI s c)
    (hstake : ∀ s, C.welfare lP s p + C.welfare lP s c ≤ C.welfare lI s p + C.welfare lI s c)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lP s b ≤ C.welfare lI s b)
    (hs : ∃ s, C.welfare lP s c < C.welfare lI s c ∧ C.welfare lI s c ≤ C.welfare lI s p) : C.Superior lI lP :=
  superior_of_progressive hpc hch hgive hget hstake hrest hs

end Custody

section Adoption

theorem compensation_costs_only {p c : ℝ} : (p ≤ c → p - c ≤ 0) ∧ (c < p → 0 < p - c) :=
  ⟨fun h => by linarith, fun h => by linarith⟩

end Adoption

section Guardianship

variable {W : World} {C : Contract W}

theorem supported_decision {lB lS : C.Law} {y : W.Being}
    (hy : ∀ s, C.welfare lB s y ≤ C.welfare lS s y) (hgain : ∃ s, C.welfare lB s y < C.welfare lS s y)
    (hsame : ∀ s c, c ≠ y → C.welfare lB s c ≤ C.welfare lS s c) :
    Harmless C (noDisapproval C) {y} lB lS := by
  refine ⟨fun s b hb => ?_, ?_, fun s c hc => ?_⟩
  · rw [Finset.mem_singleton] at hb
    rw [hb]
    exact hy s
  · obtain ⟨s, hs⟩ := hgain
    exact ⟨s, y, Finset.mem_singleton_self y, hs⟩
  · rw [Finset.mem_singleton] at hc
    show C.welfare lB s c - C.welfare lS s c ≤ 0 - 0
    linarith [hsame s c hc]

theorem fiduciary_not_owner {lO lF : C.Law} {o a : W.Being} {t : C.State → ℝ} (hoa : o ≠ a)
    (hch : C.chance o = C.chance a)
    (ho : ∀ s, C.welfare lF s o = C.welfare lO s o - t s) (ha : ∀ s, C.welfare lF s a = C.welfare lO s a + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lO s a ≤ C.welfare lO s o - t s)
    (hrest : ∀ s b, b ≠ o → b ≠ a → C.welfare lO s b ≤ C.welfare lF s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lO s a + t s ≤ C.welfare lO s o - t s) : C.Superior lF lO :=
  transfer_superior hoa hch ho ha ht hmeans hrest hpos

theorem voidable_not_void_not_binding {lE lV lN : C.Law} {x y : W.Being}
    (hvoid : C.ParetoBetter lV lN) (hdef : Contracts.ConsentDefect C x y lE lV) (hxy : x ≠ y)
    (hch : C.chance x = C.chance y) (hx : W.actor x)
    (hloss : ∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y)
    (hlV : lV ∈ C.feasible) : ¬ C.Justified lN ∧ ¬ C.Justified lE :=
  ⟨fun hj => hj.2 lV hlV (Contract.superior_of_paretoBetter hvoid), hdef.not_justified hxy hch hx hloss hlV⟩

end Guardianship

section Proxy

theorem test_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {k L m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hk : k ≤ m * L) :
    m * φ (-L) + (1 - m) * φ 0 ≤ φ (-k) := by
  have h := hφ.2.2 (Set.mem_univ (-L)) (Set.mem_univ (0 : ℝ)) hm0 (sub_nonneg.2 hm1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_neg] at h
  exact h.trans (hφ.1 (by linarith))

theorem proxy_preferred {φ : ℝ → ℝ} (hφ : Chooser φ) {k L m : ℝ} (hm1 : m ≤ 1) (hL0 : 0 ≤ L) (hk : L ≤ k) :
    φ (-k) ≤ m * φ (-L) + (1 - m) * φ 0 := by
  have h1 : φ (-k) ≤ φ (-L) := hφ.1 (by linarith)
  have h2 : φ (-L) ≤ φ 0 := hφ.1 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hm1) (sub_nonneg.2 h2)]

theorem test_proxy_split {k L m : ℝ} (hm0 : 0 < m) (hk0 : 0 ≤ k) (h1 : m * L < k) (h2 : k < L) :
    -k < -(m * L) ∧ m * min (-L) (-k) + (1 - m) * min 0 (-k) < min (-k) (-k) := by
  refine ⟨by linarith, ?_⟩
  rw [min_eq_left (by linarith : -L ≤ -k), min_eq_right (by linarith : -k ≤ (0 : ℝ)), min_self]
  nlinarith [mul_pos hm0 (sub_pos.2 h2)]

end Proxy

section Household

theorem boskin_sheshinski {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * R / (a + b) + a * R / (a + b) = R ∧
    a * (b * R / (a + b)) ^ 2 + b * (a * R / (a + b)) ^ 2 + (a - b) ^ 2 * R ^ 2 / (4 * (a + b)) =
      (a + b) * (R / 2) ^ 2 := by
  have hab : a + b ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem boskin_sheshinski_lt {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hR : R ≠ 0) :
    a * (b * R / (a + b)) ^ 2 + b * (a * R / (a + b)) ^ 2 < (a + b) * (R / 2) ^ 2 := by
  have h := (boskin_sheshinski (R := R) ha hb).2
  have h1 : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hab)))
  have h2 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hR))
  have h3 : 0 < (a - b) ^ 2 * R ^ 2 / (4 * (a + b)) := by positivity
  linarith

theorem splitting_trilemma {T J : ℝ → ℝ} (hT : StrictConvexOn ℝ (Set.Ici 0) T) {y : ℝ} (hy : 0 < y)
    (hJ : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → J (y₁ + y₂) = T y₁ + T y₂) : False := by
  have h1 := hJ y y hy.le hy.le
  have h2 := hJ (y + y) 0 (by linarith) le_rfl
  rw [add_zero] at h2
  have h3 := hT.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ y + y))
    (by linarith : (0 : ℝ) ≠ y + y) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at h3
  have e : (1 : ℝ) / 2 * (y + y) = y := by ring
  rw [e] at h3
  linarith

variable {W : World} {C : Contract W}

theorem per_child_transfer {lD lT : C.Law} {r q : W.Being} {t : C.State → ℝ} (hrq : r ≠ q)
    (hch : C.chance r = C.chance q)
    (hr : ∀ s, C.welfare lT s r = C.welfare lD s r - t s) (hq : ∀ s, C.welfare lT s q = C.welfare lD s q + t s)
    (ht : ∀ s, 0 ≤ t s) (hmeans : ∀ s, C.welfare lD s q ≤ C.welfare lD s r - t s)
    (hrest : ∀ s b, b ≠ r → b ≠ q → C.welfare lD s b ≤ C.welfare lT s b)
    (hpos : ∃ s, 0 < t s ∧ C.welfare lD s q + t s ≤ C.welfare lD s r - t s) : C.Superior lT lD :=
  transfer_superior hrq hch hr hq ht hmeans hrest hpos

end Household

namespace Small

open Worlds.Small (B S kindF subF world bad ch mk badMinority_mk upto_all V value_mk not_superior_mk)

noncomputable def accW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ (b = 0 ∨ b = 2) then 1 else 0

def accFree (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ (b ≠ 0 ∧ b ≠ 2)

noncomputable abbrev accM : Contract world := mk Bool Set.univ accW accFree

noncomputable def accD : Disapproval accM where
  felt l s c := accW l s c - (if l = true ∧ c = 1 then 1 else 0)
  disapproval l _ c := if l = true ∧ c = 1 then 1 else 0
  disapproval_nonneg l _ c := by split_ifs <;> norm_num
  welfare_eq l s c := by show accW l s c = _; ring

theorem access_world : Harmless accM accD {0, 2} false true ∧ ¬ accM.Justified false ∧ accM.Justified true ∧
    ¬ Contract.WeighedFreedomStrict accM (fun _ _ => True) (fun _ _ _ => true) false := by
  have hH : Harmless accM accD {0, 2} false true := by
    refine ⟨fun s b hb => ?_, ⟨((0 : Fin 3), (0 : Fin 2)), 0, by simp, by simp [accW]⟩, fun s c hc => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [accW]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      fin_cases c <;> simp_all [accD, accW]
  refine ⟨hH, hH.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, ?_⟩
  · cases l'
    · exact Contract.not_superior_of_le hH.le
    · exact Contract.superior_irrefl _
  · exact hH.not_weighedFreedomStrict (b := 0) (x := ()) (by simp [accFree]) (Set.mem_univ _)

noncomputable def plW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ b.val < 3 then 1 else 0

noncomputable abbrev plM : Contract world := mk Bool Set.univ plW fun _ _ _ => True

noncomputable def shW (l : Bool) (_ : S) (b : B) : ℝ :=
  if b.val < 3 then (if l = true then 1 else if b = 0 then 3 else 0) else 0

noncomputable abbrev shM : Contract world := mk Bool Set.univ shW fun _ _ _ => True

theorem plural_world : Harmless plM (noDisapproval plM) {0, 1, 2} false true ∧ ¬ plM.Justified false ∧
    shM.Superior true false := by
  have hH : Harmless plM (noDisapproval plM) {0, 1, 2} false true := by
    refine ⟨fun s b hb => ?_, ⟨((0 : Fin 3), (0 : Fin 2)), 0, by simp, by simp [plW]⟩, fun s c hc => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> simp [plW]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      show plW false s c - plW true s c ≤ 0 - 0
      fin_cases c <;> simp_all [plW]
  refine ⟨hH, hH.not_justified (Set.mem_univ _), ?_⟩
  refine equal_shares_superior (G := {0, 1, 2}) (m := fun _ => 1) (w0 := 1) (fun b hb => ?_) (fun s b hb => ?_)
    (fun s => ?_) (fun s b hb => ?_) ⟨((0 : Fin 3), (0 : Fin 2)), 1, by simp, by simp [shW]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [ch]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl <;> simp [shW]
  · rw [show ({0, 1, 2} : Finset B).card = 3 from rfl]
    simp [shW]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    fin_cases b <;> simp_all [shW]

noncomputable def hmW (l : Bool) (_ : S) (b : B) : ℝ :=
  if l = true then (if b = 0 ∨ b = 2 then 1 else if b = 1 then -3 else 0) else 0

noncomputable abbrev hmM : Contract world := mk Bool Set.univ hmW fun _ _ _ => True

theorem harm_world : hmM.Justified false ∧
    hmM.welfare true ((0 : Fin 3), (0 : Fin 2)) 1 < hmM.welfare false ((0 : Fin 3), (0 : Fin 2)) 1 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, by norm_num [hmW]⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨id, chooser_id, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, hmW]⟩

noncomputable def icW (g : ℝ) (l : Bool) (s : S) (b : B) : ℝ :=
  if l = true then (if b = 0 then g else if b = 3 ∧ s.1 = 0 then -1 else 0) else 0

noncomputable abbrev icM (g : ℝ) : Contract world := mk Bool Set.univ (icW g) fun _ _ _ => True

theorem incapable_world :
    IncapableUnion (icM 0) 0 3 true false ∧ ¬ (icM 0).Justified true ∧
      (icM 10).Justified true ∧ (icM 10).Justified false ∧
      ¬ Contract.ProtectsExAnte (icM 10) true ∧ Contract.ProtectsExAnte (icM 10) false ∧
      true ∉ Contract.cascadeSuffering (icM 10) ∧ false ∈ Contract.cascadeSuffering (icM 10) := by
  have hP : IncapableUnion (icM 0) 0 3 true false := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s => ?_, fun s b h0 h3 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [icW]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [icW, bad]
    · simp [icW]
    · fin_cases b <;> simp_all [icW]
  have hJt : (icM 10).Justified true := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]⟩
    · exact Contract.superior_irrefl _
  have hJf : (icM 10).Justified false := by
    refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
    cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]⟩
  have hPf : Contract.ProtectsExAnte (icM 10) false := protectsExAnte_of_zero fun s b => by simp [icW]
  have hNt : ¬ Contract.ProtectsExAnte (icM 10) true := by
    refine not_protectsExAnte_of_spared (lB := false) (t := 3) (s₀ := ((0 : Fin 3), (0 : Fin 2)))
      (Set.mem_univ _) (by norm_num [icW]) id ?_ fun b => ?_
    · simp only [Contract.expWelfare]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]
    · simp only [Contract.expSuffering]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, icW]

  have hz : ∀ s b, (icM 10).suffering false s b = 0 := fun s b => by simp [icW]
  have hVf : Contract.VeiledProtects (icM 10) false := Contract.veiledProtects_of_zero hz
  have hVt : ¬ Contract.VeiledProtects (icM 10) true :=
    Contract.not_veiledProtects_of_lt (l' := false) (Set.mem_univ _)
      (fun s b => by rw [hz]; exact (icM 10).suffering_nonneg _ _ _) (s₀ := ((0 : Fin 3), (0 : Fin 2))) (x := 3)
      (by norm_num [icW]) (fun h => h)
  exact ⟨hP, hP.not_justified (by decide) (Set.mem_univ _), hJt, hJf, hNt, hPf,
    not_mem_cascadeSuffering hJf hVf hVt, Contract.mem_cascadeSuffering hJf (Or.inl hVf)⟩

noncomputable def dvW : Bool → S → B → ℝ
  | true, s, b => if b = 0 then 5 else if b = 1 then (if s.2 = 1 then 1 else 5) else 0
  | false, s, b => if b = 0 then (if s.2 = 1 then (if s.1 = 1 then 2 else 7 / 2) else 5)
      else if b = 1 then (if s.2 = 1 then (if s.1 = 1 then 1 else 5 / 2) else 5) else 0

noncomputable abbrev dvM : Contract world := mk Bool Set.univ dvW fun _ _ _ => True

theorem divorce_world : DivorceRules dvM 0 1 false true ∧ dvM.Justified false ∧ dvM.Justified true := by
  have hD : DivorceRules dvM 0 1 false true := by
    refine ⟨fun s => ?_, ⟨((1 : Fin 3), (1 : Fin 2)), by show bad _ _; decide, by norm_num [dvW]⟩,
      fun s b h0 h1 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [dvW]
    · fin_cases b <;> simp_all [dvW]
  refine ⟨hD, ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨fun x => min x (5 / 2), chooser_min _, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW]⟩
  · cases l'
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, dvW]⟩
    · exact Contract.superior_irrefl _

noncomputable def spW (t : ℝ) (l : Bool) (_ : S) (b : B) : ℝ :=
  if b = 0 then (if l = true then 4 - t else 4) else if b = 3 then (if l = true then t else 0) else 0

noncomputable abbrev spM (t : ℝ) : Contract world := mk Bool Set.univ (spW t) fun _ _ _ => True

theorem support_world : (spM 1).Superior true false ∧ ¬ (spM 1).Justified false ∧ (spM 5).Justified false := by
  have hS : (spM 1).Superior true false :=
    child_support (p := 0) (c := 3) (t := fun _ => 1) (by decide) (by simp [ch]) (fun s => by simp [spW])
      (fun s => by simp [spW]) (fun _ => by norm_num) (fun s => by norm_num [spW])
      (fun s b h0 h3 => by simp [spW, h0, h3]) ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num, by norm_num [spW]⟩
  refine ⟨hS, fun hj => hj.2 true (Set.mem_univ _) hS, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact not_superior_mk ⟨fun x => min x 0, chooser_min 0, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, spW]⟩

noncomputable def ctW (k : ℝ) (l : Bool) (_ : S) (b : B) : ℝ :=
  if b = 3 then (if l = true then 2 else 1) else if b = 0 then (if l = true then 2 else k) else 0

noncomputable abbrev ctM (k : ℝ) : Contract world := mk Bool Set.univ (ctW k) fun _ _ _ => True

theorem custody_world : (ctM 3).Superior true false ∧ (ctM 5).Justified true ∧ (ctM 5).Justified false := by
  refine ⟨best_interest (p := 0) (c := 3) (by decide) (by simp [ch]) (fun s => by norm_num [ctW])
    (fun s => by norm_num [ctW]) (fun s => by norm_num [ctW]) (fun s b h0 h3 => by simp [ctW, h0, h3])
    ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num [ctW], by norm_num [ctW]⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩⟩
  · cases l'
    · exact not_superior_mk ⟨fun x => min x 2, chooser_min 2, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ctW]⟩
    · exact Contract.superior_irrefl _
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mk ⟨id, chooser_id, by
        norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, ctW]⟩

inductive GLaw
  | none
  | evidence
  | blanket
  deriving DecidableEq

noncomputable def gW : GLaw → S → B → ℝ
  | .none, s, b => if b = 3 then (if s.1 = 0 then -2 else 1) else if b = 0 then 1 else 0
  | .evidence, _, b => if b = 3 then 1 else if b = 0 then 1 else 0
  | .blanket, s, b => if b = 3 ∨ b = 0 then (if s.1 = 0 then 1 else 0) else 0

noncomputable abbrev gM : Contract world := mk GLaw Set.univ gW fun _ _ _ => True

theorem guardian_world : GuardianCheck gM 0 3 .none .evidence ∧ ¬ gM.Justified .none ∧ ¬ gM.Justified .blanket ∧
    gM.Justified .evidence ∧ ¬ gM.Superior .blanket .none := by
  have hG : GuardianCheck gM 0 3 .none .evidence := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [gW]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [gW, bad] <;> norm_num
    · fin_cases c <;> simp_all [gW]
  have hS := hG.superior (by decide)
  have hle : ∀ s b, gM.welfare .blanket s b ≤ gM.welfare .evidence s b := by
    rintro ⟨i, j⟩ b
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [gW]
  have hlt : ∃ s b, gM.welfare .blanket s b < gM.welfare .evidence s b :=
    ⟨((1 : Fin 3), (0 : Fin 2)), 3, by norm_num [gW]⟩
  refine ⟨hG, hG.not_justified (by decide) (Set.mem_univ _),
    Contract.not_justified_of_better (Set.mem_univ _) hle hlt, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    not_superior_mk ⟨id, chooser_id, by
      norm_num [V, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, gW]⟩⟩
  cases l'
  · exact Contract.superior_asymm hS
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hle

inductive CLaw
  | enforce
  | voidable
  | void
  deriving DecidableEq

noncomputable def cW : CLaw → S → B → ℝ
  | .enforce, s, b => if s.1 = 0 then (if b = 0 then 1 else if b = 3 then -2 else 0)
      else if s.2 = 1 ∧ (b = 0 ∨ b = 3) then 1 else 0
  | .voidable, s, b => if s.1 ≠ 0 ∧ s.2 = 1 ∧ (b = 0 ∨ b = 3) then 1 else 0
  | .void, _, _ => 0

noncomputable abbrev cM : Contract world := mk CLaw Set.univ cW fun _ _ _ => True

theorem capacity_world : Contracts.ConsentDefect cM 0 3 .enforce .voidable ∧ ¬ cM.Justified .void ∧
    ¬ cM.Justified .enforce ∧ cM.Justified .voidable := by
  have hD : Contracts.ConsentDefect cM 0 3 .enforce .voidable := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s b h0 h3 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> fin_cases b <;> simp_all [cW]
  have hloss : ∀ s, cM.bad s 0 → cM.welfare .enforce s 0 + cM.welfare .enforce s 3 <
      cM.welfare .voidable s 0 + cM.welfare .voidable s 3 := by
    rintro ⟨i, j⟩ hs
    fin_cases i <;> fin_cases j <;> simp_all [cW, bad]
  have hP : cM.ParetoBetter .voidable .void := by
    refine ⟨fun s b => ?_, ⟨((1 : Fin 3), (1 : Fin 2)), 0, by norm_num [cW]⟩⟩
    obtain ⟨i, j⟩ := s
    fin_cases i <;> fin_cases j <;> fin_cases b <;> norm_num [cW]
  have hch : cM.chance 0 = cM.chance 3 := by simp [ch]
  have hx : world.actor 0 := by decide
  obtain ⟨h1, h2⟩ := voidable_not_void_not_binding hP hD (by decide) hch hx hloss (Set.mem_univ _)
  refine ⟨hD, h1, h2, Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_asymm (hD.superior (by decide) hch hx hloss)
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le hP.1

noncomputable def dvTW (l : Bool × (S → ℝ)) (s : S) (b : B) : ℝ :=
  dvW l.1 s b + (if b = 0 then l.2 s else if b = 1 then -l.2 s else 0)

noncomputable abbrev dvTM : Contract world := mk (Bool × (S → ℝ)) Set.univ dvTW fun _ _ _ => True

theorem divorce_transfers_world : Contract.Transfers dvTM {0, 1} ∧ DivorceRules dvTM 0 1 (false, 0) (true, 0) ∧
    ¬ dvTM.Justified (false, 0) := by
  have hT : Contract.Transfers dvTM {0, 1} := by
    intro l' _ τ hτ
    refine ⟨(l'.1, fun s => l'.2 s + τ s 0), Set.mem_univ _, fun s b => ?_⟩
    have h1 : τ s 1 = -τ s 0 := by
      have := hτ s
      rw [Finset.sum_pair (by decide : (0 : B) ≠ 1)] at this
      linarith
    fin_cases b <;> simp [dvTW, h1] <;> ring
  have hD : DivorceRules dvTM 0 1 (false, 0) (true, 0) := by
    refine ⟨fun s => ?_, ⟨((1 : Fin 3), (1 : Fin 2)), by show bad _ _; decide, by norm_num [dvTW, dvW]⟩,
      fun s b h0 h1 => ?_⟩
    · obtain ⟨i, j⟩ := s
      fin_cases i <;> fin_cases j <;> norm_num [dvTW, dvW]
    · fin_cases b <;> simp_all [dvTW, dvW]
  exact ⟨hT, hD, hD.not_justified (by decide) hT (Set.mem_univ _)⟩

noncomputable def bCost (s : S) : ℝ := if s.1 = 1 then 9 / 2 else 1

noncomputable def bW : Bool → S → B → ℝ
  | false, s, b => if b = 0 then 3 - bCost s else if b = 1 then 1 else 0
  | true, s, b => if b = 0 then Contracts.sellerWelfare 3 (bCost s) 4 true (decide (bCost s ≤ 4))
      else if b = 1 then Contracts.buyerPay 4 3 4 true (decide (bCost s ≤ 4)) else 0

def bFree (l : Bool) (b : B) (_ : Unit) : Prop := l = true ∨ b ≠ 0

def bBy (l : Bool) (b : B) (_ : Unit) : Prop := l = false ∧ b = 0

noncomputable abbrev bM : Contract world := mk Bool Set.univ bW bFree

theorem barred_world : Contracts.Surrender bM 1 0 4 3 bCost () false true ∧ ¬ bM.Justified false ∧
    ¬ Contract.NoSurrenderEnforced bM bBy bBy false ∧ Contract.NoSurrenderEnforced bM bBy bBy true := by
  have hS : Contracts.Surrender bM 1 0 4 3 bCost () false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b h1 h0 => ?_, ?_, Or.inl rfl,
      fun b w _ => Or.inl rfl⟩
    · simp [bW]
    · norm_num [bW]
    · simp [bW]
    · simp [bW]
    · fin_cases b <;> simp_all [bW]
    · simp [bFree]
  have hbad : ∀ s, bM.bad s 1 → 4 < bCost s := by
    rintro ⟨i, j⟩ hs
    fin_cases i <;> fin_cases j <;> simp [bad] at hs <;> norm_num [bCost]
  obtain ⟨h1, h2, h3, -⟩ := no_barred_exit (bySurrender := bBy) (irreversible := bBy) hS (by decide) (by decide)
    hbad (Set.mem_univ _) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun b w hb => absurd hb.1 (by decide))
  exact ⟨hS, h1, h2, h3⟩

noncomputable def adW (l : Bool) (_ : S) (b : B) : ℝ := if l = true ∧ (b = 2 ∨ b = 3) then 1 else 0

noncomputable abbrev adM : Contract world := mk Bool Set.univ adW fun _ _ _ => True

noncomputable def suW (l : Bool) (_ : S) (b : B) : ℝ := if b = 1 then (if l = true then 2 else 1) else 0

noncomputable abbrev suM : Contract world := mk Bool Set.univ suW fun _ _ _ => True

noncomputable def aiW (l : Bool) (_ : S) (b : B) : ℝ :=
  if b = 0 then (if l = true then 3 else 4) else if b = 2 then (if l = true then 2 else 1) else 0

noncomputable abbrev aiM : Contract world := mk Bool Set.univ aiW fun _ _ _ => True

theorem guardianship_world : Harmless adM (noDisapproval adM) {2, 3} false true ∧ ¬ adM.Justified false ∧
    ¬ suM.Justified false ∧ aiM.Superior true false := by
  have hA : Harmless adM (noDisapproval adM) {2, 3} false true := by
    refine ⟨fun s b hb => ?_, ⟨((0 : Fin 3), (0 : Fin 2)), 2, by simp, by simp [adW]⟩, fun s c hc => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [adW]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      show adW false s c - adW true s c ≤ 0 - 0
      fin_cases c <;> simp_all [adW]
  have hS := supported_decision (C := suM) (lB := false) (lS := true) (y := 1) (fun s => by norm_num [suW])
    ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num [suW]⟩ (fun s c hc => by simp [suW, hc])
  refine ⟨hA, hA.not_justified (Set.mem_univ _), hS.not_justified (Set.mem_univ _), ?_⟩
  exact fiduciary_not_owner (o := 0) (a := 2) (t := fun _ => 1) (by decide) (by simp [ch])
    (fun s => by norm_num [aiW]) (fun s => by norm_num [aiW]) (fun _ => by norm_num) (fun s => by norm_num [aiW])
    (fun s b h0 h2 => by simp [aiW, h0, h2]) ⟨((0 : Fin 3), (0 : Fin 2)), by norm_num, by norm_num [aiW]⟩

@[deprecated (since := "2026-12-11")] alias B := Worlds.Small.B
@[deprecated (since := "2026-12-11")] alias S := Worlds.Small.S
@[deprecated (since := "2026-12-11")] alias kindF := Worlds.Small.kindF
@[deprecated (since := "2026-12-11")] alias subF := Worlds.Small.subF
@[deprecated (since := "2026-12-11")] alias world := Worlds.Small.world
@[deprecated (since := "2026-12-11")] alias bad := Worlds.Small.bad
@[deprecated (since := "2026-12-11")] alias ch := Worlds.Small.ch
@[deprecated (since := "2026-12-11")] alias mk := Worlds.Small.mk
@[deprecated (since := "2026-12-11")] alias badMinority_mk := Worlds.Small.badMinority_mk
@[deprecated (since := "2026-12-11")] alias upto_all := Worlds.Small.upto_all
@[deprecated (since := "2026-12-11")] alias V := Worlds.Small.V
@[deprecated (since := "2026-12-11")] alias value_mk := Worlds.Small.value_mk
@[deprecated (since := "2026-12-11")] alias not_superior_mk := Worlds.Small.not_superior_mk

end Small

@[deprecated (since := "2026-12-11")] alias prefers_of_progressive := Contract.prefers_of_progressive
@[deprecated (since := "2026-12-11")] alias superior_of_progressive := Contract.superior_of_progressive
@[deprecated (since := "2026-12-11")] alias transfer_superior := Contract.transfer_superior
@[deprecated (since := "2026-12-11")] alias not_justified_of_pairTotal := Contract.not_justified_of_pairTotal
@[deprecated (since := "2026-12-11")] alias not_superior_of_pairTotal := Contract.not_superior_of_pairTotal
@[deprecated (since := "2026-12-11")] alias noDisapproval := Contract.noDisapproval
@[deprecated (since := "2026-12-11")] alias protectsExAnte_of_zero := Contract.protectsExAnte_of_zero
@[deprecated (since := "2026-12-11")] alias not_protectsExAnte_of_spared := Contract.not_protectsExAnte_of_spared
@[deprecated (since := "2026-12-11")] alias not_mem_cascadeSuffering := Contract.not_mem_cascadeSuffering
@[deprecated (since := "2026-12-11")] alias not_mem_cascade := Contract.not_mem_cascade
@[deprecated (since := "2026-12-11")] alias Harmless := Contract.Harmless
@[deprecated (since := "2026-12-11")] alias Harmless.le := Contract.Harmless.le
@[deprecated (since := "2026-12-11")] alias Harmless.paretoBetter := Contract.Harmless.paretoBetter
@[deprecated (since := "2026-12-11")] alias Harmless.not_justified := Contract.Harmless.not_justified
@[deprecated (since := "2026-12-11")] alias Harmless.not_weighedFreedomStrict := Contract.Harmless.not_weighedFreedomStrict

@[deprecated (since := "2026-12-11")] alias GuardianCheck := Contract.GuardianCheck
@[deprecated (since := "2026-12-11")] alias GuardianCheck.superior := Contract.GuardianCheck.superior
@[deprecated (since := "2026-12-11")] alias GuardianCheck.not_justified := Contract.GuardianCheck.not_justified

end Lex.Family
