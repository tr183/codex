import Lex.BareTransfers

namespace Lex.BareTwoSides

open Finset Contract Filter

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {c₀ : ℝ}

theorem value_id_lt (hc : ∀ b ∈ G, C.chance b = c₀) (hc₀ : 0 < c₀)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l' s) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id l' := by
  classical
  filter_upwards [(Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : G ⊆ W.upto T := fun c hcG => W.mem_upto.2 (hT c hcG)
  have hval : ∀ m : C.Law, C.value T id m = c₀ * ∑ s ∈ C.states, C.prob s * total C G m s +
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * C.welfare m s b := fun m => by
    unfold Contract.value
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1
    unfold total
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => by simp only [id]; rw [hc b hb]; ring
  rw [hval l, hval l']
  have h2 : ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * C.welfare l s b ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * C.welfare l' s b :=
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hout s b (Finset.mem_sdiff.1 hb).2) (C.weight_pos s b).le
  nlinarith

theorem not_beaten_of_total (hc : ∀ b ∈ G, C.chance b = c₀) (hc₀ : 0 < c₀)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l' s) : ¬ C.Superior l l' := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((value_id_lt hc hc₀ hout hlt).and (h.1.apply id chooser_id)).exists
  exact absurd h2 (not_le.2 h1)

theorem not_beaten_of_total_apg (cap : W.Being → Prop) (hc : ∀ b ∈ G, C.chance b = c₀) (hc₀ : 0 < c₀)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l' s) :
    ¬ C.SuperiorAPG cap l l' := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((value_id_lt hc hc₀ hout hlt).and h.1).exists
  have h3 := h2 id chooser_id
  rw [valueAPG_id, valueAPG_id] at h3
  exact absurd h3 (not_le.2 h1)

theorem mean_total_lt (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l' s := by
  obtain ⟨s₀, h₀⟩ := hgt
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hge s) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩

theorem justifiedWithin_of_total (hf' : l' ∈ C.feasible) (hc : ∀ b ∈ G, C.chance b = c₀) (hc₀ : 0 < c₀)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l' s) :
    C.JustifiedWithin {l', l} l' := by
  refine ⟨hf', Or.inl rfl, fun m _ hm => ?_⟩
  rcases hm with rfl | hm
  · exact superior_irrefl _
  · rw [Set.mem_singleton_iff.1 hm]; exact not_beaten_of_total hc hc₀ hout hlt

def EqualStanding (C : Contract W) (G : Finset W.Being) : Prop := ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b'

theorem equalStanding_of_single (h : ∀ b ∈ G, W.kind b ≠ .animal ∧ copies b = 1) : EqualStanding C G := fun b hb b' hb' =>
  chance_eq_of_single (h b hb).1 (h b' hb').1 (h b hb).2 (h b' hb').2

theorem stands (hG : EqualStanding C G) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) :
    ¬ C.Superior l l' ∧ ∀ cap, ¬ C.SuperiorAPG cap l l' := by
  obtain ⟨s, hs⟩ := hgt
  obtain ⟨b₀, hb₀⟩ : G.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp [total] at hs
  have hc : ∀ b ∈ G, C.chance b = C.chance b₀ := fun b hb => hG b hb b₀ hb₀
  exact ⟨not_beaten_of_total hc (C.chance_pos b₀) hout (mean_total_lt hge ⟨s, hs⟩), fun cap =>
    not_beaten_of_total_apg cap hc (C.chance_pos b₀) hout (mean_total_lt hge ⟨s, hs⟩)⟩

theorem stands_of_cover {lam : ℝ} (hG : EqualStanding C G) (hlam : 1 ≤ lam)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hcover : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s)
    (hgt : ∃ s, lam * lossOf C G l l' s < gainOf C G l l' s) : ¬ C.Superior l l' ∧ ∀ cap, ¬ C.SuperiorAPG cap l l' := by
  have h := fun s => gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  have h1 := fun s => mul_le_mul_of_nonneg_right hlam (lossOf_nonneg (C := C) (G := G) (l := l) (l' := l') s)
  exact stands hG hout (fun s => by linarith [h s, h1 s, hcover s]) (hgt.imp fun s hs => by linarith [h s, h1 s])

theorem justified_of_two (hf : C.feasible = {l', l}) (hc : ∀ b ∈ G, C.chance b = c₀) (hc₀ : 0 < c₀)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∑ s ∈ C.states, C.prob s * total C G l s < ∑ s ∈ C.states, C.prob s * total C G l' s) : C.Justified l' := by
  have h := justifiedWithin_of_total (l := l) (l' := l') (by rw [hf]; exact Or.inl rfl) hc hc₀ hout hlt
  exact ⟨h.1, fun m hm => h.2.2 m hm (by rwa [hf] at hm)⟩

theorem superiorP_of_alike {u v : C.State → W.Being → ℝ} (hout : ∀ s b, b ∉ G → v s b ≤ u s b)
    (halike : ∀ s, ∀ b ∈ G, ∀ b' ∈ G, u s b - v s b = u s b' - v s b') (hge : ∀ s, ∑ b ∈ G, v s b ≤ ∑ b ∈ G, u s b)
    (hgt : ∃ s, ∑ b ∈ G, v s b < ∑ b ∈ G, u s b) : C.SuperiorP u v := by
  have key : ∀ s, ∀ b ∈ G, ∑ c ∈ G, u s c - ∑ c ∈ G, v s c = G.card * (u s b - v s b) := fun s b hb => by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun c hc => halike s c hc b hb, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ b ∈ G, (0 : ℝ) < G.card := fun b hb => by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩
  refine superiorP_of_le (fun s b => ?_) ?_
  · by_cases hb : b ∈ G
    · have h1 := key s b hb
      have h2 : 0 ≤ (G.card : ℝ) * (u s b - v s b) := by rw [← h1]; linarith [hge s]
      linarith [nonneg_of_mul_nonneg_right h2 (hcard b hb)]
    · exact hout s b hb
  · obtain ⟨s, hs⟩ := hgt
    obtain ⟨b, hb⟩ : G.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hs
    refine ⟨s, b, ?_⟩
    have h1 := key s b hb
    have h2 : 0 < (G.card : ℝ) * (u s b - v s b) := by rw [← h1]; linarith
    linarith [(mul_pos_iff_of_pos_left (hcard b hb)).1 h2]

theorem superior_of_alike (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (halike : ∀ s, ∀ b ∈ G, ∀ b' ∈ G, C.welfare l' s b - C.welfare l s b = C.welfare l' s b' - C.welfare l s b')
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : C.Superior l' l :=
  superiorP_of_alike hout halike hge hgt

theorem superior_of_level {k : C.State → ℝ} (hk : ∀ s, ∀ b ∈ G, k s ≤ C.welfare l' s b)
    (hmean : ∀ s, ∑ b ∈ G, C.chance b * (C.welfare l s b - k s) ≤ 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hlow : C.welfare l s₀ b₀ < k s₀) : C.Superior l' l := by
  classical
  have key : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤ ∑ b ∈ G, C.chance b * φ (C.welfare l' s b) := by
    intro φ hφ s
    obtain ⟨m, hm0, hm⟩ := chooser_supergradient hφ (k s)
    have h1 : ∑ b ∈ G, C.chance b * φ (C.welfare l s b) ≤
        ∑ b ∈ G, C.chance b * φ (C.welfare l' s b) + m * ∑ b ∈ G, C.chance b * (C.welfare l s b - k s) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hb => ?_
      have hc := (C.chance_pos b).le
      have h2 := mul_le_mul_of_nonneg_left (hm (C.welfare l s b)) hc
      have h3 := mul_le_mul_of_nonneg_left (hφ.1 (hk s b hb)) hc
      nlinarith
    have := mul_nonpos_of_nonneg_of_nonpos hm0 (hmean s)
    linarith
  have split : ∀ (φ : ℝ → ℝ) (m : C.Law) (T : ℕ), G ⊆ W.upto T → C.value T φ m =
      ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.chance b * φ (C.welfare m s b) +
        ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare m s b) := fun φ m T hT => by
    unfold Contract.value
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sdiff hT, add_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  have rest : ∀ (φ : ℝ → ℝ), Chooser φ → ∀ T, ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare l s b) ≤
      ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (C.welfare l' s b) := fun φ hφ T =>
    Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hφ.1 (hout s b (Finset.mem_sdiff.1 hb).2)) (C.weight_pos s b).le
  have hsub : ∀ T, G.sup W.gen ≤ T → G ⊆ W.upto T := fun T hT b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  refine ⟨Prefers.of_ge (G.sup W.gen) fun T hT φ hφ => ?_, fun x => min x (k s₀), chooser_min _, ?_⟩
  · rw [split φ l T (hsub T hT), split φ l' T (hsub T hT)]
    exact add_le_add (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (key φ hφ s) (C.prob_pos s).le) (rest φ hφ T)
  · filter_upwards [eventually_ge_atTop (G.sup W.gen)] with T hT
    rw [split _ l T (hsub T hT), split _ l' T (hsub T hT)]
    refine add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (key _ (chooser_min _) s) (C.prob_pos s).le) ⟨s₀, C.mem_states s₀,
      mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun b hb => ?_) ⟨b₀, hb₀, ?_⟩) (C.prob_pos s₀)⟩) (rest _ (chooser_min _) T)
    · refine mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
      show min (C.welfare l s₀ b) (k s₀) ≤ min (C.welfare l' s₀ b) (k s₀)
      rw [min_eq_right (hk s₀ b hb)]; exact min_le_right _ _
    · refine mul_lt_mul_of_pos_left ?_ (C.chance_pos b₀)
      show min (C.welfare l s₀ b₀) (k s₀) < min (C.welfare l' s₀ b₀) (k s₀)
      rw [min_eq_right (hk s₀ b₀ hb₀), min_eq_left hlow.le]; exact hlow

theorem superior_of_level_total (hG : EqualStanding C G) {k : C.State → ℝ} (hk : ∀ s, ∀ b ∈ G, k s ≤ C.welfare l' s b)
    (htot : ∀ s, total C G l s ≤ G.card * k s) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    {s₀ : C.State} {b₀ : W.Being} (hb₀ : b₀ ∈ G) (hlow : C.welfare l s₀ b₀ < k s₀) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h : C.Superior l' l := superior_of_level hk (fun s => ?_) hout hb₀ hlow
  · exact ⟨h, fun hf => not_justified_of_superior hf h⟩
  · have e : ∑ b ∈ G, C.chance b * (C.welfare l s b - k s) = C.chance b₀ * (total C G l s - G.card * k s) := by
      unfold total
      rw [Finset.sum_congr rfl fun b hb => by rw [hG b hb b₀ hb₀], ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b₀).le (sub_nonpos.2 (htot s))

theorem superiorAPG_of_alike (cap : W.Being → Prop)
    (hout : ∀ s b, b ∉ G → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b)
    (halike : ∀ s, ∀ b ∈ G, ∀ b' ∈ G, C.apgProfile cap (C.welfare l') s b - C.apgProfile cap (C.welfare l) s b =
      C.apgProfile cap (C.welfare l') s b' - C.apgProfile cap (C.welfare l) s b')
    (hge : ∀ s, ∑ b ∈ G, C.apgProfile cap (C.welfare l) s b ≤ ∑ b ∈ G, C.apgProfile cap (C.welfare l') s b)
    (hgt : ∃ s, ∑ b ∈ G, C.apgProfile cap (C.welfare l) s b < ∑ b ∈ G, C.apgProfile cap (C.welfare l') s b) :
    C.SuperiorAPG cap l' l := superiorP_of_alike hout halike hge hgt

namespace Models

open Worlds.Gen3 BareTransfers.Models

theorem equalStanding_two : EqualStanding cTwo {0, 1} := fun _ _ _ _ => rfl

theorem stands_two : (¬ cTwo.Superior false true ∧ ∀ cap, ¬ cTwo.SuperiorAPG cap false true) ∧ cTwo.Justified false := by
  refine ⟨stands_of_cover (G := {0, 1}) (lam := 3) equalStanding_two (by norm_num) (fun s b hb => ?_) (fun s => ?_)
    ⟨(0 : Fin 3), ?_⟩, not_provable.2.2.2.1⟩
  · fin_cases b
    · simp at hb
    · simp at hb
    · norm_num [wTwo]
  · rw [gain_two, loss_two]; norm_num
  · rw [gain_two, loss_two]; norm_num

end Models

end Lex.BareTwoSides
