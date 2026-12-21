import Lex.DrawBandOrder

namespace Lex.DrawBandOrder

open DrawRanges MinCascade Set

theorem floor_one_alone (Suff Free Rights : ℝ → Prop) (S : Set ℝ) (hS : S ⊆ Icc 0 1) (h1 : (1 : ℝ) ∈ S)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) {mA mB L : ℝ} (hB : mB < L) (hA : L ≤ mA) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = {1} := by
  rw [undom_floor_only _ _ _ _ _ hc]
  have hF1 : FloorR mA mB L 1 := ⟨fun h => absurd h (lt_irrefl 1), fun _ => hA⟩
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hF | hnone⟩
    · by_contra hne
      have := hF.1 (lt_of_le_of_ne (hS ht).2 hne)
      linarith
    · exact absurd hF1 (hnone 1 h1)
  · rintro rfl
    exact ⟨h1, Or.inl hF1⟩

theorem floor_all_of_eq (Suff Free Rights : ℝ → Prop) (S : Set ℝ)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) {mA mB L : ℝ} (hA : L ≤ mA) (hB : L ≤ mB) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = S := by
  rw [undom_floor_only _ _ _ _ _ hc]
  ext t
  exact ⟨fun h => h.1, fun ht => ⟨ht, Or.inl ⟨fun _ => hB, fun _ => hA⟩⟩⟩

theorem floor_all_of_zero_not_mem (Suff Free Rights : ℝ → Prop) (S : Set ℝ) (hS : S ⊆ Icc 0 1) (h0 : (0 : ℝ) ∉ S)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) {mA mB L : ℝ} (hA : mA < L) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = S := by
  rw [undom_floor_only _ _ _ _ _ hc]
  ext t
  refine ⟨fun h => h.1, fun ht => ⟨ht, Or.inr fun b hb hF => ?_⟩⟩
  have hb0 : 0 < b := lt_of_le_of_ne (hS hb).1 (fun e => h0 (e ▸ hb))
  have := hF.2 hb0
  linarith

theorem floor_all_of_one_not_mem (Suff Free Rights : ℝ → Prop) (S : Set ℝ) (hS : S ⊆ Icc 0 1) (h1 : (1 : ℝ) ∉ S)
    (hc : ∀ P ∈ [Suff, Free, Rights], ∀ a ∈ S, ∀ b ∈ S, P a → P b) {mA mB L : ℝ} (hB : mB < L) :
    undom [Suff, Free, Rights, FloorR mA mB L] S = S := by
  rw [undom_floor_only _ _ _ _ _ hc]
  ext t
  refine ⟨fun h => h.1, fun ht => ⟨ht, Or.inr fun b hb hF => ?_⟩⟩
  have hb1 : b < 1 := lt_of_le_of_ne (hS hb).2 (fun e => h1 (e ▸ hb))
  have := hF.1 hb1
  linarith

def ConvLeftG (q g D H : ℝ) : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ Permitted (Conviction.V q g D H) u}

theorem conviction_floor_only_g (q g D H : ℝ) (Free Rights : ℝ → Prop)
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeftG q g D H, ∀ b ∈ ConvLeftG q g D H, P a → P b) (mA mB L : ℝ) :
    undom [SuffD (Conviction.V q g D H) (Conviction.V q g D H) (ConvLeftG q g D H), Free, Rights,
      FloorR mA mB L] (ConvLeftG q g D H) =
      {u | u ∈ ConvLeftG q g D H ∧ (FloorR mA mB L u ∨ ∀ v ∈ ConvLeftG q g D H, ¬ FloorR mA mB L v)} := by
  have hS : ConvLeftG q g D H ⊆ Icc 0 1 := fun _ h => h.1
  refine undom_floor_only _ _ _ _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · exact hc _ (by simp) a ha b hb hPa
  · exact hc _ (by simp) a ha b hb hPa

theorem conviction_constant {q g D H : ℝ} {Free Rights : ℝ → Prop}
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeftG q g D H, ∀ b ∈ ConvLeftG q g D H, P a → P b) :
    ∀ P ∈ [SuffD (Conviction.V q g D H) (Conviction.V q g D H) (ConvLeftG q g D H), Free, Rights],
      ∀ a ∈ ConvLeftG q g D H, ∀ b ∈ ConvLeftG q g D H, P a → P b := by
  intro P hP a ha b hb hPa
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact suffD_of_permitted (S := ConvLeftG q g D H) (fun _ h => h.1) hb.2
  · exact hc _ (by simp) a ha b hb hPa
  · exact hc _ (by simp) a ha b hb hPa

theorem conviction_alone_g {q g D H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H)
    (hev : (1 - q) * D < q * H) {Free Rights : ℝ → Prop}
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeftG q g D H, ∀ b ∈ ConvLeftG q g D H, P a → P b) {mA mB : ℝ}
    (hlt : mB < mA) :
    undom [SuffD (Conviction.V q g D H) (Conviction.V q g D H) (ConvLeftG q g D H), Free, Rights,
      FloorR mA mB mA] (ConvLeftG q g D H) = {1} := by
  have h1 : (1 : ℝ) ∈ ConvLeftG q g D H :=
    ⟨⟨zero_le_one, le_rfl⟩, (Conviction.permitted_iff hq0 hq1 hD hH hev ⟨zero_le_one, le_rfl⟩).2
      (clamp01_mem _).2⟩
  exact floor_one_alone _ _ _ (ConvLeftG q g D H) (fun _ h => h.1) h1 (conviction_constant hc) hlt le_rfl

theorem acquittal_alone_g {q g D H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H)
    (hev : (1 - q) * D < q * H) (hHg : H ≤ g) {Free Rights : ℝ → Prop}
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeftG q g D H, ∀ b ∈ ConvLeftG q g D H, P a → P b) {mA mB : ℝ}
    (hlt : mA < mB) :
    undom [SuffD (Conviction.V q g D H) (Conviction.V q g D H) (ConvLeftG q g D H), Free, Rights,
      FloorR mA mB mB] (ConvLeftG q g D H) = {0} := by
  have h0 : (0 : ℝ) ∈ ConvLeftG q g D H :=
    ⟨⟨le_rfl, zero_le_one⟩, (Conviction.acquittal_permitted_iff hq0 hq1 hD hH hev).2 hHg⟩
  exact floor_zero_alone _ _ _ (ConvLeftG q g D H) (fun _ h => h.1) h0 (conviction_constant hc) hlt le_rfl

theorem conviction_all_kept_g {q g D H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D) (hH : 0 < H)
    (hev : (1 - q) * D < q * H) (hgH : g < H) {Free Rights : ℝ → Prop}
    (hc : ∀ P ∈ [Free, Rights], ∀ a ∈ ConvLeftG q g D H, ∀ b ∈ ConvLeftG q g D H, P a → P b) {mA mB : ℝ}
    (hlt : mA < mB) :
    undom [SuffD (Conviction.V q g D H) (Conviction.V q g D H) (ConvLeftG q g D H), Free, Rights,
      FloorR mA mB mB] (ConvLeftG q g D H) = ConvLeftG q g D H := by
  have h0 : (0 : ℝ) ∉ ConvLeftG q g D H := fun (h : (0 : ℝ) ∈ ConvLeftG q g D H) =>
    absurd ((Conviction.acquittal_permitted_iff hq0 hq1 hD hH hev).1 h.2) (not_le.2 hgH)
  exact floor_all_of_zero_not_mem _ _ _ (ConvLeftG q g D H) (fun _ h => h.1) h0 (conviction_constant hc) hlt

def LeftG (p g c d : ℝ) : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ Permitted (Precaution.V p g c d) t}

theorem measure_free_floor_only_g (p g c d : ℝ) (Rights : ℝ → Prop)
    (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) (mA mB L : ℝ) :
    undom [SuffD (Precaution.V p g c d) (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR mA mB L] (LeftG p g c d) =
      {t | t ∈ LeftG p g c d ∧ (FloorR mA mB L t ∨ ∀ v ∈ LeftG p g c d, ¬ FloorR mA mB L v)} := by
  have hS : LeftG p g c d ⊆ Icc 0 1 := fun _ h => h.1
  refine undom_floor_only _ _ _ _ _ fun P hP a ha b hb hPa => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact suffD_of_permitted hS hb.2
  · trivial
  · exact hR a ha b hb hPa

theorem measure_constant {p g c d : ℝ} {Rights : ℝ → Prop}
    (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) :
    ∀ P ∈ [SuffD (Precaution.V p g c d) (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights],
      ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, P a → P b := by
  intro P hP a ha b hb hPa
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact suffD_of_permitted (S := LeftG p g c d) (fun _ h => h.1) hb.2
  · trivial
  · exact hR a ha b hb hPa

theorem zero_mem_leftG {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c) :
    (0 : ℝ) ∈ LeftG p g c d :=
  ⟨⟨le_rfl, zero_le_one⟩, (Precaution.permitted_iff hp hc hd htot ⟨le_rfl, zero_le_one⟩).2 (clamp01_mem _).1⟩

theorem no_measure_alone_g {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c)
    {Rights : ℝ → Prop} (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b) {mA mB : ℝ}
    (hlt : mA < mB) :
    undom [SuffD (Precaution.V p g c d) (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR mA mB mB] (LeftG p g c d) = {0} :=
  floor_zero_alone _ _ _ (LeftG p g c d) (fun _ h => h.1) (zero_mem_leftG hp hc hd htot) (measure_constant hR) hlt le_rfl

theorem certain_measure_alone_g {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c)
    (hcg : c ≤ g) {Rights : ℝ → Prop} (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b)
    {mA mB : ℝ} (hlt : mB < mA) :
    undom [SuffD (Precaution.V p g c d) (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR mA mB mA] (LeftG p g c d) = {1} :=
  floor_one_alone _ _ _ (LeftG p g c d) (fun _ h => h.1)
    (show (1 : ℝ) ∈ LeftG p g c d from ⟨⟨zero_le_one, le_rfl⟩, (Precaution.certain_permitted_iff hp hc hd htot).2 hcg⟩)
    (measure_constant hR) hlt le_rfl

theorem measure_all_kept_g {p g c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (htot : p * d < c)
    (hgc : g < c) {Rights : ℝ → Prop} (hR : ∀ a ∈ LeftG p g c d, ∀ b ∈ LeftG p g c d, Rights a → Rights b)
    {mA mB : ℝ} (hlt : mB < mA) :
    undom [SuffD (Precaution.V p g c d) (Precaution.V p g c d) (LeftG p g c d), fun _ => True, Rights,
      FloorR mA mB mA] (LeftG p g c d) = LeftG p g c d :=
  floor_all_of_one_not_mem _ _ _ (LeftG p g c d) (fun _ h => h.1)
    (fun (h : (1 : ℝ) ∈ LeftG p g c d) => absurd ((Precaution.certain_permitted_iff hp hc hd htot).1 h.2) (not_le.2 hgc)) (measure_constant hR) hlt

end Lex.DrawBandOrder
