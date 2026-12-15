import Lex.Checks
import Lex.DueProcess
import Lex.EqualRights
import Lex.FederalCourts
import Lex.Policing
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.NationalSecurity

variable {W : World} {C : Contract W}

section Classification

alias declassifier_superior := Checks.Remedy.superior

theorem unreviewed_classification_not_justified {holder : C.Office → W.Being} {l l' : C.Law}
    (R : Checks.Remedy C holder l l') (hp : R.Progressive) (hw : R.Worth) (hf : l' ∈ C.feasible) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf (R.superior hp hw)

theorem self_declassification_void {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  R.same_holder_not_superior h

theorem overclassifies {ι : Type*} (I : Finset ι) (v d g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    I.filter (fun i => d i < v i) ⊆ I.filter (fun i => d i < v i + g i) := by
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, by linarith [hg i]⟩

theorem overclassification_loses {ι : Type*} (I : Finset ι) (v d g : ι → ℝ) {i₀ : ι}
    (hi₀ : i₀ ∈ I) (h₁ : v i₀ < d i₀) (h₂ : d i₀ < v i₀ + g i₀) :
    ∑ i ∈ I.filter (fun i => d i < v i + g i), (v i - d i) <
      ∑ i ∈ I.filter (fun i => 0 < v i - d i), (v i - d i) :=
  select_lt_of_neg I _ (Finset.filter_subset _ _) _ (Finset.mem_filter.2 ⟨hi₀, h₂⟩) (by linarith)

theorem secrecy_expires {s δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) :
    ∃ T : ℕ, ∀ t ≥ T, s * δ ^ t < c :=
  General.exists_mul_pow_lt hδ0 hδ1 hc

alias expired_stays := General.mul_pow_le_stays

theorem geom_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (N : ℕ) : ∑ t ∈ range N, δ ^ t ≤ 1 / (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  rw [geom_sum_eq h1.ne N, le_div_iff₀ hpos]
  have hd : δ - 1 ≠ 0 := by linarith
  have e : (δ ^ N - 1) / (δ - 1) * (1 - δ) = 1 - δ ^ N := by
    field_simp
    ring
  rw [e]
  linarith [pow_nonneg h0 N]

theorem permanent_loss_unbounded {s δ c : ℝ} (hs : 0 ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : 0 < c) (M : ℝ) :
    ∃ N : ℕ, ∑ t ∈ range N, (s * δ ^ t - c) < M := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((s / (1 - δ) - M) / c)
  refine ⟨N, ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : s * ∑ t ∈ range N, δ ^ t ≤ s / (1 - δ) := by
    calc s * ∑ t ∈ range N, δ ^ t ≤ s * (1 / (1 - δ)) := mul_le_mul_of_nonneg_left (geom_le hδ0 hδ1 N) hs
      _ = s / (1 - δ) := by ring
  have h2 : s / (1 - δ) - M < N * c := by
    rw [div_lt_iff₀ hc] at hN
    linarith
  linarith

theorem no_secret_sanction {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S) (hC : DueProcess.CostOnly S)
    {l : C.Law} (h : C.Justified l) : ∀ s b, S.sanction l s b ≤ S.prescribed l s b :=
  DueProcess.nulla_poena hA hC h

theorem secret_sanction_not_justified {S : DueProcess.Sanctions C} (hA : DueProcess.Announced S)
    (hC : DueProcess.CostOnly S) {l : C.Law} (hr : S.Retroactive l) : ¬ C.Justified l :=
  fun h => h.2 _ (S.prosp_feasible l h.1) (DueProcess.prosp_superior hA hC hr)

end Classification

section Court

theorem advocate_rate_le {p r₀ rₐ : ℝ} (hp : 0 ≤ p) (hr : r₀ ≤ rₐ) : p * (1 - rₐ) ≤ p * (1 - r₀) := by
  nlinarith

theorem advocate_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hlt : R.burden < p * (rₐ - r₀) * R.stake case) : C.Superior l' l :=
  Courts.Reform.superior_of_rates R hp hc h (advocate_rate_le hp0 hr)
    (by rw [show p * (1 - r₀) - p * (1 - rₐ) = p * (rₐ - r₀) by ring]; exact hlt)

theorem exparte_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {p r₀ rₐ : ℝ} (hp0 : 0 ≤ p) (hr : r₀ ≤ rₐ)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = p * (1 - r₀) * case b ∧
      Courts.mass C R.wrong' b = p * (1 - rₐ) * case b)
    (hlt : R.burden < p * (rₐ - r₀) * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (advocate_superior R hp hc hp0 hr h hlt)

def procCost (p r L q H : ℝ) : ℝ := p * (1 - r) * L + q * H

theorem advocate_beats_disclosure {p r L qa qd H : ℝ} (hq : qa < qd) (hH : 0 < H) :
    procCost p r L qa H < procCost p r L qd H := by
  unfold procCost
  nlinarith

theorem advocate_beats_exparte_iff {p r₀ rₐ L qa H : ℝ} :
    procCost p rₐ L qa H < procCost p r₀ L 0 H ↔ qa * H < p * (rₐ - r₀) * L := by
  unfold procCost
  constructor <;> intro h <;> nlinarith

theorem spread_prefers {φ : ℝ → ℝ} (hφ : Chooser φ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (w L : ℝ) :
    θ * φ (w - L) + (1 - θ) * φ w ≤ φ (w - θ * L) := by
  have := Chooser.jensen2 hφ (a := w - L) (b := w) h0 h1
  rwa [show θ * (w - L) + (1 - θ) * w = w - θ * L by ring] at this

theorem compensated_invocation {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (v L : ι → ℝ) :
    ∑ i ∈ A, (v i - L i) ≤ ∑ i ∈ I.filter (fun i => L i < v i), (v i - L i) := by
  have h := select_optimal I A hA (fun i => v i - L i)
  have e : I.filter (fun i => 0 < v i - L i) = I.filter (fun i => L i < v i) :=
    Finset.filter_congr fun i _ => sub_pos
  rwa [e] at h

def wrongRate (p f r : ℝ) : ℝ := p * f * (1 - r)

theorem untested_rate (p f : ℝ) : wrongRate p f 0 = p * f := by
  unfold wrongRate; ring

theorem untested_meets_iff {p f ε : ℝ} : wrongRate p f 0 ≤ ε ↔ p * f ≤ ε := by
  rw [untested_rate]

theorem tested_meets_iff {p f r ε : ℝ} (hpf : 0 < p * f) : wrongRate p f r ≤ ε ↔ 1 - ε / (p * f) ≤ r := by
  unfold wrongRate
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpf]
  constructor <;> intro h <;> nlinarith

theorem abuse_deterred_iff {g ρ P : ℝ} : g - ρ * P < 0 ↔ g < ρ * P := Policing.abuse_deterred_iff

def detection (ρ₀ n d : ℝ) : ℝ := ρ₀ + (1 - ρ₀) * n * d

theorem detection_mono {ρ₀ d n n' : ℝ} (hρ : ρ₀ ≤ 1) (hd : 0 ≤ d) (hn : n ≤ n') :
    detection ρ₀ n d ≤ detection ρ₀ n' d := by
  unfold detection
  have : 0 ≤ 1 - ρ₀ := by linarith
  nlinarith [mul_nonneg this hd]

theorem notification_deters {g ρ₀ d P : ℝ} (h0 : ρ₀ * P ≤ g) (h : g < detection ρ₀ 1 d * P) :
    ¬ g - ρ₀ * P < 0 ∧ g - detection ρ₀ 1 d * P < 0 :=
  ⟨fun hn => absurd (abuse_deterred_iff.1 hn) (not_lt.2 h0), abuse_deterred_iff.2 h⟩

end Court

section Military

alias command_influence_superior := Courts.insulation_superior

theorem command_court_not_justified {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive)
    {case : W.Being → ℝ} (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ β : ℝ} (hβ : 0 ≤ β) (he₀ : e₀ ≤ 1)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (e₀ + β * (1 - e₀)) * case b ∧
      Courts.mass C R.wrong' b = e₀ * case b)
    (hlt : R.burden < β * (1 - e₀) * R.stake case) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  fun hj => hj.2 l' hf (command_influence_superior R hp hc hβ he₀ h hlt)

theorem civil_court_at_home {e₀ β L Kc Km : ℝ} (hβ : 0 < β) (he₀ : e₀ < 1) (hL : 0 < L) (hK : Kc ≤ Km) :
    e₀ * L + Kc < (e₀ + β * (1 - e₀)) * L + Km := by
  have : 0 < β * (1 - e₀) * L := mul_pos (mul_pos hβ (by linarith)) hL
  nlinarith

theorem harmless_offence_not_justified {l l' : C.Law} (hf : l' ∈ C.feasible) (h : C.ParetoBetter l' l) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' hf (Contract.superior_of_paretoBetter h)

theorem internalized_deters_iff {g h ρ : ℝ} (hρ : 0 < ρ) : g < ρ * (h / ρ) ↔ g < h := by
  rw [mul_div_cancel₀ h hρ.ne']

end Military

section Screening

theorem capability_screen_optimal {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (g h : ι → ℝ) :
    ∑ i ∈ A, (g i - h i) ≤ ∑ i ∈ I.filter (fun i => h i < g i), (g i - h i) := by
  have hs := select_optimal I A hA (fun i => g i - h i)
  have e : I.filter (fun i => 0 < g i - h i) = I.filter (fun i => h i < g i) :=
    Finset.filter_congr fun i _ => sub_pos
  rwa [e] at hs

theorem screen_lt_of_harmful {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (g h : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ A)
    (hh : g i₀ < h i₀) : ∑ i ∈ A, (g i - h i) < ∑ i ∈ I.filter (fun i => 0 < g i - h i), (g i - h i) :=
  select_lt_of_neg I A hA _ hi₀ (by linarith)

theorem screen_lt_of_blocked {ι : Type*} (I A : Finset ι) (hA : A ⊆ I) (g h : ι → ℝ) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hout : i₀ ∉ A) (hh : h i₀ < g i₀) :
    ∑ i ∈ A, (g i - h i) < ∑ i ∈ I.filter (fun i => 0 < g i - h i), (g i - h i) :=
  select_lt_of_missing I A hA _ hi₀ hout (by linarith)

theorem nationality_screen_not_justified (hp : EqualRights.Premise C) {l : C.Law} {r : W.Right} {b b' : W.Being}
    (hb : W.capable b r) (hb' : W.capable b' r) (hy : C.holds l b r) (hn : ¬ C.holds l b' r) : ¬ C.Justified l :=
  fun hj => hn ((EqualRights.equalRights hj hp r b b' hb hb').1 hy)

def solo (p G H : ℝ) : ℝ := (1 - p) * G - p * H

def renewed (p θ G H : ℝ) : ℝ := (1 - p) * ((1 - p) * G + p * θ * G) - p * ((1 - p) * θ * H + p * H)

theorem renewed_sub_solo (p θ G H : ℝ) : renewed p θ G H - solo p G H = p * (1 - p) * (1 - θ) * (H - G) := by
  unfold renewed solo; ring

theorem renewal_pays_iff {p θ G H : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hθ : θ < 1) :
    solo p G H < renewed p θ G H ↔ G < H := by
  have hk : 0 < p * (1 - p) * (1 - θ) := mul_pos (mul_pos hp0 (by linarith)) (by linarith)
  have e := renewed_sub_solo p θ G H
  constructor
  · intro h
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hk.le (sub_nonneg.2 hn)]
  · intro h
    nlinarith [mul_pos hk (sub_pos.2 h)]

theorem freeze_lt_confiscation {q ρ t A : ℝ} (hq : 0 < q) (hA : 0 < A) (h : ρ * t < 1) :
    q * (ρ * t * A) < q * A := by
  have : ρ * t * A < A := by nlinarith
  exact mul_lt_mul_of_pos_left this hq

end Screening

namespace Models

theorem declassifier_model :
    (Checks.TwoOffices.cm 4 (1 / 2) (by norm_num) (by norm_num) false).Superior (true, false) (false, false) :=
  declassifier_superior (Checks.TwoOffices.rem0 4 (1 / 2) (by norm_num) (by norm_num) false false)
    (Checks.TwoOffices.prog_rem0 (by norm_num) false) ((Checks.TwoOffices.worth_rem0_iff false).2 (by norm_num))

open ThreeActors.Courts3 (CD RD RD_progressive RD_rates RD_burden RD_stake court_badMinority σD σD_nonneg)

theorem court_model :
    BadMinority (CD (1 / 8) (by norm_num) Set.univ) ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ ¬ (CD (1 / 8) (by norm_num) Set.univ).Justified 0 := by
  have hp := RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 := RD_burden _ _
  have hs : (RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 := RD_stake _ _
  refine ⟨court_badMinority 3 Courts.luck4 Courts.luck4_pos (Fin 3) Set.univ (σD (1 / 8)) (σD_nonneg (by norm_num)),
    ?_, ?_, ?_⟩
  · refine advocate_superior (p := 1) (r₀ := 1 / 2) (rₐ := 3 / 4) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine command_influence_superior (e₀ := 1 / 4) (β := 1 / 3) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) (by rw [hb, hs]; norm_num)
    rw [(hr b hb').1, (hr b hb').2]; norm_num
  · refine exparte_not_justified (p := 1) (r₀ := 1 / 2) (rₐ := 3 / 4) _ hp hc (by norm_num) (by norm_num)
      (fun b hb' => ?_) (by rw [hb, hs]; norm_num) (Set.mem_univ _)
    rw [(hr b hb').1, (hr b hb').2]; norm_num

theorem screen_model :
    EqualRights.Premise EqualRights.Worlds.NonRivalW.C ∧
      ¬ EqualRights.Worlds.NonRivalW.C.Justified ({0} : Finset EqualRights.Worlds.B) :=
  ⟨EqualRights.Worlds.NonRivalW.premise,
    nationality_screen_not_justified (r := 0) (b := 0) (b' := 1) EqualRights.Worlds.NonRivalW.premise trivial
      trivial (by simp) (by simp)⟩

theorem clean_consistent :
    (1 : ℝ) * (1 / 2) ^ 2 < 1 / 4 + 1 / 8 ∧
      procCost 1 (3 / 4) 1 (1 / 10) 1 < procCost 1 (1 / 2) 1 0 1 ∧
      solo (1 / 3) 1 2 < renewed (1 / 3) (1 / 2) 1 2 ∧
      (1 : ℝ) * ((1 / 2) * 1 * 1) < 1 * 1 ∧
      (1 / 4 : ℝ) * 1 + 0 < (1 / 4 + 1 / 3 * (1 - 1 / 4)) * 1 + 0 := by
  refine ⟨by norm_num, by unfold procCost; norm_num, (renewal_pays_iff (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num), by norm_num, civil_court_at_home (by norm_num) (by norm_num) (by norm_num) le_rfl⟩

theorem needed :
    procCost 1 (1 / 2) 1 0 1 < procCost 1 (1 / 2) 1 (1 / 10) 1 ∧
      renewed (1 / 3) (1 / 2) 1 1 = solo (1 / 3) 1 1 ∧
      (∀ t : ℕ, ¬ (1 : ℝ) * 1 ^ t < 1 / 2) ∧
      (∀ {ι : Type} (I : Finset ι) (v d : ι → ℝ),
        I.filter (fun i => d i < v i + 0) = I.filter (fun i => d i < v i)) := by
  refine ⟨by unfold procCost; norm_num, by unfold renewed solo; norm_num, fun t => by simp; norm_num,
    fun I v d => by simp⟩

end Models

@[deprecated (since := "2026-12-11")] alias select_optimal := Lex.select_optimal
@[deprecated (since := "2026-12-11")] alias select_lt_of_neg := Lex.select_lt_of_neg
@[deprecated (since := "2026-12-11")] alias select_lt_of_missing := Lex.select_lt_of_missing

end Lex.NationalSecurity
