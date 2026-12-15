import Lex.JointWitness

open Finset

namespace Lex.CareInsured

open Worlds Worlds.Tab3 Contract ResidueCivil CareErrors

set_option linter.unusedSimpArgs false

section INClass

variable {W : World} {C : Contract W}

def INClass (C : Contract W) (S : Set C.Law) (B : Set W.Being) (base κ : W.Being → ℝ) (SC : C.Law → ℝ) : Prop :=
  (∀ b ∈ B, 0 < κ b) ∧ ∀ l ∈ S, ∀ s, ∀ b ∈ B, C.welfare l s b = base b - κ b * SC l

theorem inClass_of_inOn {S : Set C.Law} {base κ : W.Being → ℝ} {SC : C.Law → ℝ}
    (h : JointWitness.INOn C S base κ SC) : INClass C S Set.univ base κ SC :=
  ⟨fun b _ => h.1 b, fun l hl s b _ => h.2 l hl s b⟩

theorem inClass_le {S : Set C.Law} {B : Set W.Being} {base κ : W.Being → ℝ} {SC : C.Law → ℝ}
    (h : INClass C S B base κ SC) {lA lB : C.Law} (hA : lA ∈ S) (hB : lB ∈ S) (hle : SC lB ≤ SC lA) (s : C.State)
    {b : W.Being} (hb : b ∈ B) : C.welfare lA s b ≤ C.welfare lB s b := by
  rw [h.2 lA hA s b hb, h.2 lB hB s b hb]
  have := mul_le_mul_of_nonneg_left hle (h.1 b hb).le
  linarith

theorem inClass_lt {S : Set C.Law} {B : Set W.Being} {base κ : W.Being → ℝ} {SC : C.Law → ℝ}
    (h : INClass C S B base κ SC) {lA lB : C.Law} (hA : lA ∈ S) (hB : lB ∈ S) (hlt : SC lB < SC lA) (s : C.State)
    {b : W.Being} (hb : b ∈ B) : C.welfare lA s b < C.welfare lB s b := by
  rw [h.2 lA hA s b hb, h.2 lB hB s b hb]
  have := mul_lt_mul_of_pos_left hlt (h.1 b hb)
  linarith

theorem inClass_tie {S : Set C.Law} {base κ : W.Being → ℝ} {SC : C.Law → ℝ}
    (h : INClass C S Set.univ base κ SC) {lA lB : C.Law} (hA : lA ∈ S) (hB : lB ∈ S) (he : SC lA = SC lB) :
    ¬ C.Superior lA lB ∧ ¬ C.Superior lB lA :=
  BenchmarkGaps.samePath_tie fun s b => by
    rw [h.2 lA hA s b trivial, h.2 lB hB s b trivial, he]

theorem inClass_superior {S : Set C.Law} {base κ : W.Being → ℝ} {SC : C.Law → ℝ}
    (h : INClass C S Set.univ base κ SC) {lA lB : C.Law} (hA : lA ∈ S) (hB : lB ∈ S) (hlt : SC lB < SC lA)
    (hf : lB ∈ C.feasible) (s0 : C.State) (b0 : W.Being) : C.Superior lB lA ∧ ¬ C.Justified lA := by
  have hs : C.Superior lB lA := superior_of_paretoBetter
    ⟨fun s b => inClass_le h hA hB hlt.le s trivial, s0, b0, inClass_lt h hA hB hlt s0 trivial⟩
  exact ⟨hs, not_justified_of_superior hf hs⟩

end INClass

section Graded

noncomputable def socialVI (av ai L fv fi : ℝ) : ℝ := -(av * fv - fv ^ 2 / 2) - (ai * fi - fi ^ 2 / 2) + L * (fv + fi)

theorem socialVI_excess (av ai L fv fi : ℝ) :
    socialVI av ai L fv fi - socialVI av ai L (av - L) (ai - L) = ((fv - (av - L)) ^ 2 + (fi - (ai - L)) ^ 2) / 2 := by
  unfold socialVI; ring

theorem socialVI_min (av ai L fv fi : ℝ) : socialVI av ai L (av - L) (ai - L) ≤ socialVI av ai L fv fi := by
  have := socialVI_excess av ai L fv fi
  nlinarith [sq_nonneg (fv - (av - L)), sq_nonneg (fi - (ai - L))]

theorem victim_br_fault (av πv L g : ℝ) :
    priv av πv (fun f => L * f) (av - πv * L) ≤ priv av πv (fun f => L * f) g := by
  have e : (fun f : ℝ => L * f) = fun f => L * f + 0 := by funext f; ring
  rw [e]; exact br_linear av πv L 0 g

theorem victim_br_share (av πv L α fi K g : ℝ) :
    priv av πv (fun f => α * (L * (f + fi) + K)) (av - πv * (α * L)) ≤
      priv av πv (fun f => α * (L * (f + fi) + K)) g := by
  have e : (fun f => α * (L * (f + fi) + K)) = fun f => (α * L) * f + α * (L * fi + K) := by funext f; ring
  rw [e]; exact br_linear av πv (α * L) _ g

theorem injurer_br_fault (ai πi L K g : ℝ) :
    priv ai πi (fun f => L * f + K) (ai - πi * L) ≤ priv ai πi (fun f => L * f + K) g :=
  br_linear ai πi L K g

theorem injurer_br_share (ai πi L α fv K g : ℝ) :
    priv ai πi (fun f => (1 - α) * (L * (fv + f) + K)) (ai - πi * ((1 - α) * L)) ≤
      priv ai πi (fun f => (1 - α) * (L * (fv + f) + K)) g := by
  have e : (fun f => (1 - α) * (L * (fv + f) + K)) = fun f => ((1 - α) * L) * f + (1 - α) * (L * fv + K) := by
    funext f; ring
  rw [e]; exact br_linear ai πi ((1 - α) * L) _ g

theorem fault_beats_share {av ai L πv πi α : ℝ} (hL : 0 < L) (hv0 : 0 < πv) (hv1 : πv ≤ 1) (hi0 : 0 < πi)
    (hi1 : πi ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    socialVI av ai L (av - πv * L) (ai - πi * L) <
      socialVI av ai L (av - πv * (α * L)) (ai - πi * ((1 - α) * L)) := by
  have e1 := socialVI_excess av ai L (av - πv * L) (ai - πi * L)
  have e2 := socialVI_excess av ai L (av - πv * (α * L)) (ai - πi * ((1 - α) * L))
  have k1 : (av - πv * (α * L) - (av - L)) ^ 2 - (av - πv * L - (av - L)) ^ 2 =
      L ^ 2 * (πv * (1 - α) * (2 - πv - πv * α)) := by ring
  have k2 : (ai - πi * ((1 - α) * L) - (ai - L)) ^ 2 - (ai - πi * L - (ai - L)) ^ 2 =
      L ^ 2 * (πi * α * (2 - πi - πi * (1 - α))) := by ring
  have hL2 : 0 < L ^ 2 := by positivity
  have p1 : 0 ≤ πv * (1 - α) * (2 - πv - πv * α) :=
    mul_nonneg (mul_nonneg hv0.le (by linarith)) (by nlinarith)
  have p2 : 0 ≤ πi * α * (2 - πi - πi * (1 - α)) :=
    mul_nonneg (mul_nonneg hi0.le hα0) (by nlinarith)
  have hsum : 0 < πv * (1 - α) * (2 - πv - πv * α) + πi * α * (2 - πi - πi * (1 - α)) := by
    rcases lt_or_eq_of_le hα1 with h | h
    · have : 0 < πv * (1 - α) * (2 - πv - πv * α) :=
        mul_pos (mul_pos hv0 (by linarith)) (by nlinarith)
      linarith
    · subst h
      have : 0 < πi * 1 * (2 - πi - πi * (1 - 1)) := by
        have : (2 : ℝ) - πi - πi * (1 - 1) = 2 - πi := by ring
        rw [this]; exact mul_pos (by linarith) (by linarith)
      linarith
  nlinarith [mul_pos hL2 hsum]

theorem insured_fault_superior {W : World} {C : Contract W} {S : Set C.Law} {base κ : W.Being → ℝ}
    {SC : C.Law → ℝ} (h : INClass C S Set.univ base κ SC) {lF lA : C.Law} (hF : lF ∈ S) (hA : lA ∈ S)
    {av ai L πv πi α : ℝ} (hSF : SC lF = socialVI av ai L (av - πv * L) (ai - πi * L))
    (hSA : SC lA = socialVI av ai L (av - πv * (α * L)) (ai - πi * ((1 - α) * L))) (hL : 0 < L) (hv0 : 0 < πv)
    (hv1 : πv ≤ 1) (hi0 : 0 < πi) (hi1 : πi ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf : lF ∈ C.feasible)
    (s0 : C.State) (b0 : W.Being) : C.Superior lF lA ∧ ¬ C.Justified lA :=
  inClass_superior h hA hF (by rw [hSF, hSA]; exact fault_beats_share hL hv0 hv1 hi0 hi1 hα0 hα1) hf s0 b0

theorem fault_efficient_rated (av ai L : ℝ) :
    socialVI av ai L (av - 1 * L) (ai - 1 * L) = socialVI av ai L (av - L) (ai - L) := by
  simp only [one_mul]

end Graded

section Binary

variable {X : Type*}

theorem insured_victim_iff {ε h k θ πv : ℝ} {q : X → Bool → ℝ} {xs : X} :
    VictimOK (bd k) (bA ε h q) (πv * θ) xs true ↔ k ≤ πv * θ * ((1 - ε) * (q xs false * h)) :=
  bin_victim_iff

theorem insured_least_share {ε h k θ πv : ℝ} {q : X → Bool → ℝ} {xs : X} (hP : 0 < (1 - ε) * (q xs false * h))
    (hv : 0 < πv) :
    VictimOK (bd k) (bA ε h q) (πv * θ) xs true ↔ k / ((1 - ε) * (q xs false * h)) / πv ≤ θ := by
  rw [bin_least_share hP, div_le_iff₀ hv, mul_comm θ πv]

theorem hand_share_loses_insured :
    VictimOK (bd 1) (bA 0 2 (fun (_ : Unit) r => if r then 0 else 1)) (1 / 2) () true ∧
      ¬ VictimOK (bd 1) (bA 0 2 (fun (_ : Unit) r => if r then 0 else 1)) (1 / 2 * (1 / 2)) () true := by
  constructor
  · rw [bin_victim_iff]; norm_num
  · rw [bin_victim_iff]; norm_num

end Binary

namespace Regime

noncomputable def w (iF iE big small : ℝ) : Bool × Bool → Fin 3 → Fin 3 → ℝ
  | (x, y), s, b =>
    if b = 0 then (if x then iF else iE)
    else if s = 2 then 0
    else if y then (if (s = 0 ∧ b = 1) ∨ (s = 1 ∧ b = 2) then -big else -small)
    else -((big + small) / 2)

section

variable {iF iE big small : ℝ}

theorem w_nonpos (hF : iF ≤ 0) (hE : iE ≤ 0) (hs : 0 ≤ small) (hb : small ≤ big) (l : Bool × Bool) (s b : Fin 3) :
    w iF iE big small l s b ≤ 0 := by
  obtain ⟨x, y⟩ := l
  simp only [w]
  split_ifs <;> linarith

noncomputable abbrev M (iF iE big small : ℝ) (hF : iF ≤ 0) (hE : iE ≤ 0) (hs : 0 ≤ small) (hb : small ≤ big) :
    Contract (Worlds.humans 3) :=
  mk3 (Bool × Bool) (w iF iE big small) (w_nonpos hF hE hs hb)

variable {hF : iF ≤ 0} {hE : iE ≤ 0} {hs : 0 ≤ small} {hb : small ≤ big}

theorem wel (l : Bool × Bool) (s b : Fin 3) : (M iF iE big small hF hE hs hb).welfare l s b = w iF iE big small l s b :=
  welfare_mk3 l s b

theorem inClass (SCF SCE base κ : ℝ) (hκ : 0 < κ) (hF' : iF = base - κ * SCF) (hE' : iE = base - κ * SCE) :
    INClass (M iF iE big small hF hE hs hb) Set.univ {0} (fun _ => base) (fun _ => κ)
      (fun l => if l.1 then SCF else SCE) := by
  refine ⟨fun _ _ => hκ, fun l _ s b hb0 => ?_⟩
  rw [Set.mem_singleton_iff] at hb0
  subst hb0
  obtain ⟨x, y⟩ := l
  rw [wel]
  cases x <;> simp [w, hF', hE']

theorem insured_step (hlt : iE < iF) (y : Bool) :
    (M iF iE big small hF hE hs hb).Superior (true, y) (false, y) :=
  superior_of_paretoBetter ⟨fun s b => by
      rw [wel, wel]; simp only [w]; split_ifs <;> linarith,
    0, 0, by rw [wel, wel]; simp [w, hlt]⟩

theorem uninsured_step (hlt : small < big) (x : Bool) :
    (M iF iE big small hF hE hs hb).Superior (x, false) (x, true) ∧
      ¬ (M iF iE big small hF hE hs hb).Justified (x, true) := by
  refine transfer_superior (C := M iF iE big small hF hE hs hb) {1, 2}
    (fun s => if s = 1 then 2 else 1) (fun s => if s = 1 then 1 else 2)
    (fun s => if s = 2 then 0 else (big - small) / 2)
    (fun s => by split_ifs <;> simp) (fun s => by split_ifs <;> simp) (fun s => by split_ifs <;> decide)
    (fun s => by simp [chance_mk3]) (fun s => ?_) (fun s => ?_) (fun s b h1 h2 => ?_) (fun s => ?_) (fun s => ?_)
    (s0 := 0) (by show (0 : ℝ) < if (0 : Fin 3) = 2 then 0 else (big - small) / 2; rw [if_neg (by decide)]; linarith) (by rw [wel, wel]; simp [w]; linarith) (Set.mem_univ _)
  · rw [wel, wel]; fin_cases s <;> simp [w] <;> ring
  · rw [wel, wel]; fin_cases s <;> simp [w] <;> ring
  · rw [wel, wel]
    fin_cases s <;> fin_cases b <;> simp_all [w]
  · split_ifs <;> linarith
  · rw [wel, wel]; fin_cases s <;> simp [w] <;> linarith

theorem split_superior (hI : iE < iF) (hU : small < big) :
    (M iF iE big small hF hE hs hb).Superior (true, false) (true, true) ∧
      (M iF iE big small hF hE hs hb).Superior (true, false) (false, false) ∧
      (M iF iE big small hF hE hs hb).Superior (true, false) (false, true) := by
  have h1 := (uninsured_step (hF := hF) (hE := hE) (hs := hs) (hb := hb) (iF := iF) (iE := iE) hU true).1
  have h2 := insured_step (hF := hF) (hE := hE) (hs := hs) (hb := hb) (big := big) (small := small) hI false
  have h3 := insured_step (hF := hF) (hE := hE) (hs := hs) (hb := hb) (big := big) (small := small) hI true
  exact ⟨h1, h2, superior_trans h1 h3⟩

theorem split_justified (hI : iE < iF) (hU : small < big) :
    (M iF iE big small hF hE hs hb).Justified (true, false) ∧
      ¬ (M iF iE big small hF hE hs hb).Justified (true, true) ∧
      ¬ (M iF iE big small hF hE hs hb).Justified (false, false) ∧
      ¬ (M iF iE big small hF hE hs hb).Justified (false, true) := by
  obtain ⟨h1, h2, h3⟩ := split_superior (hF := hF) (hE := hE) (hs := hs) (hb := hb) hI hU
  have hf : (true, false) ∈ (M iF iE big small hF hE hs hb).feasible := Set.mem_univ _
  refine ⟨⟨hf, fun l _ hl => ?_⟩, not_justified_of_superior hf h1, not_justified_of_superior hf h2,
    not_justified_of_superior hf h3⟩
  obtain ⟨x, y⟩ := l
  cases x <;> cases y
  · exact superior_asymm h2 hl
  · exact superior_asymm h3 hl
  · exact superior_irrefl _ hl
  · exact superior_asymm h1 hl

end

end Regime

namespace Ships

noncomputable def scF : ℝ := social 2 1 (2 - 1 / 2 * 1) (2 - 1 / 2 * 1)
noncomputable def scE : ℝ := social 2 1 (2 - 1 / 2 * (1 / 2 * 1)) (2 - 1 / 2 * ((1 - 1 / 2) * 1))

theorem scF_lt : scF < scE := fault_beats_equal (a := 2) (L := 1) (π := 1 / 2) one_pos (by norm_num) (by norm_num)

theorem scF_eq : scF = -3 / 4 := by norm_num [scF, social]
theorem scE_eq : scE = -7 / 16 := by norm_num [scE, social]

noncomputable def iF : ℝ := -1 - 1 / 2 * scF
noncomputable def iE : ℝ := -1 - 1 / 2 * scE

theorem iF_nonpos : iF ≤ 0 := by rw [iF, scF_eq]; norm_num
theorem iE_nonpos : iE ≤ 0 := by rw [iE, scE_eq]; norm_num
theorem iE_lt : iE < iF := by unfold iF iE; linarith [scF_lt]

noncomputable abbrev C : Contract (Worlds.humans 3) :=
  Regime.M iF iE (9 / 5) (1 / 5) iF_nonpos iE_nonpos (by norm_num) (by norm_num)

theorem in_class : INClass C Set.univ {0} (fun _ => -1) (fun _ => 1 / 2) (fun l => if l.1 then scF else scE) :=
  Regime.inClass scF scE (-1) (1 / 2) (by norm_num) rfl rfl

theorem regime_justified : C.Justified (true, false) ∧ ¬ C.Justified (true, true) ∧ ¬ C.Justified (false, false) ∧
    ¬ C.Justified (false, true) :=
  Regime.split_justified iE_lt (by norm_num)

theorem g3 : BadMinority C :=
  badMinority_mk3 (hw := Regime.w_nonpos iF_nonpos iE_nonpos (by norm_num) (by norm_num))

end Ships

namespace Torts

noncomputable def scF : ℝ := socialVI 2 2 1 (2 - 1 / 2 * 1) (2 - 1 / 2 * 1)
noncomputable def scH : ℝ := socialVI 2 2 1 (2 - 1 / 2 * (1 / 2 * 1)) (2 - 1 / 2 * ((1 - 1 / 2) * 1))

theorem scF_lt : scF < scH :=
  fault_beats_share (av := 2) (ai := 2) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem scF_eq : scF = -3 / 4 := by norm_num [scF, socialVI]
theorem scH_eq : scH = -7 / 16 := by norm_num [scH, socialVI]

noncomputable def iF : ℝ := -1 - 1 / 2 * scF
noncomputable def iH : ℝ := -1 - 1 / 2 * scH

theorem iF_nonpos : iF ≤ 0 := by rw [iF, scF_eq]; norm_num
theorem iH_nonpos : iH ≤ 0 := by rw [iH, scH_eq]; norm_num
theorem iH_lt : iH < iF := by unfold iF iH; linarith [scF_lt]

noncomputable abbrev C : Contract (Worlds.humans 3) :=
  Regime.M iF iH (3 / 2) (1 / 2) iF_nonpos iH_nonpos (by norm_num) (by norm_num)

theorem in_class : INClass C Set.univ {0} (fun _ => -1) (fun _ => 1 / 2) (fun l => if l.1 then scF else scH) :=
  Regime.inClass scF scH (-1) (1 / 2) (by norm_num) rfl rfl

theorem regime_justified : C.Justified (true, false) ∧ ¬ C.Justified (true, true) ∧ ¬ C.Justified (false, false) ∧
    ¬ C.Justified (false, true) :=
  Regime.split_justified iH_lt (by norm_num)

theorem g3 : BadMinority C :=
  badMinority_mk3 (hw := Regime.w_nonpos iF_nonpos iH_nonpos (by norm_num) (by norm_num))

end Torts

end Lex.CareInsured
