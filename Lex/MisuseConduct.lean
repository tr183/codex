import Lex.APGRows
import Lex.Catastrophe
import Lex.LongRun
import Lex.Bottlenecks

open Finset Filter Topology

namespace Lex
namespace MisuseConduct

open Classical HybridRisk APBridge APBridgeII APCommonFactor APGRows

section General

variable {W : World} {C : Contract W}

theorem superiorG_iff_core (cap : W.Being → Prop) (h : ∀ l, CO C cap l) (l l' : C.Law) :
    SuperiorFL C cap (kG C) l l' ↔ C.Superior l l' :=
  superiorG_iff_of_co cap Iff.rfl (h l) (h l')

theorem justifiedG_iff_core (cap : W.Being → Prop) (h : ∀ l, CO C cap l) (l : C.Law) :
    JustifiedF C cap (kG C) l ↔ C.Justified l :=
  justifiedG_iff_of_co cap Iff.rfl (h l) (fun l' _ => h l')

end General

namespace Catastrophe

open Lex.Catastrophe Lex.Catastrophe.Models
open Lex.Concentration.Models (prob pw gridA gridA_ne gridA_01)
open Contract (superior_irrefl)

theorem co_cat {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {F : Set ℝ} {G H : ℝ → ℝ} {hG : ∀ l, G l ≤ 1} {hH : ∀ l, 0 ≤ H l} {p : ℝ} {hp : 0 < p ∧ p < 1}
    {aft : Fin 2 × Fin 2 → ℕ → Bool} (haft : ∀ s s' : Fin 2 × Fin 2, s.1 = s'.1 → ∀ n, aft s n = aft s' n)
    (cap : (world ι g hfin).Being → Prop) (l : (contract ι g hfin F G H hG hH p hp aft).Law) :
    CO (contract ι g hfin F G H hG hH p hp aft) cap l := by
  intro b _ s s' h
  have h1 : s.1 = s'.1 := (h (default, s.1)).1 rfl
  show (if aft s (g b.1) then G l - H l else G l) = (if aft s' (g b.1) then G l - H l else G l)
  rw [haft s s' h1]

def aftRm (s : Fin 2 × Fin 2) (_ : ℕ) : Bool := decide (s.1 = 1)

def aftIm (s : Fin 2 × Fin 2) (n : ℕ) : Bool := decide (s.1 = 1) || decide (1 ≤ n)

theorem aftRm_fst (s s' : Fin 2 × Fin 2) (h : s.1 = s'.1) (n : ℕ) : aftRm s n = aftRm s' n := by
  simp [aftRm, h]

theorem aftIm_fst (s s' : Fin 2 × Fin 2) (h : s.1 = s'.1) (n : ℕ) : aftIm s n = aftIm s' n := by
  simp [aftIm, h]

theorem huniRm (n : ℕ) :
    ∑ s ∈ Finset.univ.filter (fun s => aftRm s n), prob (1 / 2) s = (fun _ => 1 / 2) n := by
  rw [Finset.sum_filter]
  simp [aftRm, Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  norm_num

theorem huniIm (n : ℕ) : ∑ s ∈ Finset.univ.filter (fun s => aftIm s n), prob (1 / 2) s = qI (1 / 2) n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => simp [aftIm, qI, Fintype.sum_prod_type, Fin.sum_univ_two, prob]; norm_num
  | succ k => simp [aftIm, qI, Fintype.sum_prod_type, Fin.sum_univ_two, prob]; norm_num

noncomputable abbrev CRm := contract ℕ id finN (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aftRm

noncomputable abbrev ZRm := hazard ℕ id finN (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2) half_mem aftRm
  (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniRm

noncomputable abbrev KRm := catLaws ℕ id finN gridA gridA_ne gridA_01 gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftRm (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniRm

theorem reversible_model_misuse :
    Reversible ZRm (1 / 2) ∧ (¬ ∃ p, Accumulates ZRm p) ∧ NonShrinking CRm ∧ Contract.Continues CRm ∧ Worse KRm ∧
    (∀ T, KRm.capAt T = 1 / 2) ∧ CRm.Justified (1 / 2 : ℝ) ∧ CRm.Justified (1 / 4 : ℝ) := by
  have hN : NonShrinking CRm := nonShrinking_endless _ _ _ _ _ _ _ _
  have hJ := justified_half_quarter ℕ id finN aftRm (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩) huniRm
    (fun _ => rfl) (fun T => ⟨0, Nat.zero_le T⟩)
  refine ⟨fun _ => rfl, ?_, hN, hN.continues, ⟨fun x _ => harmM_nonneg x, strictA⟩, fun T => ?_, hJ.1, hJ.2⟩
  · rintro ⟨p, hA⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show 1 - p < 1 by linarith [hA.p_pos])
    have h1 := hA.bound n
    have h2 := pow_le_pow_of_le_one (show 0 ≤ 1 - p by linarith [hA.p_le]) (show 1 - p ≤ 1 by linarith [hA.p_pos])
      (show n ≤ n + 1 by omega)
    have h3 : ZRm.q n = 1 / 2 := rfl
    rw [h3] at h1
    linarith
  · rw [KRm.capAt_reversible (fun _ => rfl) hN.present T]
    exact highA

theorem co_CRm (cap : (world ℕ id finN).Being → Prop) (l : CRm.Law) : CO CRm cap l := co_cat aftRm_fst cap l

theorem reversible_model_misuse_G (cap : (world ℕ id finN).Being → Prop) :
    JustifiedF CRm cap (kG CRm) (1 / 2 : ℝ) ∧ JustifiedF CRm cap (kG CRm) (1 / 4 : ℝ) ∧
      ¬ SuperiorFL CRm cap (kG CRm) (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      (∀ l l' : ℝ, SuperiorFL CRm cap (kG CRm) l l' ↔ CRm.Superior l l') := by
  have hJ := reversible_model_misuse
  have e := justifiedG_iff_core cap (co_CRm cap)
  refine ⟨(e _).2 hJ.2.2.2.2.2.2.1, (e _).2 hJ.2.2.2.2.2.2.2, fun hs => ?_, superiorG_iff_core cap (co_CRm cap)⟩
  exact hJ.2.2.2.2.2.2.2.2 (1 / 2 : ℝ) (show (1 / 2 : ℝ) ∈ (gridA : Set ℝ) by simp [gridA])
    ((superiorG_iff_core cap (co_CRm cap) _ _).1 hs)

noncomputable abbrev C0m := contract Unit (fun _ => 0) finU (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftIm

noncomputable abbrev Z0m := hazard Unit (fun _ => 0) finU (gridA : Set ℝ) gainM harmM gainM_le harmM_nonneg (1 / 2)
  half_mem aftIm (qI (1 / 2)) qI_mem huniIm

noncomputable abbrev K0m := catLaws Unit (fun _ => 0) finU gridA gridA_ne gridA_01 gainM harmM gainM_le harmM_nonneg
  (1 / 2) half_mem aftIm (qI (1 / 2)) qI_mem huniIm

theorem oneGen_model_misuse :
    Accumulates Z0m (1 / 2) ∧ Worse K0m ∧ ¬ Contract.Continues C0m ∧ C0m.Justified (1 / 2 : ℝ) ∧
      C0m.Justified (1 / 4 : ℝ) := by
  have hJ := justified_half_quarter Unit (fun _ => 0) finU aftIm (qI (1 / 2)) qI_mem huniIm
    (fun _ => by simp [qI]) (fun T => ⟨(), Nat.zero_le T⟩)
  refine ⟨accumulates_qI Z0m rfl, ⟨fun x _ => harmM_nonneg x, strictA⟩, fun hC => ?_, hJ.1, hJ.2⟩
  obtain ⟨T, hT⟩ := (hC.eventually_ge_atTop 3).exists
  have h1 : ∑ b ∈ (world Unit (fun _ => 0) finU).upto T, C0m.chance b =
      (((world Unit (fun _ => 0) finU).upto T).card : ℝ) := by simp
  have h2 : ((world Unit (fun _ => 0) finU).upto T).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have h3 : (((world Unit (fun _ => 0) finU).upto T).card : ℝ) ≤ 2 := by exact_mod_cast h2
  linarith

theorem co_C0m (cap : (world Unit (fun _ => 0) finU).Being → Prop) (l : C0m.Law) : CO C0m cap l := co_cat aftIm_fst cap l

theorem oneGen_model_misuse_G (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    JustifiedF C0m cap (kG C0m) (1 / 2 : ℝ) ∧ JustifiedF C0m cap (kG C0m) (1 / 4 : ℝ) ∧
      ¬ SuperiorFL C0m cap (kG C0m) (1 / 2 : ℝ) (1 / 4 : ℝ) ∧
      (∀ l l' : ℝ, SuperiorFL C0m cap (kG C0m) l l' ↔ C0m.Superior l l') := by
  have hJ := oneGen_model_misuse
  have e := justifiedG_iff_core cap (co_C0m cap)
  refine ⟨(e _).2 hJ.2.2.2.1, (e _).2 hJ.2.2.2.2, fun hs => ?_, superiorG_iff_core cap (co_C0m cap)⟩
  exact hJ.2.2.2.2.2 (1 / 2 : ℝ) (show (1 / 2 : ℝ) ∈ (gridA : Set ℝ) by simp [gridA])
    ((superiorG_iff_core cap (co_C0m cap) _ _).1 hs)

end Catastrophe

namespace LongRun

open Lex.LongRun Lex.LongRun.Models
open Lex.Catastrophe (Hazard Accumulates Irreversible genW)
open Contract (not_superior_of_lt Continues)

theorem co_long {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {w0 : ℝ} {hw0 : w0 ≤ 1} {aft : Fin 2 × Fin 2 → ℕ → Bool}
    (haft : ∀ s s' : Fin 2 × Fin 2, s.1 = s'.1 → ∀ n, aft s n = aft s' n)
    (cap : (world ι g hfin).Being → Prop) (l : (contract ι g hfin w0 hw0 aft).Law) : CO (contract ι g hfin w0 hw0 aft) cap l := by
  intro b _ s s' h
  have h1 : s.1 = s'.1 := (h (default, s.1)).1 rfl
  show wel w0 aft l s (g b.1) = wel w0 aft l s' (g b.1)
  unfold wel
  rw [haft s s' h1]

def aftDm (s : Fin 2 × Fin 2) (_ : ℕ) : Bool := decide (s.1 = 1)

def aftRm (s : Fin 2 × Fin 2) (n : ℕ) : Bool := decide (s.1 = 1) || decide (1 ≤ n)

theorem aftDm_fst (s s' : Fin 2 × Fin 2) (h : s.1 = s'.1) (n : ℕ) : aftDm s n = aftDm s' n := by
  simp [aftDm, h]

theorem aftRm_fst (s s' : Fin 2 × Fin 2) (h : s.1 = s'.1) (n : ℕ) : aftRm s n = aftRm s' n := by
  simp [aftRm, h]

theorem huniDm (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftDm s n), (1 / 4 : ℝ) = 1 / 2 := by
  rw [Finset.sum_filter]
  norm_num [aftDm, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem huniRm (n : ℕ) : ∑ _s ∈ Finset.univ.filter (fun s => aftRm s n), (1 / 4 : ℝ) = qR n := by
  rw [Finset.sum_filter]
  cases n with
  | zero => norm_num [aftRm, qR, Fintype.sum_prod_type, Fin.sum_univ_two]
  | succ k => norm_num [aftRm, qR, Fintype.sum_prod_type, Fin.sum_univ_two]

noncomputable abbrev CDm := contract ℕ id finN 0 (by norm_num) aftDm

noncomputable abbrev ZDm := hazard ℕ id finN 0 (by norm_num) aftDm (fun _ => 1 / 2)
  (fun _ => ⟨by norm_num, by norm_num⟩) huniDm

noncomputable abbrev IDm := inst ℕ id finN 0 (by norm_num) aftDm

theorem dying_model_misuse (t : ℝ) :
    ¬ Recurs ZDm ∧ Continues CDm ∧ (∀ᶠ T in atTop, CDm.value T id false < CDm.value T id true) ∧
      ¬ CDm.Superior false true ∧ ¬ CDm.Superior true false ∧ CDm.Justified false ∧ CDm.Justified true ∧
      Contract.Cascade CDm IDm t = {true} := by
  have hV : Leaky ZDm true 1 0 := fun _ _ => rfl
  have hP : Sure CDm false (1 / 4) := fun _ _ => rfl
  have hQ : ∀ n, ZDm.q n ≤ 1 / 2 := fun _ => le_rfl
  have hQm : (1 / 2 : ℝ) * (1 - 0) < 1 - 1 / 4 := by norm_num
  have hpos : ∃ s b, ZDm.after s b = true := ⟨(1, 0), (0, 0), rfl⟩
  have hboth := both_justified ZDm hV hP (Set.mem_univ _) (Set.mem_univ _) (only_two _ _ _ _ _ _)
    (by norm_num) (by norm_num) hQ hQm hpos
  have hprot : Contract.VeiledProtects CDm true := by
    intro l' _
    cases l'
    · exact fun hs => (Contract.not_vSuperior_of_id (fun _ _ => by simp only []; ring)
        (verification_util_better ZDm hV hP (by norm_num) hQ hQm) hs).elim
    · exact fun hs => (Contract.vSuperior_irrefl _ hs).elim
  have hout : false ∉ Contract.Cascade CDm IDm t :=
    prohibition_out_of_cascade ZDm IDm t hV hP (by norm_num) hQ hQm (b := (0, 0)) (x := ()) (by simp) rfl
      (Set.mem_univ _) ⟨true, Contract.mem_cascadeSuffering hboth.2 (Or.inl hprot), fun _ _ h => absurd (Or.inl rfl) h⟩
  refine ⟨fun hR => ?_, continues_endless 0 (by norm_num) aftDm,
    verification_util_better ZDm hV hP (by norm_num) hQ hQm,
    prohibition_not_superior ZDm hV hP (by norm_num) hQ hQm,
    verification_not_superior ZDm hV hP (by norm_num) hpos, hboth.1, hboth.2,
    cascade_eq_other IDm t Set.finite_univ ⟨false, trivial⟩ (only_two _ _ _ _ _ _) hout⟩
  have h2 : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := tendsto_const_nhds
  have := tendsto_nhds_unique hR h2
  norm_num at this

theorem dying_model_misuse_G (cap : (world ℕ id finN).Being → Prop) :
    ¬ SuperiorFL CDm cap (kG CDm) false true ∧ ¬ SuperiorFL CDm cap (kG CDm) true false ∧
      JustifiedF CDm cap (kG CDm) false ∧ JustifiedF CDm cap (kG CDm) true := by
  have h := dying_model_misuse 0
  have hco : ∀ l, CO CDm cap l := co_long aftDm_fst cap
  exact ⟨fun hs => h.2.2.2.1 ((superiorG_iff_core cap hco _ _).1 hs),
    fun hs => h.2.2.2.2.1 ((superiorG_iff_core cap hco _ _).1 hs),
    (justifiedG_iff_core cap hco _).2 h.2.2.2.2.2.1, (justifiedG_iff_core cap hco _).2 h.2.2.2.2.2.2.1⟩

noncomputable abbrev C1m := contract Unit (fun _ => 0) Models.finU 0 (by norm_num) aftRm

noncomputable abbrev Z1m := hazard Unit (fun _ => 0) Models.finU 0 (by norm_num) aftRm qR qR_mem huniRm

theorem oneGen_model_misuse : Recurs Z1m ∧ ¬ Continues C1m ∧ C1m.Justified true ∧ C1m.Justified false := by
  have hV : Leaky Z1m true 1 0 := fun _ _ => rfl
  have hP : Sure C1m false (1 / 4) := fun _ _ => rfl
  have hgen : ∀ n, 0 < genW C1m n → Z1m.q n ≤ 1 / 2 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; show qR 0 ≤ 1 / 2; norm_num [qR]
    · exfalso
      have : genW C1m n = 0 := Finset.sum_eq_zero fun b hb =>
        absurd (Finset.mem_filter.1 hb).2 (by show ¬ (0 = n); omega)
      linarith
  have hpos : ∃ s b, Z1m.after s b = true := ⟨(1, 0), ((), 0), rfl⟩
  refine ⟨qR_tendsto, fun hC => ?_, ⟨Set.mem_univ _, fun l _ hs => ?_⟩, ⟨Set.mem_univ _, fun l _ hs => ?_⟩⟩
  · obtain ⟨T, hT⟩ := (hC.eventually_ge_atTop 3).exists
    have h1 : ∑ b ∈ (world Unit (fun _ => 0) Models.finU).upto T, C1m.chance b =
        (((world Unit (fun _ => 0) Models.finU).upto T).card : ℝ) := by simp
    have h2 : ((world Unit (fun _ => 0) Models.finU).upto T).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
    have h3 : (((world Unit (fun _ => 0) Models.finU).upto T).card : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith
  · have hu := verification_util_better' Z1m hV hP (by norm_num) hgen (by norm_num)
    cases l
    · exact not_superior_of_lt chooser_id hu hs
    · exact Contract.superior_irrefl _ hs
  · cases l
    · exact Contract.superior_irrefl _ hs
    · exact verification_not_superior Z1m hV hP (by norm_num) hpos hs

theorem oneGen_model_misuse_G (cap : (world Unit (fun _ => 0) Models.finU).Being → Prop) :
    JustifiedF C1m cap (kG C1m) true ∧ JustifiedF C1m cap (kG C1m) false := by
  have h := oneGen_model_misuse
  have hco : ∀ l, CO C1m cap l := co_long aftRm_fst cap
  exact ⟨(justifiedG_iff_core cap hco _).2 h.2.2.1, (justifiedG_iff_core cap hco _).2 h.2.2.2⟩

end LongRun

namespace Bottlenecks

open Lex.Bottlenecks Lex.Bottlenecks.Models

theorem co_bott {ι : Type} [Inhabited ι] [DecidableEq ι] {g : ι → ℕ} {hfin : ∀ T, {i | g i ≤ T}.Finite}
    {L : Type} {p : ℝ} {hp : 0 < p ∧ p < 1} {w : L → Fin 2 × Fin 2 → ℕ → ℝ} {hw : ∀ l s n, w l s n ≤ 1}
    (hfst : ∀ l (s s' : Fin 2 × Fin 2), s.1 = s'.1 → ∀ n, w l s n = w l s' n)
    (cap : (world ι g hfin).Being → Prop) (l : (contract ι g hfin L p hp w hw).Law) : CO (contract ι g hfin L p hp w hw) cap l := by
  intro b _ s s' h
  have h1 : s.1 = s'.1 := (h (default, s.1)).1 rfl
  exact hfst l s s' h1 _

noncomputable def wAm (c : ℝ) (l : Bool) (s : Fin 2 × Fin 2) (_ : ℕ) : ℝ :=
  if l then (if s.1 = 1 then 0 else 1) else 1 - c

theorem wAm_le {c : ℝ} (hc : 0 ≤ c) (l : Bool) (s : Fin 2 × Fin 2) (n : ℕ) : wAm c l s n ≤ 1 := by
  unfold wAm; split_ifs <;> linarith

theorem wAm_fst (c : ℝ) (l : Bool) (s s' : Fin 2 × Fin 2) (h : s.1 = s'.1) (n : ℕ) : wAm c l s n = wAm c l s' n := by
  simp [wAm, h]

theorem chance_bad1 : ∑ s ∈ Finset.univ.filter (fun s : Fin 2 × Fin 2 => s.1 = 1), prob (1 / 2) s = 1 / 2 := by
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, prob]
  norm_num

noncomputable abbrev CAm (c : ℝ) (hc : 0 ≤ c) :=
  contract Unit (fun _ => 0) finU Bool (1 / 2) half_mem (wAm c) (wAm_le hc)

noncomputable abbrev EAm (c : ℝ) (hc : 0 ≤ c) : Concentration.Exposure (CAm c hc) :=
  expo (fun s => s.1 = 1) (1 / 2) chance_bad1

theorem gives_Am (c : ℝ) (hc : 0 ≤ c) : (EAm c hc).Gives true 1 (1 - 1) :=
  gives_of _ (fun s _ hs => by
      have h : s.1 = 1 := hs
      show wAm c true s 0 = 1 - 1
      simp [wAm, h])
    (fun s _ hs => by
      have h : ¬ s.1 = 1 := hs
      show wAm c true s 0 = 1
      simp [wAm, h])

theorem control_Am (c : ℝ) (hc : 0 ≤ c) : ∀ s b, (CAm c hc).welfare false s b = 1 - c := fun s _ => by
  show wAm c false s 0 = 1 - c
  simp [wAm]

theorem modelA_cheap_misuse :
    (CAm (1 / 4) (by norm_num)).Superior false true ∧ ¬ (CAm (1 / 4) (by norm_num)).Justified true ∧
      (CAm (1 / 4) (by norm_num)).Justified false := by
  have h := (perfect_control (EAm (1 / 4) (by norm_num)) (gives_Am _ _) (control_Am _ _) (Set.mem_univ _)
    (Set.mem_univ _) (by norm_num) (by norm_num)).1 (by show (1 : ℝ) / 4 < 1 / 2 * 1; norm_num)
  refine ⟨h.1, h.2, Set.mem_univ _, fun l _ hs => ?_⟩
  cases l
  · exact Contract.superior_irrefl _ hs
  · exact Contract.superior_asymm h.1 hs

theorem modelA_dear_misuse :
    (CAm (3 / 4) (by norm_num)).Justified true ∧ (CAm (3 / 4) (by norm_num)).Justified false :=
  (perfect_control (EAm (3 / 4) (by norm_num)) (gives_Am _ _) (control_Am _ _) (Set.mem_univ _)
    (Set.mem_univ _) (by norm_num) (by norm_num)).2.2 (fun l _ => by cases l <;> simp)
    (by show (0 : ℝ) < 1 / 2; norm_num) (by show (1 : ℝ) / 2 * 1 < 3 / 4; norm_num) (by norm_num)

theorem modelA_misuse_G (cap : (world Unit (fun _ => 0) finU).Being → Prop) :
    SuperiorFL (CAm (1 / 4) (by norm_num)) cap (kG _) false true ∧
      ¬ JustifiedF (CAm (1 / 4) (by norm_num)) cap (kG _) true ∧
      JustifiedF (CAm (1 / 4) (by norm_num)) cap (kG _) false ∧
      JustifiedF (CAm (3 / 4) (by norm_num)) cap (kG _) true ∧
      JustifiedF (CAm (3 / 4) (by norm_num)) cap (kG _) false := by
  have hc := modelA_cheap_misuse
  have hd := modelA_dear_misuse
  have h1 : ∀ l, CO (CAm (1 / 4) (by norm_num)) cap l := co_bott (wAm_fst _) cap
  have h3 : ∀ l, CO (CAm (3 / 4) (by norm_num)) cap l := co_bott (wAm_fst _) cap
  exact ⟨(superiorG_iff_core cap h1 _ _).2 hc.1, fun hj => hc.2.1 ((justifiedG_iff_core cap h1 _).1 hj),
    (justifiedG_iff_core cap h1 _).2 hc.2.2, (justifiedG_iff_core cap h3 _).2 hd.1,
    (justifiedG_iff_core cap h3 _).2 hd.2⟩

end Bottlenecks

end MisuseConduct
end Lex
