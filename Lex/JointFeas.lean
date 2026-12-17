import Mathlib
import Lex.Commitment

set_option linter.unusedSectionVars false

namespace Lex.JointFeas

open Finset

section Information

variable {Ω O O' Act : Type*}

def Feas (obs : Ω → O) (ok : Ω → Act → Prop) : Prop := ∃ π : O → Act, ∀ ω, ok ω (π (obs ω))

def FeasEach (ok : Ω → Act → Prop) : Prop := ∀ ω, ∃ a, ok ω a

theorem Feas.each {obs : Ω → O} {ok : Ω → Act → Prop} (h : Feas obs ok) : FeasEach ok := by
  obtain ⟨π, hπ⟩ := h
  exact fun ω => ⟨π (obs ω), hπ ω⟩

theorem feas_iff_cells {obs : Ω → O} {ok : Ω → Act → Prop} :
    Feas obs ok ↔ ∀ o, ∃ a, ∀ ω, obs ω = o → ok ω a := by
  constructor
  · rintro ⟨π, hπ⟩ o
    exact ⟨π o, fun ω h => h ▸ hπ ω⟩
  · intro h
    choose π hπ using h
    exact ⟨π, fun ω => hπ (obs ω) ω rfl⟩

theorem feas_iff_measurable [Nonempty Act] {obs : Ω → O} {ok : Ω → Act → Prop} :
    Feas obs ok ↔ ∃ p : Ω → Act, (∀ ω ω', obs ω = obs ω' → p ω = p ω') ∧ ∀ ω, ok ω (p ω) := by
  classical
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨fun ω => π (obs ω), fun ω ω' h => by simp only [h], hπ⟩
  · rintro ⟨p, hp, hok⟩
    refine ⟨fun o => if h : ∃ ω, obs ω = o then p h.choose else Classical.arbitrary Act, fun ω => ?_⟩
    have hex : ∃ ω', obs ω' = obs ω := ⟨ω, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hp _ _ hex.choose_spec]
    exact hok ω

theorem feas_of_injective [Nonempty Act] {obs : Ω → O} {ok : Ω → Act → Prop} (hinj : Function.Injective obs)
    (h : FeasEach ok) : Feas obs ok := by
  classical
  rw [feas_iff_cells]
  intro o
  by_cases ho : ∃ ω, obs ω = o
  · obtain ⟨ω, hω⟩ := ho
    obtain ⟨a, ha⟩ := h ω
    exact ⟨a, fun ω' h' => by rw [hinj (h'.trans hω.symm)]; exact ha⟩
  · exact ⟨Classical.arbitrary Act, fun ω h' => absurd ⟨ω, h'⟩ ho⟩

theorem feas_const_iff {ok : Ω → Act → Prop} : Feas (fun _ : Ω => ()) ok ↔ ∃ a, ∀ ω, ok ω a := by
  rw [feas_iff_cells]
  exact ⟨fun h => let ⟨a, ha⟩ := h (); ⟨a, fun ω => ha ω rfl⟩, fun ⟨a, ha⟩ _ => ⟨a, fun ω _ => ha ω⟩⟩

theorem feas_refine {obs' : Ω → O'} {ok : Ω → Act → Prop} (g : O' → O) (h : Feas (g ∘ obs') ok) :
    Feas obs' ok := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π ∘ g, hπ⟩

theorem feas_draw_iff {obs : Ω → O} {ok : Ω → Act → Prop} :
    (∃ σ : O → Finset Act, (∀ o, (σ o).Nonempty) ∧ ∀ ω, ∀ a ∈ σ (obs ω), ok ω a) ↔ Feas obs ok := by
  constructor
  · rintro ⟨σ, hne, h⟩
    exact ⟨fun o => (hne o).choose, fun ω => h ω _ (hne (obs ω)).choose_spec⟩
  · rintro ⟨π, hπ⟩
    exact ⟨fun o => {π o}, fun o => singleton_nonempty _, fun ω a ha => by
      rw [mem_singleton] at ha; exact ha ▸ hπ ω⟩

theorem feas_prod {Act' : Type*} {obs : Ω → O} {ok : Ω → Act → Prop} {ok' : Ω → Act' → Prop}
    (h : Feas obs ok) (h' : Feas obs ok') : Feas obs (fun ω (p : Act × Act') => ok ω p.1 ∧ ok' ω p.2) := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨π', hπ'⟩ := h'
  exact ⟨fun o => (π o, π' o), fun ω => ⟨hπ ω, hπ' ω⟩⟩

end Information

section Frontier

variable {σ : Type*} [DecidableEq σ]

def Frontier (U : Finset σ) (F : Finset σ → Prop) (S : Finset σ) : Prop := Lex.Commitment.MaxBad U F S

theorem exists_frontier {U S : Finset σ} {F : Finset σ → Prop} (hS : S ⊆ U) (hF : F S) :
    ∃ M, S ⊆ M ∧ Frontier U F M :=
  Lex.Commitment.exists_maxBad hS hF

theorem feas_iff_frontier {U S : Finset σ} {F : Finset σ → Prop} (hanti : ∀ S S', S' ⊆ S → F S → F S')
    (hS : S ⊆ U) : F S ↔ ∃ M, Frontier U F M ∧ S ⊆ M := by
  constructor
  · intro h
    obtain ⟨M, hSM, hM⟩ := exists_frontier hS h
    exact ⟨M, hM, hSM⟩
  · rintro ⟨M, hM, hSM⟩
    exact hanti M S hSM hM.2.1

variable {Ω O Act : Type*}

def okCharges (deliver : σ → Ω → Act → Prop) (c : σ → Ω → Act → ℚ) (b : Ω → Act → ℚ) (S : Finset σ)
    (ω : Ω) (a : Act) : Prop :=
  (∀ s ∈ S, deliver s ω a) ∧ ∑ s ∈ S, c s ω a ≤ b ω a

theorem okCharges_anti {deliver : σ → Ω → Act → Prop} {c : σ → Ω → Act → ℚ} {b : Ω → Act → ℚ}
    (hc : ∀ s ω a, 0 ≤ c s ω a) {S S' : Finset σ} (hsub : S' ⊆ S) {ω : Ω} {a : Act}
    (h : okCharges deliver c b S ω a) : okCharges deliver c b S' ω a :=
  ⟨fun s hs => h.1 s (hsub hs),
    le_trans (sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => hc s ω a) h.2⟩

theorem feasS_anti {obs : Ω → O} {deliver : σ → Ω → Act → Prop} {c : σ → Ω → Act → ℚ} {b : Ω → Act → ℚ}
    (hc : ∀ s ω a, 0 ≤ c s ω a) {S S' : Finset σ} (hsub : S' ⊆ S)
    (h : Feas obs (okCharges deliver c b S)) : Feas obs (okCharges deliver c b S') := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, fun ω => okCharges_anti hc hsub (hπ ω)⟩

theorem feasS_iff_frontier {obs : Ω → O} {deliver : σ → Ω → Act → Prop} {c : σ → Ω → Act → ℚ}
    {b : Ω → Act → ℚ} (hc : ∀ s ω a, 0 ≤ c s ω a) {U S : Finset σ} (hS : S ⊆ U) :
    Feas obs (okCharges deliver c b S) ↔
      ∃ M, Frontier U (fun T => Feas obs (okCharges deliver c b T)) M ∧ S ⊆ M :=
  feas_iff_frontier (fun _ _ hsub h => feasS_anti hc hsub h) hS

theorem Complement.not_anti :
    Feas (fun _ : Unit => ()) (okCharges (fun _ _ (_ : Unit) => True) (fun s _ _ => ![(5 : ℚ), -3] s)
        (fun _ _ => 2) (univ : Finset (Fin 2))) ∧
      ¬ Feas (fun _ : Unit => ()) (okCharges (fun _ _ (_ : Unit) => True) (fun s _ _ => ![(5 : ℚ), -3] s)
        (fun _ _ => 2) ({0} : Finset (Fin 2))) := by
  refine ⟨⟨fun _ => (), fun _ => ⟨fun _ _ => trivial, ?_⟩⟩, ?_⟩
  · simp [Fin.sum_univ_two]; norm_num
  · rintro ⟨π, hπ⟩
    have := (hπ ()).2
    simp at this
    norm_num at this

end Frontier

section Financing

variable {Ω P O : Type*} [Fintype Ω] [Fintype P] [DecidableEq O] (obs : Ω → O) (u : P → Ω → ℚ)

def cell (ω : Ω) : Finset Ω := univ.filter fun ω' => obs ω' = obs ω

theorem mem_cell_self (ω : Ω) : ω ∈ cell obs ω := by simp [cell]

theorem cell_nonempty (ω : Ω) : (cell obs ω).Nonempty := ⟨ω, mem_cell_self obs ω⟩

def cellMin (j : P) (ω : Ω) : ℚ := (cell obs ω).inf' (cell_nonempty obs ω) (u j)

variable {obs u}

theorem cell_eq {ω ω' : Ω} (h : obs ω = obs ω') : cell obs ω = cell obs ω' := by
  simp [cell, h]

theorem cellMin_eq {ω ω' : Ω} (h : obs ω = obs ω') (j : P) : cellMin obs u j ω = cellMin obs u j ω' := by
  unfold cellMin
  exact Finset.inf'_congr (cell_nonempty obs ω) (cell_eq h) (fun _ _ => rfl)

theorem cellMin_le (j : P) (ω : Ω) : cellMin obs u j ω ≤ u j ω :=
  Finset.inf'_le _ (mem_cell_self obs ω)

def Admissible (obs : Ω → O) (u : P → Ω → ℚ) (c : P → O → ℚ) : Prop :=
  ∀ j ω, 0 ≤ c j (obs ω) ∧ c j (obs ω) ≤ u j ω

theorem guaranteed_iff (hu : ∀ j ω, 0 ≤ u j ω) (K : ℚ) :
    (∃ c, Admissible obs u c ∧ ∀ ω, K ≤ ∑ j, c j (obs ω)) ↔ ∀ ω, K ≤ ∑ j, cellMin obs u j ω := by
  classical
  constructor
  · rintro ⟨c, hc, hK⟩ ω
    refine le_trans (hK ω) (sum_le_sum fun j _ => ?_)
    refine Finset.le_inf' _ _ fun ω' hω' => ?_
    have h' : obs ω' = obs ω := by simpa [cell] using hω'
    rw [← h']
    exact (hc j ω').2
  · intro hK
    refine ⟨fun j o => if h : ∃ ω, obs ω = o then cellMin obs u j h.choose else 0, ?_, fun ω => ?_⟩
    · intro j ω
      have hex : ∃ ω', obs ω' = obs ω := ⟨ω, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [cellMin_eq hex.choose_spec]
      exact ⟨Finset.le_inf' _ _ fun ω' _ => hu j ω', cellMin_le j ω⟩
    · have hex : ∃ ω', obs ω' = obs ω := ⟨ω, rfl⟩
      simp only [hex, ↓reduceDIte]
      refine le_trans (hK ω) (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [cellMin_eq hex.choose_spec]

def guaranteed [Nonempty Ω] (obs : Ω → O) (u : P → Ω → ℚ) : ℚ :=
  univ.inf' univ_nonempty fun ω => ∑ j, cellMin obs u j ω

theorem guaranteed_isGreatest [Nonempty Ω] (hu : ∀ j ω, 0 ≤ u j ω) :
    IsGreatest {K | ∃ c, Admissible obs u c ∧ ∀ ω, K ≤ ∑ j, c j (obs ω)} (guaranteed obs u) := by
  constructor
  · show ∃ c, Admissible obs u c ∧ ∀ ω, guaranteed obs u ≤ ∑ j, c j (obs ω)
    rw [guaranteed_iff hu]
    intro ω
    exact Finset.inf'_le _ (mem_univ ω)
  · intro K hK
    have hK' : ∃ c, Admissible obs u c ∧ ∀ ω, K ≤ ∑ j, c j (obs ω) := hK
    rw [guaranteed_iff hu] at hK'
    exact Finset.le_inf' _ _ fun ω _ => hK' ω

theorem cellMin_const (j : P) (ω : Ω) :
    cellMin (fun _ : Ω => ()) u j ω = univ.inf' ⟨ω, mem_univ ω⟩ (u j) := by
  unfold cellMin
  exact Finset.inf'_congr _ (by ext; simp [cell]) (fun _ _ => rfl)

theorem cellMin_injective (hinj : Function.Injective obs) (j : P) (ω : Ω) : cellMin obs u j ω = u j ω := by
  apply le_antisymm (cellMin_le j ω)
  refine Finset.le_inf' _ _ fun ω' hω' => ?_
  have : obs ω' = obs ω := by simpa [cell] using hω'
  rw [hinj this]

end Financing

namespace Example

def headroom (B w : ℚ) : ℚ := max 0 (w - B)

def welfare (r : ℚ) : Fin 2 → Fin 2 → ℚ := ![![25 + r, 23 + r], ![23 + r, 25 + r]]

def u (r : ℚ) (j ω : Fin 2) : ℚ := headroom 9 (welfare r j ω)

theorem u_nonneg (r : ℚ) (j ω : Fin 2) : 0 ≤ u r j ω := le_max_left _ _

theorem u_vals {r : ℚ} (hr : 0 ≤ r) :
    u r 0 0 = 16 + r ∧ u r 0 1 = 14 + r ∧ u r 1 0 = 14 + r ∧ u r 1 1 = 16 + r := by
  simp only [u, headroom, welfare]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> rw [max_eq_right (by linarith)] <;> ring

theorem hidden {r : ℚ} (hr : 0 ≤ r) (K : ℚ) :
    (∃ c, Admissible (fun _ : Fin 2 => ()) (u r) c ∧ ∀ _ω : Fin 2, K ≤ ∑ j, c j ()) ↔ K ≤ 28 + 2 * r := by
  rw [guaranteed_iff (u_nonneg r)]
  obtain ⟨h00, h01, h10, h11⟩ := u_vals hr
  have hm : ∀ j ω, cellMin (fun _ : Fin 2 => ()) (u r) j ω = 14 + r := by
    intro j ω
    rw [cellMin_const]
    apply le_antisymm
    · fin_cases j
      · exact Finset.inf'_le_of_le _ (mem_univ 1) (by simp [h01])
      · exact Finset.inf'_le_of_le _ (mem_univ 0) (by simp [h10])
    · refine Finset.le_inf' _ _ fun ω' _ => ?_
      fin_cases j <;> fin_cases ω' <;> simp [h00, h01, h10, h11] <;> linarith
  simp only [hm, Fin.sum_univ_two]
  constructor
  · intro h; have := h 0; linarith
  · intro h _; linarith

theorem observed {r : ℚ} (hr : 0 ≤ r) (K : ℚ) :
    (∃ c, Admissible id (u r) c ∧ ∀ ω, K ≤ ∑ j, c j ω) ↔ K ≤ 30 + 2 * r := by
  have := guaranteed_iff (obs := (id : Fin 2 → Fin 2)) (u_nonneg r) K
  simp only [id] at this
  rw [this]
  obtain ⟨h00, h01, h10, h11⟩ := u_vals hr
  simp only [cellMin_injective Function.injective_id, Fin.sum_univ_two, Fin.forall_fin_two, h00, h01, h10, h11]
  constructor
  · intro h; linarith [h.1]
  · intro h; constructor <;> linarith

def okBill (r K : ℚ) (ω : Fin 2) (c : Fin 2 → ℚ) : Prop := (∀ j, 0 ≤ c j ∧ c j ≤ u r j ω) ∧ K ≤ ∑ j, c j

theorem gap :
    FeasEach (okBill 0 30) ∧ Feas id (okBill 0 30) ∧ ¬ Feas (fun _ : Fin 2 => ()) (okBill 0 30) ∧
      Feas (fun _ : Fin 2 => ()) (okBill 0 28) := by
  obtain ⟨h00, h01, h10, h11⟩ := u_vals (le_refl (0 : ℚ))
  simp only [add_zero] at h00 h01 h10 h11
  have obsd : Feas id (okBill 0 30) := by
    obtain ⟨c, hc, hK⟩ := (observed (le_refl (0 : ℚ)) 30).2 (by norm_num)
    exact ⟨fun ω j => c j ω, fun ω => ⟨fun j => hc j ω, hK ω⟩⟩
  refine ⟨obsd.each, obsd, ?_, ?_⟩
  · rintro ⟨π, hπ⟩
    have : ∃ c, Admissible (fun _ : Fin 2 => ()) (u 0) c ∧ ∀ _ω : Fin 2, (30 : ℚ) ≤ ∑ j, c j () :=
      ⟨fun j _ => π () j, fun j ω => (hπ ω).1 j, fun ω => (hπ ω).2⟩
    rw [hidden (le_refl (0 : ℚ))] at this
    norm_num at this
  · obtain ⟨c, hc, hK⟩ := (hidden (le_refl (0 : ℚ)) 28).2 (by norm_num)
    exact ⟨fun _ j => c j (), fun ω => ⟨fun j => hc j ω, hK ω⟩⟩

end Example

section Hall

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def Schedule (r : ι → ℕ) (cap : κ → ℕ) (E : ι → Finset κ) (x : ι → κ → ℕ) : Prop :=
  (∀ i j, j ∉ E i → x i j = 0) ∧ (∀ i, ∑ j, x i j = r i) ∧ (∀ j, ∑ i, x i j ≤ cap j)

def HallCond (r : ι → ℕ) (cap : κ → ℕ) (E : ι → Finset κ) : Prop :=
  ∀ X : Finset ι, ∑ i ∈ X, r i ≤ ∑ j ∈ X.biUnion E, cap j

theorem hall_of_schedule {r : ι → ℕ} {cap : κ → ℕ} {E : ι → Finset κ} {x : ι → κ → ℕ}
    (h : Schedule r cap E x) : HallCond r cap E := by
  intro X
  obtain ⟨h0, hr, hc⟩ := h
  calc ∑ i ∈ X, r i = ∑ i ∈ X, ∑ j ∈ X.biUnion E, x i j := by
        refine sum_congr rfl fun i hi => ?_
        rw [← hr i]
        symm
        refine sum_subset (subset_univ _) fun j _ hj => h0 i j fun hjE => hj ?_
        exact mem_biUnion.2 ⟨i, hi, hjE⟩
    _ = ∑ j ∈ X.biUnion E, ∑ i ∈ X, x i j := sum_comm
    _ ≤ ∑ j ∈ X.biUnion E, ∑ i, x i j :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ j ∈ X.biUnion E, cap j := sum_le_sum fun j _ => hc j

abbrev Units (r : ι → ℕ) := Σ i, Fin (r i)

abbrev Slots (cap : κ → ℕ) := Σ j, Fin (cap j)

theorem card_fiber (cap : κ → ℕ) (j : κ) :
    (univ.filter fun v : Slots cap => v.1 = j).card = cap j := by
  have : (univ.filter fun v : Slots cap => v.1 = j) = ({j} : Finset κ).sigma fun _ => univ := by
    ext ⟨j', k⟩; simp
  rw [this, card_sigma, sum_singleton, card_univ, Fintype.card_fin]

theorem schedule_of_hall {r : ι → ℕ} {cap : κ → ℕ} {E : ι → Finset κ} (h : HallCond r cap E) :
    ∃ x, Schedule r cap E x := by
  classical
  let t : Units r → Finset (Slots cap) := fun v => (E v.1).sigma fun _ => univ
  have hall : ∀ s : Finset (Units r), s.card ≤ (s.biUnion t).card := by
    intro s
    let X := s.image Sigma.fst
    have h1 : s.card ≤ ∑ i ∈ X, r i := by
      calc s.card ≤ (X.sigma fun i => (univ : Finset (Fin (r i)))).card := by
            refine card_le_card fun v hv => ?_
            simp only [mem_sigma, mem_univ, and_true]
            exact mem_image_of_mem _ hv
        _ = ∑ i ∈ X, r i := by simp [card_sigma]
    have h2 : s.biUnion t = (X.biUnion E).sigma fun _ => univ := by
      ext ⟨j, k⟩
      simp only [mem_biUnion, mem_sigma, mem_univ, and_true, t, X, mem_image]
      constructor
      · rintro ⟨v, hv, hj⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, hj⟩
      · rintro ⟨i, ⟨v, hv, rfl⟩, hj⟩; exact ⟨v, hv, hj⟩
    rw [h2, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    exact h1.trans (h X)
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfE : ∀ v, (f v).1 ∈ E v.1 := fun v => by
    have := hf v; simp only [t, mem_sigma] at this; exact this.1
  refine ⟨fun i j => (univ.filter fun k : Fin (r i) => (f ⟨i, k⟩).1 = j).card, ?_, ?_, ?_⟩
  · intro i j hj
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k _ hk
    exact hj (hk ▸ hfE ⟨i, k⟩)
  · intro i
    rw [← card_eq_sum_card_fiberwise (fun k _ => mem_univ _), card_univ, Fintype.card_fin]
  · intro j
    have hs : ∑ i, (univ.filter fun k : Fin (r i) => (f ⟨i, k⟩).1 = j).card =
        (univ.filter fun v : Units r => (f v).1 = j).card := by
      rw [← card_sigma]
      congr 1
      ext ⟨i, k⟩
      simp
    rw [hs, ← card_fiber cap j]
    refine card_le_card_of_injOn f (fun v hv => ?_) (hinj.injOn)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    exact hv

theorem schedule_iff_hall {r : ι → ℕ} {cap : κ → ℕ} {E : ι → Finset κ} :
    (∃ x, Schedule r cap E x) ↔ HallCond r cap E :=
  ⟨fun ⟨_, hx⟩ => hall_of_schedule hx, schedule_of_hall⟩

end Hall

section Increasing

variable {α : Type*} [DecidableEq α] {s : Finset α → Prop}

theorem mono_of_insert (h : ∀ p k, s p → s (insert k p)) {p q : Finset α} (hpq : p ⊆ q) (hp : s p) : s q := by
  have key : ∀ d : Finset α, s (p ∪ d) := by
    intro d
    induction d using Finset.induction_on with
    | empty => simpa using hp
    | insert a d _ ih => rw [union_insert]; exact h _ a ih
  have := key (q \ p)
  rwa [union_sdiff_of_subset hpq] at this

theorem minimal_iff_erase (hmono : ∀ p q, p ⊆ q → s p → s q) {p : Finset α} :
    (s p ∧ ∀ q ⊂ p, ¬ s q) ↔ s p ∧ ∀ k ∈ p, ¬ s (p.erase k) := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun k hk => h _ (erase_ssubset hk)⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun q hq hs => ?_⟩
    obtain ⟨k, hkp, hkq⟩ := exists_of_ssubset hq
    exact h k hkp (hmono q _ (fun x hx => mem_erase.2 ⟨fun hxk => hkq (hxk ▸ hx), hq.1 hx⟩) hs)

theorem maxFail_iff_insert (hmono : ∀ p q, p ⊆ q → s p → s q) {L E : Finset α} :
    Lex.Commitment.MaxBad L (fun E => ¬ s E) E ↔ E ⊆ L ∧ ¬ s E ∧ ∀ k ∈ L, k ∉ E → s (insert k E) := by
  constructor
  · rintro ⟨hEL, hE, hmax⟩
    refine ⟨hEL, hE, fun k hkL hkE => ?_⟩
    by_contra hk
    have := hmax (insert k E) (subset_insert _ _) (insert_subset hkL hEL) hk
    exact hkE (this ▸ mem_insert_self k E)
  · rintro ⟨hEL, hE, h⟩
    refine ⟨hEL, hE, fun E' hEE' hE'L hE' => ?_⟩
    by_contra hne
    obtain ⟨k, hkE', hkE⟩ := exists_of_ssubset (lt_of_le_of_ne hEE' (Ne.symm hne))
    exact hE' (hmono _ _ (insert_subset hkE' hEE') (h k (hE'L hkE') hkE))

theorem success_iff_clauses (hmono : ∀ p q, p ⊆ q → s p → s q) {L D : Finset α} (hD : D ⊆ L) :
    s D ↔ ∀ E, Lex.Commitment.MaxBad L (fun E => ¬ s E) E → (D ∩ (L \ E)).Nonempty := by
  rw [← Lex.Commitment.suffices_iff hD]
  constructor
  · intro h E _ hDE hE
    exact hE (hmono D E hDE h)
  · intro h
    by_contra hD'
    exact h D hD (le_refl _) hD'

end Increasing

namespace Pilot

structure Env where
  observed : Bool
  authority : Bool
  sources : ℕ
  relief : Bool
  stagger : Bool
  window : ℕ
  gross : ℕ
  raise : ℕ
  persistent : Bool

def direct : Fin 6 → ℕ := ![0, 1, 4, 3, 5, 2]

def files (S : Finset (Fin 6)) : ℕ := (S.filter fun k => k = 0 ∨ k = 1 ∨ k = 5).card

def replies (e : Env) (g : ℕ) : List ℕ :=
  if g = 0 then [0] else if e.sources < 3 then [] else
    [6 * g, 5 * g] ++ (if e.persistent then [4 * g + (2 * g + e.sources - 1) / e.sources] else []) ++
      (if e.persistent && e.authority then [4 * g + 1] else [])

def staff (e : Env) (S : Finset (Fin 6)) : List ℕ :=
  if 2 ∈ S then (if e.stagger then [2] else []) ++ (if e.relief then [3] else []) else [0]

def capacity (e : Env) : ℕ := (if e.observed then 30 else 28) + 2 * e.raise

def pass (e : Env) (S : Finset (Fin 6)) : Bool :=
  (replies e (files S)).any fun n => (staff e S).any fun p =>
    decide (n ≤ e.window ∧ (∑ k ∈ S, direct k) + p + n ≤ min e.gross (capacity e))

def pilotEnv : Env := ⟨false, true, 3, true, true, 14, 30, 0, true⟩

theorem pilot (S : Finset (Fin 6)) : pass pilotEnv S = true ↔ S ≠ univ := by
  revert S
  decide +kernel

theorem pilot_full :
    (∑ k, direct k) = 15 ∧ replies pilotEnv 3 = [18, 15, 14, 13] ∧ files univ = 3 ∧
      pass { pilotEnv with observed := true } univ = true := by
  decide +kernel

theorem row_informed : pass { pilotEnv with observed := true } univ = true := by decide +kernel

theorem row_sealed : pass { pilotEnv with observed := true, authority := false } univ = false := by decide +kernel

theorem row_sealed_six :
    pass { pilotEnv with observed := true, authority := false, sources := 6 } univ = true := by decide +kernel

theorem row_one_session : pass { pilotEnv with observed := true, stagger := false } univ = false := by
  decide +kernel

theorem row_unstable : pass { pilotEnv with observed := true, persistent := false } univ = false := by
  decide +kernel

theorem row_two : pass { pilotEnv with sources := 2 } univ = false := by decide +kernel

def env (p : Finset (Fin 8)) : Env :=
  ⟨decide (0 ∈ p), decide (1 ∈ p), if 2 ∈ p then 6 else 3, decide (3 ∈ p), decide (4 ∈ p),
    if 5 ∈ p then 15 else 13, if 6 ∈ p then 34 else 30, if 7 ∈ p then 3 else 0, true⟩

def succ (p : Finset (Fin 8)) : Prop := pass (env p) univ = true

instance : DecidablePred succ := fun p => by unfold succ; infer_instance

theorem succ_insert : ∀ p k, succ p → succ (insert k p) := by decide +kernel

theorem mono {p q : Finset (Fin 8)} (h : p ⊆ q) (hp : succ p) : succ q := mono_of_insert succ_insert h hp

theorem count : (univ.filter succ).card = 90 := by decide +kernel

theorem minimal_erase (p : Finset (Fin 8)) :
    (succ p ∧ ∀ k ∈ p, ¬ succ (p.erase k)) ↔
      p = {0, 1, 4} ∨ p = {0, 2, 4} ∨ p = {1, 4, 7} ∨ p = {2, 4, 7} ∨ p = {1, 3, 6, 7} ∨ p = {2, 3, 6, 7} ∨
        p = {3, 5, 6, 7} ∨ p = {4, 5, 6, 7} := by
  revert p
  decide +kernel

theorem minimal_iff (p : Finset (Fin 8)) :
    (succ p ∧ ∀ q ⊂ p, ¬ succ q) ↔
      p = {0, 1, 4} ∨ p = {0, 2, 4} ∨ p = {1, 4, 7} ∨ p = {2, 4, 7} ∨ p = {1, 3, 6, 7} ∨ p = {2, 3, 6, 7} ∨
        p = {3, 5, 6, 7} ∨ p = {4, 5, 6, 7} := by
  rw [minimal_iff_erase (fun _ _ h hp => mono h hp)]
  exact minimal_erase p

theorem maxFail_insert (E : Finset (Fin 8)) :
    (¬ succ E ∧ ∀ k ∉ E, succ (insert k E)) ↔
      E = univ \ {1, 2, 7} ∨ E = univ \ {1, 2, 6} ∨ E = univ \ {1, 2, 5} ∨ E = univ \ {4, 7} ∨
        E = univ \ {4, 6} ∨ E = univ \ {3, 4} ∨ E = univ \ {0, 7} := by
  revert E
  decide +kernel

theorem maxFail_iff (E : Finset (Fin 8)) :
    Lex.Commitment.MaxBad univ (fun E => ¬ succ E) E ↔
      E = univ \ {1, 2, 7} ∨ E = univ \ {1, 2, 6} ∨ E = univ \ {1, 2, 5} ∨ E = univ \ {4, 7} ∨
        E = univ \ {4, 6} ∨ E = univ \ {3, 4} ∨ E = univ \ {0, 7} := by
  rw [maxFail_iff_insert (fun _ _ h hp => mono h hp), ← maxFail_insert]
  simp

theorem cnf (p : Finset (Fin 8)) :
    succ p ↔ ((1 ∈ p ∨ 2 ∈ p ∨ 7 ∈ p) ∧ (1 ∈ p ∨ 2 ∈ p ∨ 6 ∈ p) ∧ (1 ∈ p ∨ 2 ∈ p ∨ 5 ∈ p) ∧
      (4 ∈ p ∨ 7 ∈ p) ∧ (4 ∈ p ∨ 6 ∈ p) ∧ (3 ∈ p ∨ 4 ∈ p) ∧ (0 ∈ p ∨ 7 ∈ p)) := by
  revert p
  decide +kernel

theorem cnf_of_commitment (p : Finset (Fin 8)) :
    succ p ↔ ∀ E, Lex.Commitment.MaxBad univ (fun E => ¬ succ E) E → (p ∩ (univ \ E)).Nonempty :=
  success_iff_clauses (fun _ _ h hp => mono h hp) (subset_univ p)

end Pilot

end Lex.JointFeas
