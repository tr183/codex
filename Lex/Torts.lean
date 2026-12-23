import Lex.Assemble
import Lex.General.Shared

open Finset Filter

namespace Lex.Torts

open Contract (expect mass jensen_states not_justified_of_superior not_superior_of_lt superior_irrefl superior_asymm
  justified_congr gain_loss exists_selfish delta eventually_value_sub prefers_of_delta superior_of_delta)

section Unilateral

variable {X : Type*}

def socialCost (c π : X → ℝ) (h : ℝ) (x : X) : ℝ := c x + π x * h

def EfficientCare (c π : X → ℝ) (h : ℝ) (x : X) : Prop := Minimizes (socialCost c π h) x

theorem none_minimal [LinearOrder X] [OrderBot X] {c : X → ℝ} (hc : StrictMono c) {x : X} :
    Minimizes c x ↔ x = ⊥ := by
  constructor
  · intro hx
    by_contra hne
    exact absurd (hx ⊥) (not_le.2 (hc (bot_lt_iff_ne_bot.2 hne)))
  · rintro rfl y
    exact hc.monotone bot_le

theorem none_inefficient [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (hc : StrictMono c)
    (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {x : X} (hx : Minimizes c x) :
    ¬ EfficientCare c π h x := by
  rw [(none_minimal hc).1 hx]
  obtain ⟨y, hy⟩ := hpays
  exact fun he => absurd (he y) (not_le.2 hy)

theorem strict_iff {c π : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x := Iff.rfl

def HandNegligent (c π : X → ℝ) (h : ℝ) (x : X) : Prop := ∃ y, c y - c x < (π x - π y) * h

theorem hand_iff {c π : X → ℝ} {h : ℝ} {x : X} : HandNegligent c π h x ↔ ¬ EfficientCare c π h x := by
  constructor
  · rintro ⟨y, hy⟩ he
    have h1 := he y
    unfold socialCost at h1
    have e : (π x - π y) * h = π x * h - π y * h := by ring
    linarith
  · intro hne
    obtain ⟨y, hy⟩ := not_forall.1 hne
    have hy := not_le.1 hy
    unfold socialCost at hy
    exact ⟨y, by linarith [show (π x - π y) * h = π x * h - π y * h by ring]⟩

open Classical in

noncomputable def handCost (c π : X → ℝ) (h : ℝ) (x : X) : ℝ :=
  c x + if HandNegligent c π h x then π x * h else 0

theorem hand_br_efficient {c π : X → ℝ} {h : ℝ} (hπh : ∀ x, 0 ≤ π x * h) {xs : X} (hs : EfficientCare c π h xs)
    {x : X} (hx : Minimizes (handCost c π h) x) : EfficientCare c π h x := by
  by_contra hne
  have hneg : HandNegligent c π h x := hand_iff.2 hne
  have hsn : ¬ HandNegligent c π h xs := fun h' => hand_iff.1 h' hs
  have h1 := hx xs
  simp only [handCost] at h1
  rw [ite_eq_left hneg, ite_eq_right hsn, add_zero] at h1
  obtain ⟨y, hy⟩ := not_forall.1 hne
  have hy := not_le.1 hy
  have h2 := hs y
  unfold socialCost at hy h2
  linarith [hπh xs]

theorem hand_rule [Finite X] [Nonempty X] {c π : X → ℝ} {h : ℝ} (hπh : ∀ x, 0 ≤ π x * h) :
    (∃ x, Minimizes (handCost c π h) x) ∧ ∀ x, Minimizes (handCost c π h) x → EfficientCare c π h x := by
  obtain ⟨xs, hs⟩ := Finite.exists_min (socialCost c π h)
  exact ⟨Finite.exists_min _, fun x hx => hand_br_efficient hπh hs hx⟩

def negCost [LinearOrder X] (c π : X → ℝ) (h : ℝ) (xbar x : X) : ℝ :=
  c x + if x < xbar then π x * h else 0

theorem negCost_self [LinearOrder X] (c π : X → ℝ) (h : ℝ) (xs : X) : negCost c π h xs xs = c xs := by
  simp only [negCost]
  rw [ite_eq_right (lt_irrefl xs), add_zero]

theorem due_care_br [LinearOrder X] {c π : X → ℝ} {h : ℝ} (hc : Monotone c) (hπh : ∀ x, 0 ≤ π x * h) {xs : X}
    (hs : EfficientCare c π h xs) : Minimizes (negCost c π h xs) xs := by
  intro y
  rw [negCost_self]
  simp only [negCost]
  split_ifs with hy
  · have h1 := hs y
    unfold socialCost at h1
    linarith [hπh xs]
  · linarith [hc (not_lt.1 hy)]

theorem due_care_efficient [LinearOrder X] {c π : X → ℝ} {h : ℝ} (hπ : Antitone π) (h0 : 0 ≤ h)
    (hπh : ∀ x, 0 ≤ π x * h) {xs : X} (hs : EfficientCare c π h xs) {x : X}
    (hx : Minimizes (negCost c π h xs) x) : EfficientCare c π h x := by
  intro y
  have h1 := hx xs
  rw [negCost_self] at h1
  simp only [negCost] at h1
  have h2 := hs y
  unfold socialCost at h2 ⊢
  split_ifs at h1 with hlt
  · linarith [hπh xs]
  · have h3 : π x * h ≤ π xs * h := mul_le_mul_of_nonneg_right (hπ (not_lt.1 hlt)) h0
    linarith

theorem negligence_efficient [LinearOrder X] {c π : X → ℝ} {h : ℝ} (hc : Monotone c) (hπ : Antitone π)
    (h0 : 0 ≤ h) (hπ0 : ∀ x, 0 ≤ π x) {xs : X} (hs : EfficientCare c π h xs) :
    Minimizes (negCost c π h xs) xs ∧ ∀ x, Minimizes (negCost c π h xs) x → EfficientCare c π h x :=
  ⟨due_care_br hc (fun x => mul_nonneg (hπ0 x) h0) hs,
    fun _ hx => due_care_efficient hπ h0 (fun x => mul_nonneg (hπ0 x) h0) hs hx⟩

theorem hand_margin {c π : ℝ → ℝ} {h c' π' xs : ℝ} (hc : HasDerivAt c c' xs) (hπ : HasDerivAt π π' xs)
    (hs : EfficientCare c π h xs) : c' = -(π' * h) := by
  have hmin : IsLocalMin (socialCost c π h) xs := Filter.Eventually.of_forall hs
  have hd : HasDerivAt (socialCost c π h) (c' + π' * h) xs := hc.add (hπ.mul_const h)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

theorem hand_marginal_below {c π : ℝ → ℝ} {h d x xs : ℝ} (hconv : ConvexOn ℝ Set.univ (socialCost c π h))
    (hd : HasDerivAt (socialCost c π h) d x) (hneg : d < 0) (hs : EfficientCare c π h xs) : x < xs := by
  by_contra hle
  have hle := not_lt.1 hle
  have htan : socialCost c π h x + d * (xs - x) ≤ socialCost c π h xs := by
    rcases hle.lt_or_eq with hlt | heq
    · have := hconv.slope_le_of_hasDerivAt (Set.mem_univ xs) (Set.mem_univ x) hlt hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
      nlinarith
    · rw [heq]; simp
  have h2 : socialCost c π h x ≤ socialCost c π h xs := by nlinarith
  have hmin : IsLocalMin (socialCost c π h) x := Filter.Eventually.of_forall fun y => h2.trans (hs y)
  have := hmin.hasDerivAt_eq_zero hd
  linarith

end Unilateral

section Bilateral

variable {α β : Type*}

def Nash (fA fB : α → β → ℝ) (a : α) (b : β) : Prop :=
  (∀ a', fA a b ≤ fA a' b) ∧ ∀ b', fB a b ≤ fB a b'

def socialCost2 (ca : α → ℝ) (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ) (a : α) (b : β) : ℝ :=
  ca a + cb b + π a b * h

def Efficient2 (ca : α → ℝ) (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ) (a : α) (b : β) : Prop :=
  ∀ a' b', socialCost2 ca cb π h a b ≤ socialCost2 ca cb π h a' b'

def dueA [LinearOrder α] (ca : α → ℝ) (π : α → β → ℝ) (h : ℝ) (abar : α) (a : α) (b : β) : ℝ :=
  ca a + if a < abar then π a b * h else 0

def dueB [LinearOrder α] (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ) (abar : α) (a : α) (b : β) : ℝ :=
  cb b + if a < abar then 0 else π a b * h

theorem dueCare_nash [LinearOrder α] {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ} (hca : Monotone ca)
    (hπh : ∀ a b, 0 ≤ π a b * h) {as : α} {bs : β} (hE : Efficient2 ca cb π h as bs) :
    Nash (dueA ca π h as) (dueB cb π h as) as bs := by
  refine ⟨fun a' => ?_, fun b' => ?_⟩
  · simp only [dueA]
    rw [ite_eq_right (lt_irrefl as), add_zero]
    split_ifs with ha
    · have h1 := hE a' bs
      unfold socialCost2 at h1
      linarith [hπh as bs]
    · linarith [hca (not_lt.1 ha)]
  · simp only [dueB]
    rw [ite_eq_right (lt_irrefl as), ite_eq_right (lt_irrefl as)]
    have h1 := hE as b'
    unfold socialCost2 at h1
    linarith

theorem dueCare_efficient [LinearOrder α] {ca : α → ℝ} {cb : β → ℝ} {π : α → β → ℝ} {h : ℝ}
    (hπ : ∀ b, Antitone fun a => π a b) (h0 : 0 ≤ h) (hπh : ∀ a b, 0 ≤ π a b * h) {as : α} {bs : β}
    (hE : Efficient2 ca cb π h as bs) {a : α} {b : β} (hN : Nash (dueA ca π h as) (dueB cb π h as) a b) :
    Efficient2 ca cb π h a b := by
  intro a' b'
  have hA := hN.1 as
  have hB := hN.2 bs
  have hE' := hE a' b'
  simp only [dueA] at hA
  rw [ite_eq_right (lt_irrefl as), add_zero] at hA
  simp only [dueB] at hB
  unfold socialCost2 at hE' ⊢
  by_cases ha : a < as
  · rw [ite_eq_left ha] at hA
    rw [ite_eq_left ha, ite_eq_left ha, add_zero, add_zero] at hB
    linarith [hπh as bs]
  · rw [ite_eq_right ha, add_zero] at hA
    rw [ite_eq_right ha, ite_eq_right ha] at hB
    have h3 : π a bs * h ≤ π as bs * h := mul_le_mul_of_nonneg_right (hπ bs (not_lt.1 ha)) h0
    linarith

variable {X Y : Type*}

def negInjurer [LinearOrder X] (c : X → ℝ) (π : X → Y → ℝ) (h : ℝ) (xbar : X) (x : X) (y : Y) : ℝ :=
  dueA c π h xbar x y

def negVictim [LinearOrder X] (d : Y → ℝ) (π : X → Y → ℝ) (h : ℝ) (xbar : X) (x : X) (y : Y) : ℝ :=
  dueB d π h xbar x y

theorem negligence_bilateral [LinearOrder X] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} (hc : Monotone c)
    (hπ : ∀ y, Antitone fun x => π x y) (h0 : 0 ≤ h) (hπ0 : ∀ x y, 0 ≤ π x y) {xs : X} {ys : Y}
    (hE : Efficient2 c d π h xs ys) :
    Nash (negInjurer c π h xs) (negVictim d π h xs) xs ys ∧
      ∀ x y, Nash (negInjurer c π h xs) (negVictim d π h xs) x y → Efficient2 c d π h x y :=
  ⟨dueCare_nash hc (fun x y => mul_nonneg (hπ0 x y) h0) hE,
    fun _ _ hN => dueCare_efficient hπ h0 (fun x y => mul_nonneg (hπ0 x y) h0) hE hN⟩

def cnInjurer [LinearOrder Y] (c : X → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  c x + if y < ybar then 0 else π x y * h

def cnVictim [LinearOrder Y] (d : Y → ℝ) (π : X → Y → ℝ) (h : ℝ) (ybar : Y) (x : X) (y : Y) : ℝ :=
  d y + if y < ybar then π x y * h else 0

theorem cn_nash_iff [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {ybar : Y} {x : X} {y : Y} :
    Nash (cnInjurer c π h ybar) (cnVictim d π h ybar) x y ↔
      Nash (dueA d (fun y x => π x y) h ybar) (dueB c (fun y x => π x y) h ybar) y x :=
  ⟨fun hN => ⟨hN.2, hN.1⟩, fun hN => ⟨hN.2, hN.1⟩⟩

theorem efficient2_swap {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {x : X} {y : Y} :
    Efficient2 c d π h x y ↔ Efficient2 d c (fun y x => π x y) h y x := by
  unfold Efficient2 socialCost2
  constructor
  · intro hE y' x'
    linarith [hE x' y']
  · intro hE x' y'
    linarith [hE y' x']

theorem contributory_bilateral [LinearOrder Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ}
    (hd : Monotone d) (hπ : ∀ x, Antitone fun y => π x y) (h0 : 0 ≤ h) (hπ0 : ∀ x y, 0 ≤ π x y) {xs : X}
    {ys : Y} (hE : Efficient2 c d π h xs ys) :
    Nash (cnInjurer c π h ys) (cnVictim d π h ys) xs ys ∧
      ∀ x y, Nash (cnInjurer c π h ys) (cnVictim d π h ys) x y → Efficient2 c d π h x y := by
  have hE' := efficient2_swap.1 hE
  refine ⟨cn_nash_iff.2 (dueCare_nash hd (fun y x => mul_nonneg (hπ0 x y) h0) hE'), fun x y hN => ?_⟩
  exact efficient2_swap.2 (dueCare_efficient hπ h0 (fun y x => mul_nonneg (hπ0 x y) h0) hE' (cn_nash_iff.1 hN))

theorem strict_victim_care {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ} {h : ℝ} {x : X} {y : Y}
    (hN : Nash (fun x y => c x + π x y * h) (fun _ y => d y) x y) : Minimizes d y :=
  hN.2

theorem strict_bilateral_inefficient [LinearOrder Y] [OrderBot Y] {c : X → ℝ} {d : Y → ℝ} {π : X → Y → ℝ}
    {h : ℝ} (hd : StrictMono d) (hpays : ∃ x' y', ∀ x, socialCost2 c d π h x' y' < socialCost2 c d π h x ⊥)
    {x : X} {y : Y} (hN : Nash (fun x y => c x + π x y * h) (fun _ y => d y) x y) : ¬ Efficient2 c d π h x y := by
  rw [(none_minimal hd).1 (strict_victim_care hN)]
  obtain ⟨x', y', hlt⟩ := hpays
  exact fun hE => absurd (hE x' y') (not_le.2 (hlt x))

end Bilateral

section Activity

theorem activity_excess {u : ℝ → ℝ} {S : Set ℝ} {a b sN sE : ℝ} (hab : a < b) (hsN : sN ∈ S) (hsE : sE ∈ S)
    (hN : ∀ s ∈ S, u s - s * a ≤ u sN - sN * a) (hE : ∀ s ∈ S, u s - s * b ≤ u sE - sE * b) : sE ≤ sN := by
  have h1 := hN sE hsE
  have h2 := hE sN hsN
  nlinarith

theorem isLocalMax_of_nonneg {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h : ∀ y, 0 ≤ y → f y ≤ f x) : IsLocalMax f x :=
  Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => h y (le_of_lt hy)

theorem activity_strict {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE) (hsN : 0 ≤ sN)
    (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b) :
    sE < sN ∧ u sN - sN * b < u sE - sE * b := by
  have hle : sE ≤ sN := activity_excess (S := Set.Ici 0) hab hsN hsE.le hN hE
  have hlt : sE < sN := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have h1 := (isLocalMax_of_nonneg (f := fun s => u s - s * b) hsE hE).hasDerivAt_eq_zero
      (huE.sub (hasDerivAt_mul_const b))
    have h2 := (isLocalMax_of_nonneg (f := fun s => u s - s * a) hsE fun s hs => heq ▸ hN s hs).hasDerivAt_eq_zero
      (huE.sub (hasDerivAt_mul_const a))
    linarith
  refine ⟨hlt, ?_⟩
  by_contra hge
  have hge := not_lt.1 hge
  have hsN' : 0 < sN := hsE.trans hlt
  have h1 := (isLocalMax_of_nonneg (f := fun s => u s - s * b) hsN' fun s hs => (hE s hs).trans hge).hasDerivAt_eq_zero
    (huN.sub (hasDerivAt_mul_const b))
  have h2 := (isLocalMax_of_nonneg (f := fun s => u s - s * a) hsN' hN).hasDerivAt_eq_zero
    (huN.sub (hasDerivAt_mul_const a))
  linarith

variable {X : Type*}

theorem strict_activity_iff {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {S : Set ℝ} {s : ℝ} {x : X} :
    (∀ s' ∈ S, ∀ x', u s' - s' * (c x' + π x' * h) ≤ u s - s * (c x + π x * h)) ↔
      ∀ s' ∈ S, ∀ x', u s' - s' * socialCost c π h x' ≤ u s - s * socialCost c π h x := Iff.rfl

theorem negligence_joint [LinearOrder X] {c π : X → ℝ} {h : ℝ} {u : ℝ → ℝ} {S : Set ℝ} (hS : ∀ s ∈ S, 0 ≤ s)
    (hc : Monotone c) (hπh : ∀ x, 0 ≤ π x * h) {xs : X} (hxs : EfficientCare c π h xs) {sN : ℝ}
    (hN : ∀ s ∈ S, u s - s * c xs ≤ u sN - sN * c xs) :
    ∀ s ∈ S, ∀ x, u s - s * negCost c π h xs x ≤ u sN - sN * negCost c π h xs xs := by
  intro s hs x
  have h1 := due_care_br hc hπh hxs x
  rw [negCost_self] at h1 ⊢
  have := mul_le_mul_of_nonneg_left h1 (hS s hs)
  linarith [hN s hs]

theorem quad_activity {k a r : ℝ} (hr : 0 < r) :
    (∀ s, k * s - s ^ 2 / 2 - s * a ≤ k * (k - a) - (k - a) ^ 2 / 2 - (k - a) * a) ∧
    (∀ s, k * s - s ^ 2 / 2 - s * (a + r) ≤
      k * (k - a - r) - (k - a - r) ^ 2 / 2 - (k - a - r) * (a + r)) ∧
    (k - a) - (k - a - r) = r ∧
    (k * (k - a - r) - (k - a - r) ^ 2 / 2 - (k - a - r) * (a + r)) -
      (k * (k - a) - (k - a) ^ 2 / 2 - (k - a) * (a + r)) = r ^ 2 / 2 ∧ 0 < r ^ 2 / 2 :=
  ⟨fun s => by nlinarith [sq_nonneg (s - (k - a))], fun s => by nlinarith [sq_nonneg (s - (k - a - r))],
    by ring, by ring, by positivity⟩

theorem strict_victim_activity {v : ℝ → ℝ} {a b tV tE : ℝ} (hab : a < b) (htV : 0 ≤ tV) (htE : 0 ≤ tE)
    (hV : ∀ t, 0 ≤ t → v t - t * a ≤ v tV - tV * a) (hE : ∀ t, 0 ≤ t → v t - t * b ≤ v tE - tE * b) : tE ≤ tV :=
  activity_excess (S := Set.Ici 0) hab htV htE hV hE

end Activity

section Insurance

variable {X : Type*}

theorem rated_premium_iff {c π : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x := Iff.rfl

theorem flat_premium_iff {c : X → ℝ} {P : ℝ} {x : X} : Minimizes (fun y => c y + P) x ↔ Minimizes c x := by
  simp only [Minimizes, add_le_add_iff_right]

def cappedCost (c π : X → ℝ) (h A : ℝ) (x : X) : ℝ := c x + π x * min h A

theorem judgmentProof_more_risk {c π : X → ℝ} {h A : ℝ} (hA : A < h) {xA xs : X}
    (hxA : Minimizes (cappedCost c π h A) xA) (hs : EfficientCare c π h xs) : π xs ≤ π xA := by
  have h1 := hxA xs
  have h2 := hs xA
  unfold cappedCost at h1
  unfold socialCost at h2
  rw [min_eq_right hA.le] at h1
  nlinarith

theorem judgmentProof_inefficient {c π : ℝ → ℝ} {h A c' π' xA : ℝ} (hA : A < h)
    (hxA : Minimizes (cappedCost c π h A) xA) (hc : HasDerivAt c c' xA) (hπ : HasDerivAt π π' xA)
    (hπ' : π' ≠ 0) : ¬ EfficientCare c π h xA := by
  intro hs
  have e1 := hand_margin hc hπ hs
  have hmin : IsLocalMin (cappedCost c π h A) xA := Filter.Eventually.of_forall hxA
  have hd : HasDerivAt (cappedCost c π h A) (c' + π' * min h A) xA := hc.add (hπ.mul_const _)
  have e2 := hmin.hasDerivAt_eq_zero hd
  rw [min_eq_right hA.le] at e2
  have h3 : π' * (h - A) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hπ' h4
  · linarith

theorem judgmentProof_assetless {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h) : cappedCost c π h 0 = c := by
  funext x
  simp only [cappedCost, min_eq_right h0, mul_zero, add_zero]

theorem minimumAssets_iff {c π : X → ℝ} {h A : ℝ} (hA : h ≤ A) {x : X} :
    Minimizes (cappedCost c π h A) x ↔ EfficientCare c π h x := by
  simp only [EfficientCare, Minimizes, cappedCost, socialCost, min_eq_left hA]

theorem mandatoryInsurance_iff {c π : X → ℝ} {h : ℝ} {x : X} :
    Minimizes (fun y => c y + π y * h) x ↔ EfficientCare c π h x := Iff.rfl

def exCare : Bool → ℝ := fun x => if x then 1 else 0

noncomputable def exProb : Bool → ℝ := fun x => if x then 0 else 1 / 2

theorem judgmentProof_example :
    EfficientCare exCare exProb 10 true ∧ ¬ EfficientCare exCare exProb 10 false ∧
      Minimizes (cappedCost exCare exProb 10 1) false ∧ ¬ Minimizes (cappedCost exCare exProb 10 1) true ∧
      Minimizes (cappedCost exCare exProb 10 10) true := by
  refine ⟨fun y => ?_, fun he => ?_, fun y => ?_, fun hm => ?_, fun y => ?_⟩
  · cases y <;> norm_num [socialCost, exCare, exProb]
  · have := he true
    norm_num [socialCost, exCare, exProb] at this
  · cases y <;> norm_num [cappedCost, exCare, exProb]
  · have := hm false
    norm_num [cappedCost, exCare, exProb] at this
  · cases y <;> norm_num [cappedCost, exCare, exProb]

theorem fair_insurance {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {p w h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * φ (w - h) + (1 - p) * φ w ≤ φ (w - p * h) := by
  have key := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (w - h) + (1 - p) * w = w - p * h := by ring
  rw [e] at key
  exact key

theorem fair_insurance_strict {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ Set.univ φ) {p w h : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hh : h ≠ 0) : p * φ (w - h) + (1 - p) * φ w < φ (w - p * h) := by
  have hne : w - h ≠ w := fun e => hh (by linarith)
  have key := hφ.2 (Set.mem_univ (w - h)) (Set.mem_univ w) hne hp0 (sub_pos.2 hp1) (by ring)
  simp only [smul_eq_mul] at key
  have e : p * (w - h) + (1 - p) * w = w - p * h := by ring
  rw [e] at key
  exact key

theorem full_compensation {φ : ℝ → ℝ} (hφ : Chooser φ) {p w h : ℝ} (hp0 : 0 ≤ p) (hh : 0 ≤ h) :
    p * φ (w - h) + (1 - p) * φ w ≤ φ w :=
  Chooser.lossLot_le_self hφ hp0 hh

theorem malice_and_damages {g m h D A : ℝ} :
    ((g - D) + D - h = g - h) ∧
    (D = h → h ≤ A → (0 < g - min D A ↔ 0 < g - h)) ∧
    (min D A < m → 0 < 0 + m - min D A) := by
  refine ⟨by ring, fun hD hA => ?_, fun hm => by linarith⟩
  rw [hD, min_eq_left hA]

end Insurance

section Veil

variable {W : World} {C : Contract W}

theorem full_insurance_superior {l l' : C.Law}
    (h : ∀ s b, C.welfare l' s b = (∑ t ∈ C.states, C.prob t * C.welfare l t b) / mass C)
    {s0 : C.State} {b0 : W.Being} (h0 : C.welfare l s0 b0 < C.welfare l' s0 b0) : C.Superior l' l :=
  Contract.superior_of_fullInsurance h h0

structure Reciprocal (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ)
    (k : C.State → ℝ) : Prop where
  mean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * (base b - k s)

structure Insured (C : Contract W) (G : Finset W.Being) (l' : C.Law) (base : W.Being → ℝ) (k' : ℝ) : Prop where
  sure : ∀ s, ∀ b ∈ G, C.welfare l' s b = base b - k'

variable {G : Finset W.Being} {l l' : C.Law} {base : W.Being → ℝ} {k : C.State → ℝ} {k' : ℝ}

theorem Reciprocal.mean_le (hR : Reciprocal C G l base k) (hk : ∀ s, k' ≤ k s) {b : W.Being} (hb : b ∈ G)
    (hne : C.states.Nonempty) : (∑ s ∈ C.states, C.prob s * C.welfare l s b) / mass C ≤ base b - k' := by
  have hP : 0 < mass C := Finset.sum_pos (fun s _ => C.prob_pos s) hne
  rw [div_le_iff₀ hP, hR.mean b hb, mass, mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith [hk s]) (C.prob_pos s).le

theorem reciprocal_ex_le (hR : Reciprocal C G l base k) (hI : Insured C G l' base k') (hk : ∀ s, k' ≤ k s)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    C.expect φ l b ≤ C.expect φ l' b := by
  by_cases hb : b ∈ G
  · rcases C.states.eq_empty_or_nonempty with he | hne
    · simp [Contract.expect, he]
    exact Contract.expect_le_of_mean_floor hφ fun s => by rw [hI.sure s b hb]; exact hR.mean_le hk hb hne
  · exact le_of_eq (Finset.sum_congr rfl fun s _ => by rw [hout s b hb])

theorem reciprocal_prefers (hR : Reciprocal C G l base k) (hI : Insured C G l' base k') (hk : ∀ s, k' ≤ k s)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l :=
  Contract.prefers_of_expect fun _ hφ b => reciprocal_ex_le hR hI hk hout hφ b

theorem reciprocal_superior (hR : Reciprocal C G l base k) (hI : Insured C G l' base k') (hk : ∀ s, k' ≤ k s)
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {b0 : W.Being} (hb0 : b0 ∈ G) {s0 : C.State}
    (hs0 : k' < k s0) : C.Superior l' l := by
  refine Contract.superior_of_expect' (fun φ hφ b => ?_) chooser_id (b0 := b0) ?_
  · exact reciprocal_ex_le hR hI hk hout hφ b
  · unfold Contract.expect
    simp only [id]
    rw [hR.mean b0 hb0]
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, C.mem_states s0, ?_⟩
    · rw [hI.sure s b0 hb0]
      exact mul_le_mul_of_nonneg_left (by linarith [hk s]) (C.prob_pos s).le
    · rw [hI.sure s0 b0 hb0]
      exact mul_lt_mul_of_pos_left (by linarith) (C.prob_pos s0)

theorem reciprocal_superior_of_risk (hR : Reciprocal C G l base fun _ => k') (hI : Insured C G l' base k')
    (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) {b0 : W.Being} (hb0 : b0 ∈ G) {s0 : C.State}
    (hs0 : C.welfare l s0 b0 < base b0 - k') : C.Superior l' l := by
  refine Contract.superior_of_expect' (fun φ hφ b => reciprocal_ex_le hR hI (fun _ => le_rfl) hout hφ b)
    (chooser_min (base b0 - k')) (b0 := b0) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
    ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · rw [hI.sure s b0 hb0]
    dsimp only
    rw [min_self]
    exact min_le_right _ _
  · rw [hI.sure s0 b0 hb0]
    dsimp only
    rw [min_self, min_eq_left hs0.le]
    exact hs0

theorem care_minimizes {l : C.Law} {s : C.State} {i : W.Being} (hi : W.actor i) (hs : C.selfish s i)
    {X : Type*} {care : C.Action → X} (hcare : Function.Surjective care) {pc : X → ℝ} {r : ℝ}
    (hpay : ∀ a, C.payoffIf l s i a = r - pc (care a)) : Minimizes pc (care (C.act l s i)) := by
  intro y
  obtain ⟨a, rfl⟩ := hcare y
  have h1 := C.self_interest l s i hi hs a
  rw [hpay, hpay] at h1
  linarith

theorem noLiability_not_justified {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ}
    (hc : StrictMono c) (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {lN lS : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lN s i a = r s - c (care a))
    (hR : Reciprocal C G lN base fun s => socialCost c π h (care (C.act lN s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Insured C G lS base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) (hG : G.Nonempty) (hlS : lS ∈ C.feasible) :
    C.Superior lS lN ∧ ¬ C.Justified lN := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hi
  have hne := none_inefficient hc hpays (care_minimizes hi hs0 hcare (hpay s0))
  obtain ⟨b0, hb0⟩ := hG
  have hlt : socialCost c π h xs < socialCost c π h (care (C.act lN s0 i)) := by
    obtain ⟨y, hy⟩ := not_forall.1 hne
    exact lt_of_le_of_lt (hxs y) (not_le.1 hy)
  have hsup := reciprocal_superior hR hI (fun _ => hxs _) hout hb0 hlt
  exact ⟨hsup, not_justified_of_superior hlS hsup⟩

theorem assetless_not_justified {X : Type*} [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hc : StrictMono c) (hpays : ∃ y, socialCost c π h y < socialCost c π h ⊥) {lJ lM : C.Law}
    {i : W.Being} (hi : W.actor i) {care : C.Action → X} (hcare : Function.Surjective care) {r : C.State → ℝ}
    (hpay : ∀ s a, C.payoffIf lJ s i a = r s - cappedCost c π h 0 (care a))
    (hR : Reciprocal C G lJ base fun s => socialCost c π h (care (C.act lJ s i)))
    {xs : X} (hxs : EfficientCare c π h xs) (hI : Insured C G lM base (socialCost c π h xs))
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare lJ s b) (hG : G.Nonempty) (hlM : lM ∈ C.feasible) :
    C.Superior lM lJ ∧ ¬ C.Justified lJ :=
  noLiability_not_justified hc hpays hi hcare (fun s a => by rw [hpay, judgmentProof_assetless h0]) hR hxs hI
    hout hG hlM

theorem uninsured_not_justified {lU lI : C.Law} (hR : Reciprocal C G lU base fun _ => k')
    (hI : Insured C G lI base k') (hout : ∀ s b, b ∉ G → C.welfare lI s b = C.welfare lU s b)
    {b0 : W.Being} (hb0 : b0 ∈ G) {s0 : C.State} (hs0 : C.welfare lU s0 b0 < base b0 - k')
    (hlI : lI ∈ C.feasible) : C.Superior lI lU ∧ ¬ C.Justified lU := by
  have hsup := reciprocal_superior_of_risk hR hI hout hb0 hs0
  exact ⟨hsup, not_justified_of_superior hlI hsup⟩

theorem negligence_activity_not_justified {u : ℝ → ℝ} {a b sN sE uN uE : ℝ} (hab : a < b) (hsE : 0 < sE)
    (hsN : 0 ≤ sN) (huE : HasDerivAt u uE sE) (huN : HasDerivAt u uN sN)
    (hN : ∀ s, 0 ≤ s → u s - s * a ≤ u sN - sN * a) (hE : ∀ s, 0 ≤ s → u s - s * b ≤ u sE - sE * b)
    {lN lS : C.Law} (hR : Reciprocal C G lN base fun _ => -(u sN - sN * b))
    (hI : Insured C G lS base (-(u sE - sE * b))) (hout : ∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b)
    (hG : G.Nonempty) (hst : C.states.Nonempty) (hlS : lS ∈ C.feasible) :
    C.Superior lS lN ∧ ¬ C.Justified lN := by
  have hlt := (activity_strict hab hsE hsN huE huN hN hE).2
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0, -⟩ := hst
  have hsup := reciprocal_superior hR hI (fun _ => by linarith) hout hb0 (s0 := s0) (by linarith)
  exact ⟨hsup, not_justified_of_superior hlS hsup⟩

theorem strictAlone_not_justified {X Y : Type*} [LinearOrder Y] [OrderBot Y] {c : X → ℝ} {d : Y → ℝ}
    {π : X → Y → ℝ} {h : ℝ} (hd : StrictMono d)
    (hpays : ∃ x' y', ∀ x, socialCost2 c d π h x' y' < socialCost2 c d π h x ⊥) {lS lN : C.Law}
    {x : C.State → X} {y : C.State → Y} (hR : Reciprocal C G lS base fun s => socialCost2 c d π h (x s) (y s))
    {s0 : C.State} (hN : Nash (fun x y => c x + π x y * h) (fun _ y => d y) (x s0) (y s0)) {xs : X} {ys : Y}
    (hE : Efficient2 c d π h xs ys) (hI : Insured C G lN base (socialCost2 c d π h xs ys))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lS s b) (hG : G.Nonempty) (hlN : lN ∈ C.feasible) :
    C.Superior lN lS ∧ ¬ C.Justified lS := by
  have hne := strict_bilateral_inefficient hd hpays hN
  have hlt : socialCost2 c d π h xs ys < socialCost2 c d π h (x s0) (y s0) := by
    obtain ⟨x', hx'⟩ := not_forall.1 hne
    obtain ⟨y', hy'⟩ := not_forall.1 hx'
    exact lt_of_le_of_lt (hE x' y') (not_le.1 hy')
  obtain ⟨b0, hb0⟩ := hG
  have hsup := reciprocal_superior hR hI (fun s => hE (x s) (y s)) hout hb0 hlt
  exact ⟨hsup, not_justified_of_superior hlN hsup⟩

open Classical

theorem delta_insert {k : W.Being} {R : Finset W.Being} (hk : k ∉ R) (φ : ℝ → ℝ) :
    delta C (insert k R) φ l' l = ∑ s ∈ C.states, (C.prob s * C.chance k * (φ (C.welfare l' s k) -
      φ (C.welfare l s k)) + ∑ v ∈ R, C.prob s * C.chance v * (φ (C.welfare l' s v) - φ (C.welfare l s v))) := by
  unfold delta
  exact Finset.sum_congr rfl fun s _ => Finset.sum_insert hk

theorem sum_prob_mul (K d : ℝ) : ∑ s ∈ C.states, C.prob s * K * d = K * mass C * d := by
  unfold mass
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

structure Compensation (C : Contract W) (l l' : C.Law) (k : W.Being) (R : Finset W.Being) (y d : ℝ) : Prop where
  notin : k ∉ R
  pays : 0 ≤ d
  payer : ∀ s, C.welfare l s k = y
  payer' : ∀ s, C.welfare l' s k = y - d
  gain : ∀ s, ∀ v ∈ R, C.welfare l s v ≤ C.welfare l' s v
  order : ∀ s, ∀ v ∈ R, C.welfare l' s v ≤ y - d
  outside : ∀ s b, b ≠ k → b ∉ R → C.welfare l' s b = C.welfare l s b

variable {k : W.Being} {R : Finset W.Being} {y d : ℝ}

theorem Compensation.out (hC : Compensation C l l' k R y d) :
    ∀ s b, b ∉ insert k R → C.welfare l' s b = C.welfare l s b := fun s b hb => by
  rw [Finset.mem_insert, not_or] at hb
  exact hC.outside s b hb.1 hb.2

theorem Compensation.gap_id (hC : Compensation C l l' k R y d) :
    delta C (insert k R) id l' l = ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) - C.chance k * mass C * d := by
  rw [delta_insert hC.notin, Finset.sum_add_distrib, ← sum_prob_mul (C.chance k) d]
  simp only [id]
  have e : ∀ s, C.prob s * C.chance k * (C.welfare l' s k - C.welfare l s k) = -(C.prob s * C.chance k * d) :=
    fun s => by rw [hC.payer' s, hC.payer s]; ring
  simp only [e, Finset.sum_neg_distrib]
  ring

theorem Compensation.gap_nonneg (hC : Compensation C l l' k R y d)
    (hU : C.chance k * mass C * d ≤ ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v)) {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ delta C (insert k R) φ l' l := by
  rw [delta_insert hC.notin]
  rcases hC.pays.eq_or_lt with hd0 | hdpos
  · refine Finset.sum_nonneg fun s _ => ?_
    rw [hC.payer' s, hC.payer s, ← hd0, sub_zero, sub_self, mul_zero, zero_add]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos v)).le
      (sub_nonneg.2 (hφ.1 (hC.gain s v hv)))
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = φ y - φ (y - d) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; exact sub_nonneg.2 (hφ.1 (by linarith))
  have hv : ∀ s, ∀ v ∈ R, Δ * (C.welfare l' s v - C.welfare l s v) ≤
      (φ (C.welfare l' s v) - φ (C.welfare l s v)) * d := by
    intro s v hv
    have hg := hC.gain s v hv
    have ho := hC.order s v hv
    have := gain_loss hφ (x := C.welfare l s v) (g := C.welfare l' s v - C.welfare l s v) (y := y) (d := d)
      (sub_nonneg.2 hg) hC.pays (by linarith) (by linarith)
    rw [add_sub_cancel] at this
    rw [hΔ]
    exact this
  have key : ∀ s ∈ C.states, Δ * (∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v)) -
      Δ * (C.prob s * C.chance k * d) ≤ d * (C.prob s * C.chance k * (φ (C.welfare l' s k) -
      φ (C.welfare l s k)) + ∑ v ∈ R, C.prob s * C.chance v * (φ (C.welfare l' s v) - φ (C.welfare l s v))) := by
    intro s _
    rw [hC.payer' s, hC.payer s]
    have h1 : Δ * (∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v)) ≤
        d * ∑ v ∈ R, C.prob s * C.chance v * (φ (C.welfare l' s v) - φ (C.welfare l s v)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hvR => ?_
      have hw : 0 ≤ C.prob s * C.chance v := (mul_pos (C.prob_pos s) (C.chance_pos v)).le
      have := mul_le_mul_of_nonneg_left (hv s v hvR) hw
      nlinarith
    have h2 : d * (C.prob s * C.chance k * (φ (y - d) - φ y)) = -(Δ * (C.prob s * C.chance k * d)) := by
      rw [hΔ]; ring
    rw [mul_add, h2]
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prob_mul, ← Finset.mul_sum] at hsum
  have h3 : 0 ≤ Δ * (∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) -
      C.chance k * mass C * d) := mul_nonneg hΔ0 (by linarith)
  by_contra hneg
  have h4 := mul_neg_of_pos_of_neg hdpos (not_le.1 hneg)
  nlinarith

theorem payer_superior (hC : Compensation C l l' k R y d)
    (hU : C.chance k * mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v)) : C.Superior l' l :=
  superior_of_delta (insert k R) hC.out (fun _ hφ => hC.gap_nonneg hU.le hφ) (by rw [hC.gap_id]; linarith)

theorem controller_superior (hC : Compensation C l l' k R y d) (heq : ∀ v ∈ R, C.chance v = C.chance k)
    (hgain : mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v))
    (hl' : l' ∈ C.feasible) : C.Superior l' l ∧ ¬ C.Justified l := by
  have hU : C.chance k * mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v *
      (C.welfare l' s v - C.welfare l s v) := by
    have e : ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) =
        C.chance k * ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by rw [heq v hv]; ring
    rw [e, mul_assoc]
    exact mul_lt_mul_of_pos_left hgain (C.chance_pos k)
  have hsup := payer_superior hC hU
  exact ⟨hsup, not_justified_of_superior hl' hsup⟩

end Veil

section AIHarm

variable {X : Type*}

theorem aiOnly_inefficient [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} {u : ℝ → ℝ} (hc : StrictMono c)
    {s0 sE : ℝ} {x0 xs : X} (hs0 : 0 < s0) (h0 : ∀ s, 0 ≤ s → ∀ x, u s - s * c x ≤ u s0 - s0 * c x0)
    (hE : ∀ s, 0 ≤ s → ∀ x, u s - s * socialCost c π h x ≤ u sE - sE * socialCost c π h xs)
    (hpays : socialCost c π h xs < socialCost c π h ⊥) :
    x0 = ⊥ ∧ u s0 - s0 * socialCost c π h x0 < u sE - sE * socialCost c π h xs := by
  have hmin : Minimizes c x0 := fun y => by
    have := h0 s0 hs0.le y
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.1 hlt) hs0
    linarith
  have hx0 := (none_minimal hc).1 hmin
  refine ⟨hx0, ?_⟩
  rw [hx0]
  have := mul_lt_mul_of_pos_left hpays hs0
  linarith [hE s0 hs0.le xs]

theorem aiOnly_activity [LinearOrder X] [OrderBot X] {c π : X → ℝ} {h : ℝ} {u : ℝ → ℝ} {s0 sE : ℝ} {xs : X}
    (hs0 : 0 ≤ s0) (hsE : 0 ≤ sE) (h0 : ∀ s, 0 ≤ s → u s - s * c ⊥ ≤ u s0 - s0 * c ⊥)
    (hE : ∀ s, 0 ≤ s → u s - s * socialCost c π h xs ≤ u sE - sE * socialCost c π h xs)
    (hlt : c ⊥ < socialCost c π h xs) : sE ≤ s0 :=
  activity_excess (S := Set.Ici 0) hlt hs0 hsE h0 hE

theorem controller_insured_iff {u : ℝ → ℝ} {c π : X → ℝ} {h : ℝ} {s : ℝ} {x : X} :
    (∀ s', 0 ≤ s' → ∀ x', u s' - s' * c x' - s' * (π x' * h) ≤ u s - s * c x - s * (π x * h)) ↔
      ∀ s', 0 ≤ s' → ∀ x', u s' - s' * socialCost c π h x' ≤ u s - s * socialCost c π h x :=
  General.Shared.controller_insured_iff

end AIHarm

namespace Models

abbrev B3 := Fin 3

def kindM : B3 → Kind := ![.human, .ai, .human]

def substrateM : B3 → Substrate := ![.body, .robot, .body]

abbrev world : World where
  Being := B3
  Entity := Unit
  kind := kindM
  substrate := substrateM
  place _ := .earth
  gen _ := 0
  sentient b := b ≠ 1
  party _ := True
  actor _ := True
  members _ := {2}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B3
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindM, substrateM, Kind.Lives]
  entity_backed := fun _ => ⟨2, by simp⟩
  animal_sentient := fun b hb => by fin_cases b <;> simp_all [kindM]
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindM]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

def badM (s : Fin 4) (b : B3) : Prop := ((s = 0 ∨ s = 2) ∧ b ≠ 2) ∨ ((s = 1 ∨ s = 3) ∧ b = 2)

noncomputable abbrev econ (L : Type) (w : L → Fin 4 → B3 → ℝ) (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200)
    (pc : L → B3 → Fin 2 → ℝ) (care : L → B3 → Fin 2) (hbr : ∀ l b a, pc l b (care l b) ≤ pc l b a) :
    Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin 4, states := Finset.univ, bad := badM
      some_bad := fun s => by
        fin_cases s
        · exact ⟨0, Or.inl ⟨Or.inl rfl, by decide⟩⟩
        · exact ⟨2, Or.inr ⟨Or.inl rfl, rfl⟩⟩
        · exact ⟨0, Or.inl ⟨Or.inr rfl, by decide⟩⟩
        · exact ⟨2, Or.inr ⟨Or.inr rfl, rfl⟩⟩
      some_good := fun s => by
        fin_cases s
        · exact ⟨2, trivial, by unfold badM; decide⟩
        · exact ⟨0, trivial, by unfold badM; decide⟩
        · exact ⟨2, trivial, by unfold badM; decide⟩
        · exact ⟨0, trivial, by unfold badM; decide⟩
      bad_possible := fun b _ => by
        fin_cases b
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
      standing_split := fun L => by simp
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindM] }
    (.offset w 100 1000 (fun l s b => by linarith [(hw l s b).1]) (by norm_num) fun l s _ _ g _ => by
      have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
        Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
      have h2 : (g.card : ℝ) ≤ 3 := by
        have := Finset.card_le_univ g
        simp at this
        exact_mod_cast this
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      linarith)
    { Action := Fin 2, act := fun l _ b => care l b
      payoffIf := fun l s b a => w l s b + pc l b (care l b) - pc l b a
      malice := fun _ _ _ => 0, malice_nonneg := fun _ _ _ => le_rfl, malice_good := fun _ _ _ _ => rfl
      payoff_act := fun l s b => by
        show w l s b + pc l b (care l b) - pc l b (care l b) = w l s b + 0
        ring
      selfish := fun _ _ => True, self_interest := fun l _ b _ _ a => by linarith [hbr l b a]
      mostly_selfish := fun b hb => Assemble.Veil.lt_two_mul_filter _ b hb _ fun _ => trivial }

theorem upto_univ (T : ℕ) : world.upto T = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => (World.mem_upto world).2 (Nat.zero_le T)

theorem econ_value {L : Type} {w : L → Fin 4 → B3 → ℝ} {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200}
    {pc : L → B3 → Fin 2 → ℝ} {care : L → B3 → Fin 2} {hbr : ∀ l b a, pc l b (care l b) ≤ pc l b a} (T : ℕ)
    (φ : ℝ → ℝ) (l : L) : (econ L w hw pc care hbr).value T φ l = ∑ s : Fin 4, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ]
  simp

def careCost : Fin 2 → ℝ := ![0, 1]

noncomputable def accProb : Fin 2 → ℝ := ![1 / 4, 0]

theorem careCost_strictMono : StrictMono careCost := fun a b hab => by
  fin_cases a <;> fin_cases b <;> revert hab <;> norm_num [careCost]

theorem care_pays : socialCost careCost accProb 8 1 < socialCost careCost accProb 8 ⊥ := by
  norm_num [socialCost, careCost, accProb, bot_eq_zero]

theorem care_efficient : EfficientCare careCost accProb 8 1 := fun y => by
  fin_cases y <;> norm_num [socialCost, careCost, accProb]

def careL (l : Bool) (_ : B3) : Fin 2 := if l then 1 else 0

noncomputable def pcL (i : B3 → Prop) [DecidablePred i] (l : Bool) (b : B3) (a : Fin 2) : ℝ :=
  if i b then (if l then socialCost careCost accProb 8 a else careCost a) else 0

theorem pcL_best (i : B3 → Prop) [DecidablePred i] (l : Bool) (b : B3) (a : Fin 2) :
    pcL i l b (careL l b) ≤ pcL i l b a := by
  unfold pcL careL
  split_ifs <;> fin_cases a <;> norm_num [socialCost, careCost, accProb]

noncomputable def wA (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 2 then 5 else if l then 9 else if (b = 0 ∧ s = 1) ∨ (b = 1 ∧ s = 0) then 2 else 10

theorem wA_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wA l s b ∧ wA l s b ≤ 200 := by
  unfold wA; split_ifs <;> norm_num

noncomputable abbrev modelA : Contract world :=
  econ Bool wA wA_bounds (pcL fun b => b ≠ 2) careL (pcL_best _)

theorem modelA_reciprocal : Reciprocal modelA {0, 1} false (fun _ => 10)
    fun s => socialCost careCost accProb 8 (id (modelA.act false s 0)) := by
  refine ⟨fun b hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> simp [Fin.sum_univ_four, wA, socialCost, careCost, accProb, careL] <;> norm_num

theorem modelA_insured : Insured modelA {0, 1} true (fun _ => 10) (socialCost careCost accProb 8 1) := by
  refine ⟨fun s b hb => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> norm_num [wA, socialCost, careCost, accProb]

theorem modelA_noLiability : modelA.Superior true false ∧ ¬ modelA.Justified false :=
  noLiability_not_justified careCost_strictMono ⟨1, care_pays⟩ (i := 0) trivial (care := id)
    Function.surjective_id (r := fun s => wA false s 0)
    (fun s a => by simp [pcL, careL, careCost]) modelA_reciprocal care_efficient modelA_insured
    (fun s b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      fin_cases b <;> simp_all [wA])
    ⟨0, by simp⟩ (Set.mem_univ _)

theorem modelA_justified : modelA.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_asymm modelA_noLiability.1
  · exact superior_irrefl _

noncomputable def wB (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 2 then 5 else if b = 1 then (if l then -1 else 0) else if l then 10 else if s = 0 then 2 else 10

theorem wB_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wB l s b ∧ wB l s b ≤ 200 := by
  unfold wB; split_ifs <;> norm_num

noncomputable abbrev modelB : Contract world :=
  econ Bool wB wB_bounds (pcL fun b => b = 1) careL (pcL_best _)

theorem modelB_none_justified : modelB.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_irrefl _
  · refine not_superior_of_lt (chooser_min 0) (Filter.Eventually.of_forall fun T => ?_)
    rw [econ_value, econ_value]
    norm_num [Fin.sum_univ_four, Fin.sum_univ_three, wB]

theorem modelB_insured_justified : modelB.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · refine not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
    rw [econ_value, econ_value]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, wB]
    norm_num
  · exact superior_irrefl _

theorem modelB_not_reciprocal :
    ¬ ∃ (base : B3 → ℝ) (k : Fin 4 → ℝ) (k' : ℝ), Reciprocal modelB {0, 1} false base k ∧
      Insured modelB {0, 1} true base k' := by
  rintro ⟨base, k, k', hR, hI⟩
  have h0 := hR.mean 0 (by simp)
  have h1 := hR.mean 1 (by simp)
  have i0 := hI.sure 0 0 (by simp)
  have i1 := hI.sure 0 1 (by simp)
  simp [Fin.sum_univ_four, wB] at h0 h1 i0 i1
  linarith

theorem modelB_reciprocity_needed :
    StrictMono careCost ∧ socialCost careCost accProb 8 1 < socialCost careCost accProb 8 ⊥ ∧
      EfficientCare careCost accProb 8 1 ∧
      (∀ s a, modelB.payoffIf false s 1 a = wB false s 1 - careCost (id a)) ∧
      modelB.Justified false :=
  ⟨careCost_strictMono, care_pays, care_efficient, fun s a => by simp [pcL, careL, careCost],
    modelB_none_justified⟩

theorem modelB_order_needed :
    (1 : B3) ∉ ({0} : Finset B3) ∧ (∀ s, modelB.welfare false s 1 = 0) ∧
      (∀ s, modelB.welfare true s 1 = 0 - 1) ∧
      (∀ s, ∀ v ∈ ({0} : Finset B3), modelB.welfare false s v ≤ modelB.welfare true s v) ∧
      (∀ s b, b ≠ 1 → b ∉ ({0} : Finset B3) → modelB.welfare true s b = modelB.welfare false s b) ∧
      mass modelB * 1 < ∑ s ∈ modelB.states, ∑ v ∈ ({0} : Finset B3),
        modelB.prob s * (modelB.welfare true s v - modelB.welfare false s v) ∧
      ¬ (∀ s, ∀ v ∈ ({0} : Finset B3), modelB.welfare true s v ≤ 0 - 1) ∧ modelB.Justified false := by
  refine ⟨by decide, fun s => by simp [wB], fun s => by norm_num [wB], fun s v hv => ?_, fun s b h1 h0 => ?_, ?_,
    fun h => ?_, modelB_none_justified⟩
  · simp only [Finset.mem_singleton] at hv
    subst hv
    fin_cases s <;> norm_num [wB]
  · simp only [Finset.mem_singleton] at h0
    fin_cases b <;> simp_all [wB]
  · simp [mass, Fin.sum_univ_four, wB]
    norm_num
  · have := h 0 0 (by simp)
    norm_num [wB] at this

noncomputable def wC (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 1 then 5 else if b = 2 then (if l then 19 else 20) else if l then 10 else if s = 0 then 2 else 10

theorem wC_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wC l s b ∧ wC l s b ≤ 200 := by
  unfold wC; split_ifs <;> norm_num

noncomputable abbrev modelC : Contract world :=
  econ Bool wC wC_bounds (pcL fun b => b = 2) careL (pcL_best _)

theorem modelC_compensation : Compensation modelC false true 2 {0} 20 1 := by
  refine ⟨by decide, by norm_num, fun s => by simp [wC], fun s => by norm_num [wC], fun s v hv => ?_,
    fun s v hv => ?_, fun s b h2 h0 => ?_⟩
  · simp only [Finset.mem_singleton] at hv
    subst hv
    fin_cases s <;> norm_num [wC]
  · simp only [Finset.mem_singleton] at hv
    subst hv
    norm_num [wC]
  · simp only [Finset.mem_singleton] at h0
    fin_cases b <;> simp_all [wC]

theorem modelC_controller : modelC.Superior true false ∧ ¬ modelC.Justified false :=
  controller_superior modelC_compensation (fun _ _ => rfl)
    (by simp [mass, Fin.sum_univ_four, wC]; norm_num) (Set.mem_univ _)

theorem modelC_justified : modelC.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact superior_asymm modelC_controller.1
  · exact superior_irrefl _

noncomputable def wD (l : Bool) (s : Fin 4) (b : B3) : ℝ :=
  if b = 2 then 5 else if l then 9 else if (b = 0 ∧ s = 1) ∨ (b = 1 ∧ s = 0) then 6 else 10

theorem wD_bounds (l : Bool) (s : Fin 4) (b : B3) : -100 ≤ wD l s b ∧ wD l s b ≤ 200 := by
  unfold wD; split_ifs <;> norm_num

noncomputable abbrev modelD : Contract world :=
  econ Bool wD wD_bounds (fun _ _ _ => 0) (fun _ _ => 0) (fun _ _ _ => le_rfl)

theorem modelD_uninsured : modelD.Superior true false ∧ ¬ modelD.Justified false := by
  refine uninsured_not_justified (G := {0, 1}) (base := fun _ => 10) (k' := 1) ⟨fun b hb => ?_⟩
    ⟨fun s b hb => ?_⟩ (fun s b hb => ?_) (b0 := 0) (by simp) (s0 := 1) (by norm_num [wD]) (Set.mem_univ _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Fin.sum_univ_four, wD] <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num [wD]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    fin_cases b <;> simp_all [wD]

end Models

section Bearer

noncomputable def bearerCost (k q L η : ℝ) : ℝ := min k (q * L * (1 + η))

theorem bearerCost_le {k k' q L η η' : ℝ} (hk : k ≤ k') (hη : η ≤ η') (hqL : 0 ≤ q * L) :
    bearerCost k q L η ≤ bearerCost k' q L η' := by
  unfold bearerCost
  exact min_le_min hk (mul_le_mul_of_nonneg_left (by linarith) hqL)

theorem bearerCost_lt {k k' q L η η' : ℝ} (h1 : bearerCost k q L η < k')
    (h2 : bearerCost k q L η < q * L * (1 + η')) : bearerCost k q L η < bearerCost k' q L η' :=
  lt_min h1 h2

theorem by_control {a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ} (h1 : a₁ ≤ b₁) (h2 : b₂ ≤ a₂)
    (hk₁ : k₁ = a₁ ∨ k₁ = b₁) (hk₂ : k₂ = b₂ ∨ k₂ = a₂) :
    bearerCost a₁ q₁ L₁ η + bearerCost b₂ q₂ L₂ η ≤ bearerCost k₁ q₁ L₁ η + bearerCost k₂ q₂ L₂ η := by
  have e1 : a₁ ≤ k₁ := by rcases hk₁ with rfl | rfl <;> linarith
  have e2 : b₂ ≤ k₂ := by rcases hk₂ with rfl | rfl <;> linarith
  unfold bearerCost
  exact add_le_add (min_le_min e1 le_rfl) (min_le_min e2 le_rfl)

end Bearer

@[deprecated (since := "2026-12-11")] alias ex_le_of_mean_floor := Contract.expect_le_of_mean_floor

end Lex.Torts

namespace Lex.Torts

open Finset
variable {X : Type*}

theorem minimizes_add_const {f : X → ℝ} {k : ℝ} {x : X} :
    Minimizes (fun y => f y + k) x ↔ Minimizes f x := by
  simp only [Minimizes, add_le_add_iff_right]

theorem minimizes_mul_const {f : X → ℝ} {k : ℝ} (hk : 0 < k) {x : X} :
    Minimizes (fun y => k * f y) x ↔ Minimizes f x := by
  constructor
  · intro h y
    exact not_lt.1 fun hlt => absurd (h y) (not_le.2 (mul_lt_mul_of_pos_left hlt hk))
  · intro h y
    exact mul_le_mul_of_nonneg_left (h y) hk.le

theorem risk_antitone_harm {c π : X → ℝ} {h₁ h₂ : ℝ} (h12 : h₁ < h₂) {x₁ x₂ : X}
    (hx₁ : Minimizes (fun y => c y + π y * h₁) x₁) (hx₂ : Minimizes (fun y => c y + π y * h₂) x₂) :
    π x₂ ≤ π x₁ := by
  have a := hx₁ x₂
  have b := hx₂ x₁
  simp only at a b
  by_contra hne
  have hne := not_le.1 hne
  nlinarith [mul_pos (sub_pos.2 hne) (sub_pos.2 h12)]

@[deprecated (since := "2026-12-11")] alias Minimizes := Lex.Minimizes

end Lex.Torts
