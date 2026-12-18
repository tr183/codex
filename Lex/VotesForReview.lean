import Lex.ReviewInformation

namespace Lex.VotesForReview

def pv (q : ℚ) (v : Bool) : ℚ := if v then q else 1 - q

def w (q : ℚ) (v1 v2 v3 : Bool) : ℚ := pv q v1 * pv q v2 * pv q v3

def ind (b : Bool) : ℚ := if b then 1 else 0

open Lex.ReviewInformation (sum8 wrong3)

def massP (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind (v1 == v2)
def massS (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind (!(v1 == v2))
def massD (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind ((v1 == v2) && !(v3 == v1))
def massU (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind ((v1 == v2) && (v3 == v1))
def errP (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind ((v1 == v2) && wrong3 v1 v2 v3)
def errS (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind (!(v1 == v2) && wrong3 v1 v2 v3)
def errD (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind ((v1 == v2) && !(v3 == v1) && wrong3 v1 v2 v3)
def errU (q : ℚ) : ℚ := sum8 fun v1 v2 v3 => w q v1 v2 v3 * ind ((v1 == v2) && (v3 == v1) && wrong3 v1 v2 v3)

theorem massP_eq (q : ℚ) : massP q = q ^ 2 + (1 - q) ^ 2 := by
  simp [massP, sum8, w, pv, ind]; ring
theorem massS_eq (q : ℚ) : massS q = 2 * q * (1 - q) := by
  simp [massS, sum8, w, pv, ind]; ring
theorem massD_eq (q : ℚ) : massD q = q * (1 - q) := by
  simp [massD, sum8, w, pv, ind]; ring
theorem massU_eq (q : ℚ) : massU q = q ^ 3 + (1 - q) ^ 3 := by
  simp [massU, sum8, w, pv, ind]; ring
theorem errP_eq (q : ℚ) : errP q = (1 - q) ^ 2 := by
  simp [errP, sum8, w, pv, ind, wrong3]; ring
theorem errS_eq (q : ℚ) : errS q = 2 * q * (1 - q) ^ 2 := by
  simp [errS, sum8, w, pv, ind, wrong3]; ring
theorem errD_eq (q : ℚ) : errD q = q * (1 - q) ^ 2 := by
  simp [errD, sum8, w, pv, ind, wrong3]; ring
theorem errU_eq (q : ℚ) : errU q = (1 - q) ^ 3 := by
  simp [errU, sum8, w, pv, ind, wrong3]; ring

theorem massP_split (q : ℚ) : massP q = massD q + massU q := by
  rw [massP_eq, massD_eq, massU_eq]; ring
theorem errP_split (q : ℚ) : errP q = errD q + errU q := by
  rw [errP_eq, errD_eq, errU_eq]; ring
theorem mass_total (q : ℚ) : massP q + massS q = 1 := by
  rw [massP_eq, massS_eq]; ring

def g (r k m e : ℚ) : ℚ := e - (1 - r + k) * m

theorem g_add (r k m1 e1 m2 e2 : ℚ) : g r k (m1 + m2) (e1 + e2) = g r k m1 e1 + g r k m2 e2 := by
  unfold g; ring

theorem best_share (y x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x * y ≤ max 0 y := by
  rcases le_total 0 y with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem best_share_attained (y : ℚ) : (if 0 ≤ y then (1 : ℚ) else 0) * y = max 0 y := by
  split_ifs with h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left (le_of_lt (not_le.mp h))]; ring

theorem gD_eq (q r k : ℚ) : g r k (massD q) (errD q) = q * (1 - q) * (r - q - k) := by
  rw [massD_eq, errD_eq]; unfold g; ring

theorem gS_eq (q r k : ℚ) : g r k (massS q) (errS q) = 2 * q * (1 - q) * (r - q - k) := by
  rw [massS_eq, errS_eq]; unfold g; ring

theorem gU_eq (q r k : ℚ) : g r k (massU q) (errU q) = (1 - q) ^ 3 - (1 - r + k) * (q ^ 3 + (1 - q) ^ 3) := by
  rw [massU_eq, errU_eq]; unfold g; ring

def seqLoss (q r k s : ℚ) : ℚ :=
  errP q + errS q - max 0 (g r k (massP q) (errP q)) - max 0 (g r k (massS q) (errS q)) +
    s * (2 * massP q + 3 * massS q)

def compLoss (q r k s : ℚ) : ℚ :=
  errD q + errU q + errS q - max 0 (g r k (massD q) (errD q)) - max 0 (g r k (massU q) (errU q)) -
    max 0 (g r k (massS q) (errS q)) + 3 * s

def voi (x y : ℚ) : ℚ := max 0 x + max 0 y - max 0 (x + y)

theorem voi_nonneg (x y : ℚ) : 0 ≤ voi x y := by
  unfold voi; simp only [max_def]; split_ifs <;> linarith

theorem voi_same_sign (x y : ℚ) (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) : voi x y = 0 := by
  unfold voi; simp only [max_def]; rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> split_ifs <;> linarith

theorem voi_opp (x y : ℚ) (hx : 0 ≤ x) (hy : y ≤ 0) : voi x y = min x (-y) := by
  unfold voi; simp only [max_def, min_def]; split_ifs <;> linarith

theorem bench_gap (q r k s : ℚ) :
    seqLoss q r k s - compLoss q r k s =
      voi (g r k (massD q) (errD q)) (g r k (massU q) (errU q)) - s * (q ^ 2 + (1 - q) ^ 2) := by
  have hm := mass_total q
  unfold seqLoss compLoss voi
  rw [massP_split, errP_split, g_add]
  generalize g r k (massD q) (errD q) = x
  generalize g r k (massU q) (errU q) = y
  generalize g r k (massS q) (errS q) = z
  rw [massP_split] at hm
  rw [massD_eq, massU_eq] at hm ⊢
  have hS : massS q = 1 - (q * (1 - q) + (q ^ 3 + (1 - q) ^ 3)) := by linarith
  rw [hS]; ring

theorem complete_worth_iff (q r k s : ℚ) :
    compLoss q r k s ≤ seqLoss q r k s ↔
      s * (q ^ 2 + (1 - q) ^ 2) ≤ voi (g r k (massD q) (errD q)) (g r k (massU q) (errU q)) := by
  have := bench_gap q r k s; constructor <;> intro h <;> linarith

theorem third_vote_worthless (q r k : ℚ) (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hr : r - q - k ≤ 0) :
    voi (g r k (massD q) (errD q)) (g r k (massU q) (errU q)) = 0 := by
  apply voi_same_sign
  right
  rw [gD_eq, gU_eq]
  have h1 : 0 ≤ 1 - q := by linarith
  have h2 : 0 ≤ q * (1 - q) := mul_nonneg (by linarith) h1
  constructor
  · nlinarith [mul_nonneg h2 (by linarith : (0 : ℚ) ≤ -(r - q - k))]
  · have hm : 0 ≤ q ^ 3 + (1 - q) ^ 3 := by positivity
    have hc : 1 - q ≤ 1 - r + k := by linarith
    have key : (1 - q) ^ 3 - (1 - q) * (q ^ 3 + (1 - q) ^ 3) = -((1 - q) * q * (2 * q - 1)) := by ring
    have hk : 0 ≤ (1 - q) * q * (2 * q - 1) := mul_nonneg (mul_nonneg h1 (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hc hm]

theorem complete_not_worth (q r k s : ℚ) (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hr : r - q - k ≤ 0) (hs : 0 < s) :
    seqLoss q r k s < compLoss q r k s := by
  have h := bench_gap q r k s
  rw [third_vote_worthless q r k hq hq1 hr] at h
  have hp : 0 < q ^ 2 + (1 - q) ^ 2 := by nlinarith
  nlinarith [mul_pos hs hp]

def blindLoss (q r k s : ℚ) : ℚ :=
  errP q + errS q - max 0 (g r k (massP q) (errP q) + g r k (massS q) (errS q)) + s * (2 * massP q + 3 * massS q)

def blindComp (q r k s : ℚ) : ℚ :=
  errD q + errU q + errS q -
    max 0 (g r k (massD q) (errD q) + g r k (massU q) (errU q) + g r k (massS q) (errS q)) + 3 * s

theorem use_value_seq (q r k s : ℚ) :
    blindLoss q r k s - seqLoss q r k s = voi (g r k (massP q) (errP q)) (g r k (massS q) (errS q)) := by
  unfold blindLoss seqLoss voi; ring

theorem use_value_nonneg (q r k s : ℚ) : seqLoss q r k s ≤ blindLoss q r k s := by
  have := use_value_seq q r k s; have := voi_nonneg (g r k (massP q) (errP q)) (g r k (massS q) (errS q))
  linarith

theorem blind_complete_ge (q r k s : ℚ) (hs : 0 ≤ s) : blindLoss q r k s ≤ blindComp q r k s := by
  have hm := mass_total q
  have hq : 0 ≤ massP q := by rw [massP_eq]; positivity
  have hS : massS q = 1 - massP q := by linarith
  unfold blindLoss blindComp
  rw [hS, massP_split, errP_split, g_add]
  rw [massP_split] at hq
  nlinarith [mul_nonneg hs hq]

theorem model_gD : g (7 / 8) (1 / 25) (massD (3 / 4)) (errD (3 / 4)) = 51 / 3200 := by
  rw [gD_eq]; norm_num
theorem model_gU : g (7 / 8) (1 / 25) (massU (3 / 4)) (errU (3 / 4)) = -181 / 3200 := by
  rw [gU_eq]; norm_num
theorem model_gS : g (7 / 8) (1 / 25) (massS (3 / 4)) (errS (3 / 4)) = 102 / 3200 := by
  rw [gS_eq]; norm_num
theorem model_gP : g (7 / 8) (1 / 25) (massP (3 / 4)) (errP (3 / 4)) = -130 / 3200 := by
  rw [massP_split, errP_split, g_add, model_gD, model_gU]; norm_num

theorem model_pair_share : massP (3 / 4) = 5 / 8 := by rw [massP_eq]; norm_num

theorem model_seq : seqLoss (3 / 4) (7 / 8) (1 / 25) (1 / 100) = ReviewInformation.total 0 1 0 := by
  rw [ReviewInformation.sequential_total]
  unfold seqLoss
  rw [model_gP, model_gS, errP_eq, errS_eq, massP_eq, massS_eq]; norm_num [max_def]

theorem model_comp : compLoss (3 / 4) (7 / 8) (1 / 25) (1 / 100) = ReviewInformation.total 1 1 0 := by
  rw [ReviewInformation.complete_total]
  unfold compLoss
  rw [model_gD, model_gU, model_gS, errD_eq, errU_eq, errS_eq]; norm_num [max_def]

theorem model_gap : seqLoss (3 / 4) (7 / 8) (1 / 25) (1 / 100) - compLoss (3 / 4) (7 / 8) (1 / 25) (1 / 100) =
    31 / 3200 := by
  rw [model_seq, model_comp, ReviewInformation.gain_total]

theorem model_blind : blindLoss (3 / 4) (7 / 8) (1 / 25) (1 / 100) = 9 / 50 := by
  unfold blindLoss
  rw [model_gP, model_gS, errP_eq, errS_eq, massP_eq, massS_eq]; norm_num [max_def]

theorem model_blind_comp : blindComp (3 / 4) (7 / 8) (1 / 25) (1 / 100) = 149 / 800 := by
  unfold blindComp
  rw [model_gD, model_gU, model_gS, errD_eq, errU_eq, errS_eq]; norm_num [max_def]

theorem model_use_value :
    blindLoss (3 / 4) (7 / 8) (1 / 25) (1 / 100) - ReviewInformation.total 1 1 0 = 133 / 3200 := by
  rw [model_blind, ReviewInformation.complete_total]; norm_num

theorem model_blind_err (x : ℚ) (hx : x ≤ 1) :
    ReviewInformation.finalErr 1 x x = 5 / 32 - x / 32 ∧ 1 / 8 ≤ ReviewInformation.finalErr 1 x x := by
  rw [ReviewInformation.finalErr_eq]
  constructor
  · ring
  · linarith

theorem model_use_err : (1 : ℚ) / 8 - ReviewInformation.finalErr 1 1 0 = 5 / 128 := by
  rw [ReviewInformation.complete_err]; norm_num

theorem complete_unordered_hides : ∀ d : Bool, ∀ j : Fin 3, ∃ v v' : Fin 3 → Bool,
    ReviewInformation.maj (v 0) (v 1) (v 2) = d ∧ ReviewInformation.maj (v' 0) (v' 1) (v' 2) = d ∧ v j ≠ v' j := by
  intro d j
  refine ⟨fun _ => d, fun i => if i = j then !d else d, ?_, ?_, ?_⟩ <;> fin_cases j <;> cases d <;> decide

theorem no_check_shows_votes (v1 v2 v3 : Bool) (h : ReviewInformation.divided v1 v2 v3 = false) :
    v1 = ReviewInformation.maj v1 v2 v3 ∧ v2 = ReviewInformation.maj v1 v2 v3 ∧
      v3 = ReviewInformation.maj v1 v2 v3 := by
  revert h; cases v1 <;> cases v2 <;> cases v3 <;> decide

end Lex.VotesForReview
