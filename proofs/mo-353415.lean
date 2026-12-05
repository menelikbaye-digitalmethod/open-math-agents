import OMAStatements.S_mo_353415

/-!
Normalize each slope gap by its value at the parabolic profile. For each gap
length, the sum of the normalized perturbations telescopes to two coordinates.
This bounds the log density above on the polytope and below at a profile with
a smooth depression near the middle.

An affine contraction toward that profile retains at least nine sixteenths of
the mass. Its image lies where the middle coordinate is at least two below
its upper bound, so the mean deficit exceeds one.
-/

namespace Proof_S_mo_353415

open Finset MeasureTheory
open OMA.S_mo_353415 (Delta rho)
abbrev atCoord {n : ℕ} := @OMA.S_mo_353415.ext n

def slope (u : ℕ → ℝ) (k : ℕ) : ℝ := u (k + 1) - u k

def gap (u : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  slope u p.2 - slope u (p.2 + p.1 + 1)

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range (n + 1)).filter fun p => p.2 < n - p.1

lemma mem_pairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs n ↔ p.2 + p.1 + 1 ≤ n := by
  simp only [pairs, mem_filter, mem_product, mem_range]
  omega

lemma rho_eq {n : ℕ} (x : Fin n → ℝ) :
    rho n x = ∏ p ∈ pairs n, gap (atCoord x) p ^ 2 := by
  classical
  unfold rho
  refine Finset.prod_bij' (fun p _ => (p.2 - p.1 - 1, p.1 - 1))
    (fun p _ => (p.2 + 1, p.2 + p.1 + 2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    rw [mem_pairs]
    omega
  · intro p hp
    rw [mem_pairs] at hp
    simp only [mem_filter, mem_product, mem_Icc]
    omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro p hp
    exact Prod.ext (by dsimp; omega) (by dsimp)
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    dsimp [gap, slope]
    rw [show p.1-1+1=p.1 by omega,
      show p.1-1+(p.2-p.1-1)+1=p.2-1 by omega,
      show p.2-1+1=p.2 by omega]

lemma sum_pairs {n : ℕ} (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ pairs n, f p = ∑ d ∈ range n, ∑ k ∈ range (n-d), f (d,k) := by
  classical
  unfold pairs
  rw [Finset.sum_filter, Finset.sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

lemma sum_slopes (u : ℕ → ℝ) (a b : ℕ) :
    ∑ k ∈ range b, slope u (k+a) = u (b+a) - u a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih]
    unfold slope
    rw [show b + 1 + a = b + a + 1 by omega]
    ring

/-- Group equal-length slope differences and telescope each group. -/
lemma sum_gaps {n : ℕ} (u : ℕ → ℝ) (h0 : u 0 = 0) (hN : u (n+1) = 0) :
    ∑ p ∈ pairs n, gap u p / (2 * ((p.1 : ℝ)+1)) =
      ∑ d ∈ range n, (u (d+1) + u (n-d)) / (2 * ((d : ℝ)+1)) := by
  rw [sum_pairs]
  refine sum_congr rfl fun d hd => ?_
  dsimp only [gap]
  rw [← sum_div, sum_sub_distrib]
  rw [show (∑ k ∈ range (n-d), slope u k) =
    ∑ k ∈ range (n-d), slope u (k+0) by simp, sum_slopes, h0]
  simp_rw [show ∀ k : ℕ, k+d+1 = k+(d+1) by omega]
  rw [sum_slopes]
  have hdn : d < n := mem_range.mp hd
  rw [show n-d+(d+1) = n+1 by omega, hN]
  simp [add_comm]

def base (N : ℕ) (k : ℕ) : ℝ := (k : ℝ) * ((N : ℝ) - k)

lemma gap_base (N : ℕ) (p : ℕ × ℕ) :
    gap (base N) p = 2 * ((p.1 : ℝ) + 1) := by
  simp only [gap, slope, base, Nat.cast_add, Nat.cast_one]
  ring

lemma gap_sub (u v : ℕ → ℝ) (p : ℕ × ℕ) :
    gap (fun k => u k - v k) p = gap u p - gap v p := by
  simp only [gap, slope]
  ring

lemma gap_mix (a : ℝ) (u v : ℕ → ℝ) (p : ℕ × ℕ) :
    gap (fun k => (1-a)*u k + a*v k) p =
      (1-a)*gap u p + a*gap v p := by
  simp only [gap, slope]
  ring

lemma ext_zero {n : ℕ} (x : Fin n → ℝ) : atCoord x 0 = 0 := by simp [atCoord, OMA.S_mo_353415.ext]

lemma ext_end {n : ℕ} (x : Fin n → ℝ) : atCoord x (n+1) = 0 := by
  simp [atCoord, OMA.S_mo_353415.ext]

lemma ext_at {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (h₁ : 1 ≤ i) (h₂ : i ≤ n) :
    atCoord x i = x ⟨i-1, by omega⟩ := by simp [atCoord, OMA.S_mo_353415.ext, h₁, h₂]

lemma ext_of_fun {n : ℕ} (u : ℕ → ℝ) (h0 : u 0 = 0) (hN : u (n+1) = 0)
    {k : ℕ} (hk : k ≤ n+1) :
    atCoord (fun i : Fin n => u (i.val+1)) k = u k := by
  by_cases h₁ : 1 ≤ k
  · by_cases h₂ : k ≤ n
    · rw [ext_at _ h₁ h₂]
      congr 1
      dsimp
      omega
    · obtain rfl : k = n+1 := by omega
      rw [ext_end, hN]
  · obtain rfl : k = 0 := by omega
    rw [ext_zero, h0]

lemma ext_mix {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) (k : ℕ) :
    atCoord (fun i => (1-a)*x i + a*y i) k = (1-a)*atCoord x k + a*atCoord y k := by
  by_cases h : 1 ≤ k ∧ k ≤ n <;> simp [atCoord, OMA.S_mo_353415.ext, h]

lemma adj_gap {n : ℕ} (x : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    gap (atCoord x) (0,j-1) = 2 * atCoord x j - atCoord x (j+1) - atCoord x (j-1) := by
  simp only [gap, slope, Nat.add_zero]
  rw [show j-1+1=j by omega]
  ring

lemma gap_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Delta n)
    {p : ℕ × ℕ} (hp : p ∈ pairs n) : 0 ≤ gap (atCoord x) p := by
  rw [mem_pairs] at hp
  have hmono : AntitoneOn (slope (atCoord x)) (Set.Iic n) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Iic
    intro k _ _ hk'
    have hk₁ : k+1 ≤ n := hk'
    have h := hx.2 (k+1) (by omega) (by omega)
    rw [← adj_gap x (show 1 ≤ k+1 by omega)] at h
    simpa [gap] using h
  exact sub_nonneg.mpr (hmono (by simp; omega) (by simpa using hp) (by omega))

lemma rho_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ rho n x := by
  rw [rho_eq]
  exact prod_nonneg fun _ _ => sq_nonneg _

lemma gap_pos_of_rho_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Delta n)
    (hr : 0 < rho n x) {p : ℕ × ℕ} (hp : p ∈ pairs n) :
    0 < gap (atCoord x) p := by
  refine lt_of_le_of_ne (gap_nonneg hx hp) ?_
  intro hz
  apply hr.ne'
  rw [rho_eq]
  exact prod_eq_zero hp (by rw [← hz]; norm_num)


/-- A compactly supported quadratic spline with a bounded second difference. -/
def hinge (t : ℝ) : ℝ := (max t 0)^2

def window (m t : ℝ) : ℝ :=
  hinge (t+2*m) - 2*hinge (t+m) + 2*hinge (t-m) - hinge (t-2*m)

lemma hinge_left {t : ℝ} (h : t ≤ 0) : hinge t = 0 := by
  simp [hinge, max_eq_right h]

lemma hinge_right {t : ℝ} (h : 0 ≤ t) : hinge t = t^2 := by
  simp [hinge, max_eq_left h]

lemma hinge_second (t : ℝ) :
    0 ≤ hinge (t+2) - 2*hinge (t+1) + hinge t ∧
    hinge (t+2) - 2*hinge (t+1) + hinge t ≤ 2 := by
  by_cases h0 : 0 ≤ t
  · rw [hinge_right (by linarith : 0 ≤ t+2), hinge_right (by linarith : 0 ≤ t+1),
      hinge_right h0]
    constructor <;> nlinarith
  by_cases h2 : t+2 ≤ 0
  · rw [hinge_left h2, hinge_left (by linarith : t+1 ≤ 0), hinge_left (by linarith : t ≤ 0)]
    norm_num
  by_cases h1 : t+1 ≤ 0
  · rw [hinge_right (le_of_not_ge h2), hinge_left h1, hinge_left (by linarith : t ≤ 0)]
    constructor
    · nlinarith [sq_nonneg (t+2)]
    · nlinarith [mul_nonneg (show 0 ≤ t+2 by linarith) (show 0 ≤ 1-(t+2) by linarith)]
  · rw [hinge_right (le_of_not_ge h2), hinge_right (le_of_not_ge h1),
      hinge_left (le_of_not_ge h0)]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ -t by linarith) (show 0 ≤ 1+t by linarith)]
    · nlinarith [sq_nonneg t]

lemma window_left {m t : ℝ} (hm : 0 ≤ m) (ht : t ≤ -2*m) : window m t = 0 := by
  unfold window
  rw [hinge_left (by linarith : t+2*m ≤ 0), hinge_left (by linarith : t+m ≤ 0),
    hinge_left (by linarith : t-m ≤ 0), hinge_left (by linarith : t-2*m ≤ 0)]
  ring

lemma window_right {m t : ℝ} (hm : 0 ≤ m) (ht : 2*m ≤ t) : window m t = 0 := by
  unfold window
  rw [hinge_right (by linarith : 0 ≤ t+2*m), hinge_right (by linarith : 0 ≤ t+m),
    hinge_right (by linarith : 0 ≤ t-m), hinge_right (by linarith : 0 ≤ t-2*m)]
  ring

lemma window_middle {m t : ℝ} (hm : 0 ≤ m) (hleft : -m ≤ t) (hright : t ≤ m) :
    window m t = 2*m^2-t^2 := by
  unfold window
  rw [hinge_right (by linarith : 0 ≤ t+2*m), hinge_right (by linarith : 0 ≤ t+m),
    hinge_left (by linarith : t-m ≤ 0), hinge_left (by linarith : t-2*m ≤ 0)]
  ring

lemma window_bounds {m t : ℝ} (hm : 0 ≤ m) : 0 ≤ window m t ∧ window m t ≤ 2*m^2 := by
  by_cases hl : t ≤ -2*m
  · rw [window_left hm hl]
    constructor <;> positivity
  by_cases hr : 2*m ≤ t
  · rw [window_right hm hr]
    constructor <;> positivity
  by_cases hl' : t ≤ -m
  · have heq : window m t = (t+2*m)^2 := by
      unfold window
      rw [hinge_right (by linarith : 0 ≤ t+2*m), hinge_left (by linarith : t+m ≤ 0),
        hinge_left (by linarith : t-m ≤ 0), hinge_left (by linarith : t-2*m ≤ 0)]
      ring
    rw [heq]
    constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ -t-m by linarith) (show 0 ≤ t+3*m by linarith),
        sq_nonneg m]
  by_cases hr' : m ≤ t
  · have heq : window m t = (t-2*m)^2 := by
      unfold window
      rw [hinge_right (by linarith : 0 ≤ t+2*m), hinge_right (by linarith : 0 ≤ t+m),
        hinge_right (by linarith : 0 ≤ t-m), hinge_left (by linarith : t-2*m ≤ 0)]
      ring
    rw [heq]
    constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ t-m by linarith) (show 0 ≤ 3*m-t by linarith),
        sq_nonneg m]
  rw [window_middle hm (le_of_not_ge hl') (le_of_not_ge hr')]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ m-t by linarith) (show 0 ≤ m+t by linarith), sq_nonneg m]
  · nlinarith [sq_nonneg t]

lemma window_second (m t : ℝ) : |window m (t+2) - 2*window m (t+1) + window m t| ≤ 12 := by
  obtain ⟨h₁, h₂⟩ := hinge_second (t+2*m)
  obtain ⟨h₃, h₄⟩ := hinge_second (t+m)
  obtain ⟨h₅, h₆⟩ := hinge_second (t-m)
  obtain ⟨h₇, h₈⟩ := hinge_second (t-2*m)
  have hnorm : ∀ c : ℝ, t+2+c = t+c+2 ∧ t+1+c = t+c+1 := fun c => ⟨by ring, by ring⟩
  have hnorm' : ∀ c : ℝ, t+2-c = t-c+2 ∧ t+1-c = t-c+1 := fun c => ⟨by ring, by ring⟩
  rw [abs_le]
  unfold window
  rw [(hnorm _).1, (hnorm _).1, (hnorm' _).1, (hnorm' _).1,
    (hnorm _).2, (hnorm _).2, (hnorm' _).2, (hnorm' _).2]
  constructor <;> linarith

lemma slope_bound_dist (u : ℕ → ℝ) {C : ℝ}
    (h : ∀ k, |slope u (k+1) - slope u k| ≤ C) (k d : ℕ) :
    |slope u k - slope u (k+d)| ≤ (d : ℝ)*C := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
    have hh : |slope u (k+d) - slope u (k+d+1)| ≤ C := by
      rw [abs_sub_comm]
      exact h (k+d)
    refine le_trans ?_ (add_le_add ih hh)
    rw [show slope u k - slope u (k+d+1) =
      (slope u k - slope u (k+d)) + (slope u (k+d) - slope u (k+d+1)) by ring]
    exact abs_add_le _ _


def gapUnit (p : ℕ × ℕ) : ℝ := 2*((p.1 : ℝ)+1)

lemma gapUnit_pos (p : ℕ × ℕ) : 0 < gapUnit p := by
  unfold gapUnit
  positivity

noncomputable def relGap (u : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := gap u p / gapUnit p

noncomputable def score (n : ℕ) (u : ℕ → ℝ) : ℝ := ∑ p ∈ pairs n, Real.log (relGap u p)

lemma rel_base (N : ℕ) (p : ℕ × ℕ) : relGap (base N) p = 1 := by
  unfold relGap
  rw [gap_base]
  exact div_self (gapUnit_pos p).ne'

lemma rel_sub (u v : ℕ → ℝ) (p : ℕ × ℕ) :
    relGap (fun k => u k - v k) p = relGap u p - relGap v p := by
  simp [relGap, gap_sub, sub_div]

lemma rel_mix (a : ℝ) (u v : ℕ → ℝ) (p : ℕ × ℕ) :
    relGap (fun k => (1-a)*u k + a*v k) p = (1-a)*relGap u p + a*relGap v p := by
  simp [relGap, gap_mix, add_div, mul_div_assoc]

lemma sum_rel {n : ℕ} (u : ℕ → ℝ) (h₀ : u 0 = 0) (hN : u (n+1) = 0) :
    ∑ p ∈ pairs n, relGap u p =
      ∑ d ∈ range n, (u (d+1) + u (n-d)) / (2 * ((d : ℝ)+1)) :=
  sum_gaps u h₀ hN

lemma score_upper {n : ℕ} (u : ℕ → ℝ) (h₀ : u 0 = 0) (hN : u (n+1) = 0)
    (hu : ∀ k, 1 ≤ k → k ≤ n → u k ≤ base (n+1) k + 1)
    (hp : ∀ p ∈ pairs n, 0 < relGap u p) : score n u ≤ n := by
  let w : ℕ → ℝ := fun k => u k - base (n+1) k
  have h₀w : w 0 = 0 := by simp [w, base, h₀]
  have hNw : w (n+1) = 0 := by simp [w, base, hN]
  calc
    score n u ≤ ∑ p ∈ pairs n, relGap w p := by
      apply sum_le_sum
      intro p hp'
      dsimp [w]
      rw [rel_sub, rel_base]
      exact Real.log_le_sub_one_of_pos (hp p hp')
    _ = ∑ d ∈ range n, (w (d+1) + w (n-d)) / (2 * ((d : ℝ)+1)) :=
      sum_rel w h₀w hNw
    _ ≤ ∑ _ ∈ range n, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd' := mem_range.mp hd
      have h₁ : w (d+1) ≤ 1 := by
        dsimp [w]
        linarith [hu (d+1) (by omega) (by omega)]
      have h₂ : w (n-d) ≤ 1 := by
        dsimp [w]
        linarith [hu (n-d) (by omega) (by omega)]
      apply (div_le_iff₀ (by positivity)).2
      linarith [show (0 : ℝ) ≤ d by positivity]
    _ = n := by simp

lemma log_near_one {t : ℝ} (ht : |t| ≤ 1/2) :
    t - 2*t^2 ≤ Real.log (1+t) := by
  have h := abs_le.mp ht
  have hp : 0 < 1+t := by linarith [h.1]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hlog
  have hbound : (t-2*t^2)*(1+t) ≤ (1+t)-1 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*t by linarith [h.1])]
  have hquot : t-2*t^2 ≤ ((1+t)-1)/(1+t) := (le_div_iff₀ hp).2 hbound
  have heq : ((1+t)-1)/(1+t) = 1-(1+t)⁻¹ := by
    field_simp
  linarith

lemma card_pairs_le (n : ℕ) : ((pairs n).card : ℝ) ≤ ((n : ℝ)+1)^2 := by
  have h := card_filter_le (range n ×ˢ range (n+1)) (fun (p : ℕ × ℕ) => p.2 < n - p.1)
  simp only [card_product, card_range] at h
  have hc : (pairs n).card ≤ n * (n+1) := h
  have hc' : ((pairs n).card : ℝ) ≤ (n : ℝ)*((n : ℝ)+1) := by exact_mod_cast hc
  nlinarith [show 0 ≤ (n : ℝ) by positivity]

lemma score_lower {n : ℕ} (v : ℕ → ℝ) {e : ℝ} (he : e ≤ 1/2)
    (hv : ∀ p ∈ pairs n, |relGap v p| ≤ e) :
    -(∑ p ∈ pairs n, relGap v p) - 2*((n : ℝ)+1)^2*e^2 ≤
      score n (fun k => base (n+1) k - v k) := by
  have hsum : ∑ p ∈ pairs n, (-relGap v p - 2*e^2) ≤
      score n (fun k => base (n+1) k - v k) := by
    apply sum_le_sum
    intro p hp
    rw [rel_sub, rel_base, sub_eq_add_neg]
    have h₁ := log_near_one (t := -relGap v p) (by rw [abs_neg]; exact (hv p hp).trans he)
    have h₂ : (relGap v p)^2 ≤ e^2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv p hp) 2
    rw [show 1 - relGap v p = 1 + -relGap v p by ring]
    nlinarith
  simp only [sum_sub_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul] at hsum
  have hc := mul_le_mul_of_nonneg_right (card_pairs_le n) (show 0 ≤ 2*e^2 by positivity)
  nlinarith only [hc, hsum]

lemma score_mix {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (u v : ℕ → ℝ)
    (hu : ∀ p ∈ pairs n, 0 < relGap u p) (hv : ∀ p ∈ pairs n, 0 < relGap v p) :
    (1-a)*score n u + a*score n v ≤ score n (fun k => (1-a)*u k+a*v k) := by
  unfold score
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [rel_mix]
  have hh := strictConcaveOn_log_Ioi.concaveOn.2 (hu p hp) (hv p hp)
    (show 0 ≤ 1-a by linarith) ha (show 1-a+a=1 by ring)
  simpa only [smul_eq_mul] using hh

lemma rho_eq_score {n : ℕ} (x : Fin n → ℝ)
    (hp : ∀ p ∈ pairs n, 0 < relGap (atCoord x) p) :
    rho n x = (∏ p ∈ pairs n, gapUnit p ^ 2) * Real.exp (2*score n (atCoord x)) := by
  rw [rho_eq]
  unfold score
  rw [mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp'
  rw [two_mul, Real.exp_add, Real.exp_log (hp p hp')]
  unfold relGap
  field_simp [(gapUnit_pos p).ne']


private lemma scale_exists : ∃ m : ℕ, m = 10^18 := ⟨10^18, rfl⟩

-- Keep the dimension symbolic during elaboration of finite sums and integrals.
noncomputable def scale : ℕ := Classical.choose scale_exists
lemma scale_value : scale = 10^18 := Classical.choose_spec scale_exists

noncomputable def dimension : ℕ := 2000*scale-1
noncomputable def center : ℕ := 1000*scale

noncomputable def fraction : ℝ := 1/(100*((dimension : ℝ)+1))
noncomputable def depth : ℝ := 200*((dimension : ℝ)+1)
noncomputable def errorBound : ℝ := 1/10^11

lemma scale_pos : 0 < scale := by norm_num [scale_value]
lemma fraction_pos : 0 < fraction := by unfold fraction; positivity
lemma fraction_le_one : fraction ≤ 1 := by norm_num [fraction, dimension, scale_value]
lemma depth_pos : 0 < depth := by unfold depth; positivity
lemma fraction_depth : fraction * depth = 2 := by
  unfold fraction depth
  field_simp
  ring
lemma dimension_eq : dimension + 1 = 2000*scale := by norm_num [dimension, scale_value]
lemma center_bounds : 1 ≤ center ∧ center ≤ dimension := by
  norm_num [center, dimension, scale_value]

noncomputable def offset (k : ℕ) : ℝ :=
  (depth/(2*(scale : ℝ)^2))*window scale ((k : ℝ)-center)

lemma offset_bounds (k : ℕ) : 0 ≤ offset k ∧ offset k ≤ depth := by
  have hd := depth_pos
  have hm : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have hb := window_bounds (m := (scale : ℝ)) (t := (k : ℝ)-center) hm.le
  unfold offset
  constructor
  · exact mul_nonneg (by positivity) hb.1
  · calc
      _ ≤ (depth/(2*(scale : ℝ)^2))*(2*(scale : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = depth := div_mul_cancel₀ _ (by positivity)

lemma offset_zero_outside {k : ℕ} (hk : k ≤ 998*scale ∨ 1002*scale ≤ k) :
    offset k = 0 := by
  unfold offset
  have hm : 0 ≤ (scale : ℝ) := by positivity
  rcases hk with hl|hr
  · have hl' : (k : ℝ) ≤ 998*(scale : ℝ) := by exact_mod_cast hl
    rw [window_left hm (by push_cast [center]; linarith), mul_zero]
  · have hr' : 1002*(scale : ℝ) ≤ k := by exact_mod_cast hr
    rw [window_right hm (by push_cast [center]; linarith), mul_zero]

lemma offset_zero : offset 0 = 0 := offset_zero_outside (Or.inl (Nat.zero_le _))

lemma offset_end : offset (dimension+1) = 0 := by
  apply offset_zero_outside
  right
  rw [dimension_eq]
  omega

lemma offset_center : offset center = depth := by
  have hm : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  unfold offset
  rw [sub_self, window_middle hm.le (neg_nonpos.mpr hm.le) hm.le]
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact div_mul_cancel₀ _ (by positivity)

lemma offset_second (k : ℕ) :
    |slope offset (k+1) - slope offset k| ≤ 6*depth/(scale : ℝ)^2 := by
  have hd := depth_pos
  have hm : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  have h := window_second (scale : ℝ) ((k : ℝ)-center)
  have heq : slope offset (k+1) - slope offset k =
      (depth/(2*(scale : ℝ)^2)) *
        (window (scale : ℝ) ((k : ℝ)-center+2) -
          2*window (scale : ℝ) ((k : ℝ)-center+1) + window (scale : ℝ) ((k : ℝ)-center)) := by
    unfold slope offset
    push_cast
    rw [show (k : ℝ)+1+1-(center : ℝ) = (k : ℝ)-center+2 by ring,
        show (k : ℝ)+1-(center : ℝ) = (k : ℝ)-center+1 by ring]
    ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ depth / (2 * (scale : ℝ)^2))]
  calc
    _ ≤ depth/(2*(scale : ℝ)^2)*12 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma rel_offset_bound (p : ℕ × ℕ) : |relGap offset p| ≤ errorBound := by
  have h := slope_bound_dist offset offset_second p.2 (p.1+1)
  unfold relGap
  rw [abs_div, abs_of_pos (gapUnit_pos p)]
  apply (div_le_iff₀ (gapUnit_pos p)).2
  refine h.trans ?_
  simp only [gapUnit, Nat.cast_add, Nat.cast_one]
  have hn : 6*depth/(scale : ℝ)^2 ≤ errorBound*2 := by
    norm_num [depth, errorBound, dimension, scale_value]
  calc
    ((p.1 : ℝ)+1) * (6*depth/(scale : ℝ)^2) ≤
        ((p.1 : ℝ)+1)*(errorBound*2) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

lemma rel_offset_sum : ∑ p ∈ pairs dimension, relGap offset p ≤ depth/100 := by
  rw [sum_rel offset offset_zero offset_end]
  let s := ((range dimension).filter fun d => 998*scale ≤ d+1 ∧ d+1 ≤ 1002*scale)
  let f : ℕ → ℝ := fun d => (offset (d+1) + offset (dimension-d))/(2*((d : ℝ)+1))
  have hcut : ∑ d ∈ range dimension, f d = ∑ d ∈ s, f d := by
    rw [show s = (range dimension).filter _ by rfl, Finset.sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases hs : 998*scale ≤ d+1 ∧ d+1 ≤ 1002*scale
    · rw [if_pos hs]
    rw [if_neg hs]
    have hd' := mem_range.mp hd
    have hdN := dimension_eq
    have h₁ : d+1 ≤ 998*scale ∨ 1002*scale ≤ d+1 := by omega
    have h₂ : dimension-d ≤ 998*scale ∨ 1002*scale ≤ dimension-d := by omega
    simp [f, offset_zero_outside h₁, offset_zero_outside h₂]
  have hc : s.card ≤ 5*scale := by
    have hsub : s ⊆ Icc (998*scale-1) (1002*scale-1) := by
      intro d hd
      have h := (mem_filter.mp hd).2
      rw [mem_Icc]
      omega
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    have := scale_pos
    omega
  change ∑ d ∈ range dimension, f d ≤ _
  rw [hcut]
  calc
    _ ≤ ∑ _ ∈ s, depth/(500*(scale : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hs := (mem_filter.mp hd).2
      have hh : 998* (scale : ℝ) ≤ (d : ℝ)+1 := by exact_mod_cast hs.1
      have hm : (0 : ℝ) < scale := by exact_mod_cast scale_pos
      have hD := depth_pos
      have hn := add_le_add (offset_bounds (d+1)).2 (offset_bounds (dimension-d)).2
      dsimp [f]
      calc
        _ ≤ (2*depth)/(2*((d : ℝ)+1)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (2*depth)/(2*(500*(scale : ℝ))) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith
        _ = _ := by ring
    _ ≤ (5*(scale : ℝ))*(depth/(500*(scale : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by have := depth_pos; positivity)
    _ = depth/100 := by
      have hm : (0 : ℝ) < scale := by exact_mod_cast scale_pos
      field_simp
      ring

noncomputable def profile (k : ℕ) : ℝ := base (dimension+1) k - offset k
noncomputable def target (i : Fin dimension) : ℝ := profile (i.val+1)

lemma target_ext {k : ℕ} (hk : k ≤ dimension+1) : atCoord target k = profile k := by
  apply ext_of_fun profile _ _ hk
  · simp [profile, base, offset_zero]
  · simp [profile, base, offset_end]

lemma gap_profile_pos (p : ℕ × ℕ) : 0 < relGap profile p := by
  have h := (abs_le.mp (rel_offset_bound p)).2
  have he : errorBound < 1 := by norm_num [errorBound]
  unfold profile
  rw [rel_sub, rel_base]
  linarith

lemma rel_target_eq {p : ℕ × ℕ} (hp : p ∈ pairs dimension) :
    relGap (atCoord target) p = relGap profile p := by
  rw [mem_pairs] at hp
  unfold relGap gap slope
  rw [target_ext (by omega), target_ext (by omega), target_ext (by omega), target_ext (by omega)]

lemma target_bounds (i : Fin dimension) :
    0 ≤ target i ∧ target i ≤ base (dimension+1) (i.val+1) + 1 := by
  change 0 ≤ base (dimension+1) (i.val+1) - offset (i.val+1) ∧ _
  have hi := i.isLt
  have hI : ((i.val : ℝ)+1) ≤ (dimension : ℝ) := by
    exact_mod_cast (show i.val+1 ≤ dimension by omega)
  have hb := offset_bounds (i.val+1)
  constructor
  · by_cases hk : i.val+1 ≤ 998*scale ∨ 1002*scale ≤ i.val+1
    · rw [offset_zero_outside hk, sub_zero]
      unfold base
      push_cast
      exact mul_nonneg (by positivity) (by linarith)
    · have hlo : 998*(scale : ℝ) ≤ (i.val : ℝ)+1 := by
        have hh : 998*scale ≤ i.val+1 := by omega
        exact_mod_cast hh
      have hhi : (i.val : ℝ)+1 ≤ 1002*(scale : ℝ) := by
        have hh : i.val+1 ≤ 1002*scale := by omega
        exact_mod_cast hh
      have hN : ((dimension : ℝ)+1) = 2000*(scale : ℝ) := by exact_mod_cast dimension_eq
      unfold base
      push_cast
      have hsize : depth ≤ (998*(scale : ℝ))^2 := by norm_num [depth, dimension, scale_value]
      have hprod : (998*(scale : ℝ))^2 ≤
          ((i.val : ℝ)+1)*((dimension : ℝ)+1-((i.val : ℝ)+1)) := by
        rw [pow_two]
        apply mul_le_mul hlo (by linarith) (by positivity) (by positivity)
      linarith
  · dsimp [target, profile]
    linarith [hb.1]

lemma base_coord {n : ℕ} (i : Fin n) :
    base (n+1) (i.val+1) = ((i.val : ℝ)+1)*((n : ℝ)-i.val) := by
  unfold base
  push_cast
  ring

lemma target_mem : target ∈ Delta dimension := by
  constructor
  · intro i
    simpa only [base_coord] using target_bounds i
  · intro j h₁ h₂
    rw [← adj_gap target h₁]
    have hp : (0,j-1) ∈ pairs dimension := mem_pairs.mpr (by dsimp; omega)
    have h := gap_profile_pos (0,j-1)
    rw [← rel_target_eq hp] at h
    exact ((div_pos_iff_of_pos_right (gapUnit_pos _)).mp h).le

lemma score_target :
    -(depth/100) - 2*((dimension : ℝ)+1)^2*errorBound^2 ≤ score dimension (atCoord target) := by
  have hs := score_lower (n := dimension) offset (e := errorBound) (by norm_num [errorBound])
    (fun p _ => rel_offset_bound p)
  have heq : score dimension (atCoord target) = score dimension profile := by
    apply sum_congr rfl
    intro p hp
    rw [rel_target_eq hp]
  rw [heq]
  change _ ≤ score dimension profile at hs
  linarith only [hs, rel_offset_sum]


def cap {n : ℕ} (i : Fin n) : ℝ := base (n+1) (i.val+1) + 1

lemma coord_le_cap {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Delta n) (i : Fin n) :
    x i ≤ cap i := by
  simpa only [cap, base_coord] using (hx.1 i).2

lemma ext_le_base {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Delta n)
    (k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ n) :
    atCoord x k ≤ base (n+1) k + 1 := by
  rw [ext_at x h₁ h₂]
  have h := coord_le_cap hx ⟨k-1, by omega⟩
  simpa only [cap, show k-1+1=k by omega] using h

def mix {n : ℕ} (a : ℝ) (y x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1-a)*x i+a*y i

lemma gap_ext_mix {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) (p : ℕ × ℕ) :
    gap (atCoord (mix a y x)) p =
      (1-a)*gap (atCoord x) p+a*gap (atCoord y) p := by
  have h : atCoord (mix a y x) =
      fun k => (1-a)*atCoord x k + a*atCoord y k := funext (ext_mix a x y)
  rw [h, gap_mix]

lemma mix_mem {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {x y : Fin n → ℝ} (hx : x ∈ Delta n) (hy : y ∈ Delta n) :
    mix a y x ∈ Delta n := by
  have h₀ : 0 ≤ 1-a := by linarith
  constructor
  · intro i
    have hx' := hx.1 i
    have hy' := hy.1 i
    constructor
    · exact add_nonneg (mul_nonneg h₀ hx'.1) (mul_nonneg ha hy'.1)
    · have h := add_le_add (mul_le_mul_of_nonneg_left hx'.2 h₀)
        (mul_le_mul_of_nonneg_left hy'.2 ha)
      dsimp [mix]
      linarith
  · intro j hj hj'
    rw [← adj_gap _ hj, gap_ext_mix]
    exact add_nonneg
      (mul_nonneg h₀ (by rw [adj_gap _ hj]; exact hx.2 _ hj hj'))
      (mul_nonneg ha (by rw [adj_gap _ hj]; exact hy.2 _ hj hj'))

noncomputable def shrink : (Fin dimension → ℝ) → (Fin dimension → ℝ) :=
  mix fraction target

lemma shrink_mem {x : Fin dimension → ℝ} (hx : x ∈ Delta dimension) :
    shrink x ∈ Delta dimension := mix_mem fraction_pos.le fraction_le_one hx target_mem

noncomputable def middle : Fin dimension := ⟨center-1, by have := center_bounds; omega⟩

lemma shrink_middle {x : Fin dimension → ℝ} (hx : x ∈ Delta dimension) :
    2 ≤ cap middle - shrink x middle := by
  have heq : (middle.val+1) = center := by
    have := center_bounds
    dsimp [middle]
    omega
  have ht : target middle = cap middle - (depth+1) := by
    simp only [target, profile, cap, heq, offset_center]
    ring
  have h := mul_le_mul_of_nonneg_left (coord_le_cap hx middle)
    (show 0 ≤ 1-fraction by linarith [fraction_le_one])
  change 2 ≤ cap middle - ((1-fraction)*x middle+fraction*target middle)
  rw [ht]
  nlinarith only [h, fraction_depth, fraction_pos]

lemma density_shrink {x : Fin dimension → ℝ} (hx : x ∈ Delta dimension) :
    (3/4:ℝ)*rho dimension x ≤ rho dimension (shrink x) := by
  by_cases hr : 0 < rho dimension x
  swap
  · have hz := le_antisymm (le_of_not_gt hr) (rho_nonneg x)
    rw [hz, mul_zero]
    exact rho_nonneg _
  have hxg : ∀ p ∈ pairs dimension, 0 < relGap (atCoord x) p := by
    intro p hp
    exact div_pos (gap_pos_of_rho_pos hx hr hp) (gapUnit_pos p)
  have hyg : ∀ p ∈ pairs dimension, 0 < relGap (atCoord target) p := by
    intro p hp
    rw [rel_target_eq hp]
    exact gap_profile_pos _
  have hfun : atCoord (shrink x) =
      fun k => (1-fraction)*atCoord x k + fraction*atCoord target k :=
    funext (ext_mix fraction x target)
  have hmg : ∀ p ∈ pairs dimension, 0 < relGap (atCoord (shrink x)) p := by
    intro p hp
    rw [hfun, rel_mix]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith [fraction_le_one]) (hxg p hp).le)
      (mul_pos fraction_pos (hyg p hp))
  have hs := score_mix fraction_pos.le fraction_le_one (atCoord x) (atCoord target) hxg hyg
  rw [← hfun] at hs
  have hu := score_upper (atCoord x) (ext_zero x) (ext_end x) (ext_le_base hx) hxg
  have hbound : fraction * ((dimension : ℝ) + depth/100 +
      2*((dimension : ℝ)+1)^2*errorBound^2) ≤ 1/8 := by
    norm_num [fraction, dimension, scale_value, depth, errorBound]
  have hdiff := mul_le_mul_of_nonneg_left
    (show score dimension (atCoord x) - score dimension (atCoord target) ≤
      (dimension : ℝ)+depth/100+2*((dimension : ℝ)+1)^2*errorBound^2 by
        linarith only [hu, score_target]) fraction_pos.le
  have hexp : Real.exp (2*score dimension (atCoord x)) * (3/4) ≤
      Real.exp (2*score dimension (atCoord (shrink x))) := by
    have he : (3/4 : ℝ) ≤ Real.exp (-(1/4)) := by
      linarith only [Real.add_one_le_exp (-(1/4:ℝ))]
    calc
      _ ≤ Real.exp (2*score dimension (atCoord x))*Real.exp (-(1/4)) :=
        mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
      _ = Real.exp (2*score dimension (atCoord x) - 1/4) := by
        rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hs, hdiff, hbound])
  rw [rho_eq_score x hxg, rho_eq_score _ hmg]
  rw [show ∀ B E : ℝ, (3/4)* (B * E) = B * (E * (3/4)) by intros; ring]
  exact mul_le_mul_of_nonneg_left hexp (prod_nonneg fun _ _ => sq_nonneg _)

lemma continuous_ext {n : ℕ} (k : ℕ) : Continuous (fun x : Fin n → ℝ => atCoord x k) := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · simpa [atCoord, OMA.S_mo_353415.ext, h] using
      (continuous_apply (⟨k-1, by omega⟩ : Fin n))
  · simpa [atCoord, OMA.S_mo_353415.ext, h] using
      (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))

lemma continuous_gap (n : ℕ) (p : ℕ × ℕ) :
    Continuous (fun x : Fin n → ℝ => gap (atCoord x) p) :=
  ((continuous_ext _).sub (continuous_ext _)).sub
    ((continuous_ext _).sub (continuous_ext _))

lemma continuous_rho (n : ℕ) : Continuous (rho n) := by
  rw [show rho n = (fun x => ∏ p ∈ pairs n, gap (atCoord x) p ^ 2) from
    funext rho_eq]
  exact continuous_finsetProd _ fun p _ => (continuous_gap n p).pow 2

lemma isCompact_delta (n : ℕ) : IsCompact (Delta n) := by
  let box := Set.Icc (0 : Fin n → ℝ) (cap : Fin n → ℝ)
  let linear := fun j : ℕ => {x : Fin n → ℝ |
    0 ≤ 2*atCoord x j - atCoord x (j+1) - atCoord x (j-1)}
  have heq : Delta n =
      box ∩ ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ n), linear j := by
    ext x
    simp only [Delta, box, linear, cap, base_coord, Set.mem_inter_iff, Set.mem_Icc,
      Pi.le_def, Pi.zero_apply, Set.mem_iInter, Set.mem_ofPred_eq, atCoord, forall_and]
  rw [heq]
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := cap)).of_isClosed_subset
    (isClosed_Icc.inter ?_) Set.inter_subset_left
  refine isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const
    (((continuous_const.mul (continuous_ext j)).sub (continuous_ext (j+1))).sub
      (continuous_ext (j-1)))

lemma mass_pos (n : ℕ) : 0 < ∫ x in Delta n, rho n x := by
  let U := (⋂ i : Fin n, {x : Fin n → ℝ | 0 < x i ∧ x i < cap i}) ∩
    ⋂ p ∈ pairs n, {x : Fin n → ℝ | 0 < gap (atCoord x) p}
  have hopen : IsOpen U := by
    apply IsOpen.inter
    · apply isOpen_iInter_of_finite
      intro i
      exact (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
    · exact isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (continuous_gap n p)
  let b : Fin n → ℝ := fun i => base (n+1) (i.val+1)
  have hb : b ∈ U := by
    refine ⟨Set.mem_iInter.mpr ?_, Set.mem_iInter.mpr ?_⟩
    · intro i
      have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
      change 0 < b i ∧ b i < cap i
      constructor
      · rw [show b i = _ from base_coord i]
        exact mul_pos (by positivity) (by linarith)
      · show b i < b i + 1
        linarith
    · intro p
      apply Set.mem_iInter.mpr
      intro hp
      have h := mem_pairs.mp hp
      have hbase {k : ℕ} (hk : k ≤ n+1) : atCoord b k = base (n+1) k :=
        ext_of_fun _ (by simp [base]) (by simp [base]) hk
      change 0 < gap (atCoord b) p
      have heq : gap (atCoord b) p = gap (base (n+1)) p := by
        unfold gap slope
        rw [hbase (by omega), hbase (by omega), hbase (by omega), hbase (by omega)]
      rw [heq, gap_base]
      positivity
  have hsub : U ⊆ Function.support (rho n) ∩ Delta n := by
    intro x hx
    have hcoords (i : Fin n) : 0 < x i ∧ x i < cap i := Set.mem_iInter.mp hx.1 i
    have hgaps (p : ℕ × ℕ) (hp : p ∈ pairs n) : 0 < gap (atCoord x) p :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 p) hp
    constructor
    · apply ne_of_gt
      rw [rho_eq]
      exact prod_pos fun p hp => pow_pos (hgaps p hp) _
    · constructor
      · intro i
        refine ⟨(hcoords i).1.le, ?_⟩
        simpa only [cap, base_coord] using (hcoords i).2.le
      · intro j h₁ h₂
        rw [← adj_gap x h₁]
        exact (hgaps (0,j-1) (mem_pairs.mpr (by dsimp; omega))).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (rho_nonneg (n := n)))
    ((continuous_rho n).continuousOn.integrableOn_compact (isCompact_delta n))).mpr
  exact (hopen.measure_pos volume ⟨b, hb⟩).trans_le (measure_mono hsub)

lemma continuous_mix {n : ℕ} (a : ℝ) (y : Fin n → ℝ) : Continuous (mix a y) := by
  apply continuous_pi
  intro i
  exact (continuous_const.mul (continuous_apply i)).add continuous_const

lemma integral_image_mix {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    {a : ℝ} (ha : a < 1) (y : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ) :
    (∫ x in mix a y '' S, g x) = ∫ x in S, (1-a)^n * g (mix a y x) := by
  let E := Fin n → ℝ
  let L : E →L[ℝ] E := (1-a) • ContinuousLinearMap.id ℝ E
  have hder (x : E) : HasFDerivWithinAt (mix a y) L S x := by
    exact (L.hasFDerivAt.add_const (a • y)).hasFDerivWithinAt
  have hinj : Set.InjOn (mix a y) S := by
    intro x _ z _ h
    funext i
    have hi := congrFun h i
    simp only [mix] at hi
    have hpos : 0 < 1-a := by linarith
    apply (mul_right_inj' hpos.ne').mp
    linarith
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS (fun x _ => hder x) hinj g]
  have hdet : L.det = (1-a)^n := by
    change LinearMap.det ((1-a) • LinearMap.id (R := ℝ) (M := E)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
  simp only [hdet, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1-a) _), smul_eq_mul]

lemma jacobian_bound : (3/4:ℝ) ≤ (1-fraction)^dimension := by
  have hb := one_add_mul_le_pow (a := -fraction) (by linarith [fraction_le_one]) dimension
  rw [← sub_eq_add_neg] at hb
  refine le_trans ?_ hb
  norm_num [fraction, dimension, scale_value]

lemma middle_moment :
    (∫ x in Delta dimension, x middle * rho dimension x) <
    base (dimension+1) (middle.val+1) * (∫ x in Delta dimension, rho dimension x) := by
  let S := Delta dimension
  let A := shrink '' S
  let f := rho dimension
  let d := fun x : Fin dimension → ℝ => (cap middle - x middle)*f x
  have hS : IsCompact S := isCompact_delta _
  have hSc : MeasurableSet S := hS.measurableSet
  have hT : Continuous shrink := continuous_mix _ _
  have hA : IsCompact A := hS.image hT
  have hAs : A ⊆ S := by rintro x ⟨y,hy,rfl⟩; exact shrink_mem hy
  have hf : Continuous f := continuous_rho _
  have hd : Continuous d := (continuous_const.sub (continuous_apply _)).mul hf
  have hiS := hf.continuousOn.integrableOn_compact (μ := volume) hS
  have hid := hd.continuousOn.integrableOn_compact (μ := volume) hS
  have hm : (0:ℝ) < ∫ x in S, f x := mass_pos dimension
  have hmass : (9/16:ℝ)*(∫ x in S, f x) ≤ ∫ x in A, f x := by
    change _ ≤ ∫ x in mix fraction target '' S, f x
    rw [integral_image_mix hSc (lt_of_le_of_ne fraction_le_one (by norm_num [fraction, dimension, scale_value]))]
    rw [← integral_const_mul]
    apply setIntegral_mono_on
    · exact hiS.const_mul _
    · exact ((hf.comp hT).const_mul _).continuousOn.integrableOn_compact hS
    · exact hSc
    · intro x hx
      have h₁ := density_shrink hx
      have h₂ := mul_le_mul_of_nonneg_right jacobian_bound (rho_nonneg (shrink x))
      have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 3/4 by norm_num)
      change (9/16:ℝ)*rho dimension x ≤ (1-fraction)^dimension*rho dimension (shrink x)
      linarith only [h₂, h₃]
  have htail : (2:ℝ)*(∫ x in A, f x) ≤ ∫ x in S, d x := by
    calc
      _ = ∫ x in A, (2:ℝ)*f x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in A, d x := by
        apply setIntegral_mono_on
        · exact (hf.const_mul _).continuousOn.integrableOn_compact hA
        · exact hd.continuousOn.integrableOn_compact hA
        · exact hA.measurableSet
        · rintro x ⟨y,hy,rfl⟩
          exact mul_le_mul_of_nonneg_right (shrink_middle hy) (rho_nonneg _)
      _ ≤ ∫ x in S, d x := by
        apply setIntegral_mono_set hid
        · filter_upwards [ae_restrict_mem hSc] with x hx
          exact mul_nonneg (sub_nonneg.mpr (coord_le_cap hx _)) (rho_nonneg _)
        · exact Filter.Eventually.of_forall hAs
  have hint : (∫ x in S, d x) =
      cap middle*(∫ x in S, f x) - ∫ x in S, x middle*f x := by
    simp only [d, sub_mul]
    have hx : IntegrableOn (fun x : Fin dimension → ℝ => x middle * f x) S volume :=
      ((continuous_apply middle).mul hf).continuousOn.integrableOn_compact hS
    rw [integral_sub (hiS.const_mul _) hx, integral_const_mul]
  change (∫ x in S, x middle * f x) < _ * (∫ x in S, f x)
  rw [hint] at htail
  dsimp [cap] at htail
  linarith only [hm, hmass, htail]

end Proof_S_mo_353415

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353415.main) := by
  intro h
  have hv := h Proof_S_mo_353415.dimension
    (by norm_num [Proof_S_mo_353415.dimension, Proof_S_mo_353415.scale_value])
    Proof_S_mo_353415.middle
  exact (not_lt_of_ge (by simpa only [Proof_S_mo_353415.base_coord] using
    Proof_S_mo_353415.middle_moment.le)) hv
