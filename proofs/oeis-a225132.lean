import OMAStatements.S_oeis_a225132

import Mathlib

namespace InverseThueMorse

open Finset

/- The coefficient of `D(-x)`, where `D(x)` starts with the first
   nonzero-index term of the Thue–Morse sequence. -/
def digitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + digitSum ((n + 1) / 2)
termination_by n => n
decreasing_by omega

def signedBit (n : ℕ) : ℤ := (-1 : ℤ)^n * (digitSum (n+1) % 2 : ℕ)

def left : ℚ := 71165 / 100000
def right : ℚ := 71166 / 100000
def rootLeft : ℚ := 10^12 / 1405177106053
def rootRight : ℚ := 10^12 / 1405177106052
def weight : ℚ := 101/100

def prefixAt (r : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ range N, (signedBit i : ℚ) * r^i

def multiplier (j : ℕ) : ℚ :=
  match j with
  | 0 => 1
  | 1 | 2 => -2/5
  | 3 => 3/5
  | _ => 0

def productCoeff (i : ℕ) : ℚ :=
  ∑ j ∈ range (min 3 i + 1), multiplier j * signedBit (i-j)

def lower (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), min (productCoeff i * left^i) (productCoeff i * right^i)

def upper (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), max (productCoeff i * left^i) (productCoeff i * right^i)

theorem endpoints :
    0 < left ∧ left < rootLeft ∧ rootLeft < rootRight ∧ rootRight < right ∧ right < 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem signs :
    prefixAt rootLeft 128 > rootLeft^128 / (1-rootLeft) ∧
    prefixAt rootRight 128 < -(rootRight^128 / (1-rootRight)) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem finiteNorm :
    (∑ n ∈ Icc 1 15, max |lower n| |upper n| * weight^n) < (1/3 : ℚ) := by
  decide +kernel

theorem tailNorm :
    ((∑ j ∈ range 4, |multiplier j|) * right * (right*weight)^16 /
        ((1-right)*(1-right*weight))) < (1/9 : ℚ) := by
  decide +kernel


end InverseThueMorse

namespace InverseThueMorse

open Finset

/-- An upper bound for the coefficients of the solution to a triangular
convolution equation. All input sequences are indexed from zero. -/
theorem convolution_bound
    {h p v : ℕ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (heq : ∀ n, v n + ∑ i ∈ range n, h (i+1) * v (n-(i+1)) = p n)
    (hp : ∀ n, |p n| * ρ^n ≤ B/2)
    (hh : ∀ n, ∑ i ∈ range n, |h (i+1)| * ρ^(i+1) ≤ 1/2) :
    ∀ n, |v n| * ρ^n ≤ B := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  ·
    have hre : v n = p n - ∑ i ∈ range n, h (i+1) * v (n-(i+1)) :=
      eq_sub_of_add_eq (heq n)
    calc
      |v n| * ρ^n ≤
          (|p n| + ∑ i ∈ range n, |h (i+1)| * |v (n-(i+1))|) * ρ^n := by
        gcongr
        rw [hre]
        have htri := abs_sub_le (p n) 0 (∑ i ∈ range n, h (i+1) * v (n-(i+1)))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        refine htri.trans (add_le_add_right ?_ _)
        simpa only [Real.norm_eq_abs, abs_mul] using
          (norm_sum_le (range n) (fun i => h (i+1) * v (n-(i+1))))
      _ = |p n| * ρ^n + ∑ i ∈ range n,
          (|h (i+1)| * ρ^(i+1)) * (|v (n-(i+1))| * ρ^(n-(i+1))) := by
        rw [add_mul, sum_mul]
        congr 1
        apply sum_congr rfl
        intro i hi
        have hi' : i + 1 ≤ n := by
          have := mem_range.mp hi
          omega
        have hpow : ρ^n = ρ^(i+1) * ρ^(n-(i+1)) := by
          rw [← pow_add, Nat.add_sub_of_le hi']
        conv_lhs => rw [hpow]
        ring
      _ ≤ B/2 + ∑ i ∈ range n, (|h (i+1)| * ρ^(i+1)) * B := by
        refine add_le_add (hp n) (sum_le_sum fun i hi => ?_)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ih _ (by have := mem_range.mp hi; omega)
      _ ≤ B/2 + (1/2) * B := by
        rw [← sum_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hh n) hB) _
      _ = B := by ring

/-- The preceding exponential bound gives absolute summability. -/
theorem summable_of_weighted_bound
    {v : ℕ → ℝ} {B ρ : ℝ} (hρ : 1 < ρ)
    (hv : ∀ n, |v n| * ρ^n ≤ B) : Summable (fun n => |v n|) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hgeom : Summable (fun n : ℕ => (ρ⁻¹)^n) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)
  apply (hgeom.mul_left B).of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ0 n)]
  exact hv n


end InverseThueMorse

namespace InverseThueMorse

open Finset Set

noncomputable section

def term (x : ℝ) (n : ℕ) : ℝ := (signedBit n : ℝ) * x^n

def evaluated (x : ℝ) : ℝ := ∑' n, term x n

theorem signedBit_abs (n : ℕ) : |(signedBit n : ℝ)| ≤ 1 := by
  have hn : digitSum (n+1) % 2 ≤ 1 := by omega
  simp only [signedBit, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hn

theorem term_abs_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : |term x n| ≤ x^n := by
  rw [term, abs_mul, abs_of_nonneg (pow_nonneg hx n)]
  simpa using mul_le_mul_of_nonneg_right (signedBit_abs n) (pow_nonneg hx n)

theorem term_summable {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) : Summable (term x) := by
  apply summable_norm_iff.mp
  apply (summable_geometric_of_lt_one hx hx').of_nonneg_of_le (fun _ => norm_nonneg _) _
  simpa only [Real.norm_eq_abs] using (term_abs_le hx)

theorem tail_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (N : ℕ) :
    |∑' i : ℕ, term x (i+N)| ≤ x^N/(1-x) := by
  have hgeom : Summable (fun i : ℕ => x^N * x^i) :=
    (summable_geometric_of_lt_one hx hx').mul_left _
  have hbound (i : ℕ) : |term x (i+N)| ≤ x^N * x^i := by
    rw [← pow_add, Nat.add_comm N i]
    exact term_abs_le hx _
  have hn : Summable (fun i : ℕ => ‖term x (i+N)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbound)
  calc
    |∑' i : ℕ, term x (i+N)| ≤ ∑' i : ℕ, |term x (i+N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : ℕ, x^N * x^i := by
      apply Summable.tsum_le_tsum hbound _ hgeom
      simpa only [Real.norm_eq_abs] using hn
    _ = x^N/(1-x) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hx hx', div_eq_mul_inv]

private theorem prefix_cast (x : ℚ) (N : ℕ) :
    (prefixAt x N : ℝ) = ∑ n ∈ range N, term (x : ℝ) n := by
  simp [prefixAt, term]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem root_exists :
    ∃ r : ℝ, (rootLeft : ℝ) < r ∧ r < (rootRight : ℝ) ∧ evaluated r = 0 := by
  have hL : (0 : ℝ) < (rootLeft : ℝ) := by
    exact_mod_cast endpoints.1.trans endpoints.2.1
  have hR : (rootRight : ℝ) < 1 := by
    exact_mod_cast endpoints.2.2.2.1.trans endpoints.2.2.2.2
  have hLR : (rootLeft : ℝ) < (rootRight : ℝ) := by
    exact_mod_cast endpoints.2.2.1
  have h1 := tail_bound hL.le (hLR.trans hR) 128
  have h2 := tail_bound (hL.trans hLR).le hR 128
  have e1 := (term_summable hL.le (hLR.trans hR)).sum_add_tsum_nat_add 128
  have e2 := (term_summable (hL.trans hLR).le hR).sum_add_tsum_nat_add 128
  have s1 : ((rootLeft : ℝ)^128 / (1-(rootLeft : ℝ))) <
      (prefixAt rootLeft 128 : ℝ) := by exact_mod_cast signs.1
  have s2 : (prefixAt rootRight 128 : ℝ) <
      -((rootRight : ℝ)^128 / (1-(rootRight : ℝ))) := by exact_mod_cast signs.2
  rw [prefix_cast] at s1 s2
  have hp : 0 < evaluated (rootLeft : ℝ) := by
    unfold evaluated
    linarith [(abs_le.mp h1).1]
  have hn : evaluated (rootRight : ℝ) < 0 := by
    unfold evaluated
    linarith [(abs_le.mp h2).2]
  have hc : ContinuousOn evaluated (Icc (rootLeft : ℝ) (rootRight : ℝ)) := by
    apply continuousOn_tsum (u := fun n => (rootRight : ℝ)^n)
    · intro n
      unfold term
      fun_prop
    · exact summable_geometric_of_lt_one (hL.trans hLR).le hR
    · intro n x hx
      rw [Real.norm_eq_abs]
      calc
        _ ≤ x^n := term_abs_le (hL.le.trans hx.1) n
        _ ≤ _ := pow_le_pow_left₀ (hL.le.trans hx.1) hx.2 n
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hLR.le hc ⟨hn.le, hp.le⟩
  exact ⟨r, lt_of_le_of_ne hr.1 (by intro h; exact hp.ne' (h ▸ he)),
    lt_of_le_of_ne hr.2 (by intro h; exact hn.ne (h ▸ he)), he⟩


end
end InverseThueMorse

namespace InverseThueMorse

open Finset PowerSeries

noncomputable section

def geom : ℝ⟦X⟧ := mk 1
def input (r : ℝ) : ℝ⟦X⟧ := mk (term r)
def p (r : ℝ) : ℝ⟦X⟧ := mk fun j => (multiplier j : ℝ) * r^j
def q (r : ℝ) : ℝ⟦X⟧ := input r * geom
def adjusted (r : ℝ) : ℝ⟦X⟧ := p r * q r

theorem coeff_geom_mul (w : ℝ⟦X⟧) (n : ℕ) :
    coeff n (w * geom) = ∑ i ∈ range (n+1), coeff i w := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom]

theorem q_coeff (r : ℝ) (n : ℕ) :
    coeff n (q r) = ∑ i ∈ range (n+1), term r i := by
  rw [q, coeff_geom_mul]
  simp [input]

theorem q_coeff_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : evaluated r = 0) (n : ℕ) :
    |coeff n (q r)| ≤ r^(n+1)/(1-r) := by
  have hs := (term_summable hr0 hr1).sum_add_tsum_nat_add (n+1)
  change _ = evaluated r at hs
  rw [hr, ← q_coeff] at hs
  have heq : coeff n (q r) = -(∑' i : ℕ, term r (i+(n+1))) :=
    eq_neg_of_add_eq_zero_left hs
  rw [heq, abs_neg]
  exact tail_bound hr0 hr1 _

theorem multiplier_zero {j : ℕ} (hj : 3 < j) : multiplier j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j-4, by omega⟩
  rfl

theorem coeff_p_mul (r : ℝ) (w : ℝ⟦X⟧) (n : ℕ) :
    coeff n (p r * w) =
      ∑ j ∈ range (min 3 n + 1), (multiplier j : ℝ) * r^j * coeff (n-j) w := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [p, coeff_mk]
  symm
  apply sum_subset
  · exact range_mono (Nat.succ_le_succ (min_le_right _ _))
  · intro j hj hj'
    have h := mem_range.mp hj
    have h' : min 3 n + 1 ≤ j := Nat.le_of_not_gt (fun h0 => hj' (mem_range.mpr h0))
    rw [multiplier_zero (show 3 < j by omega), Rat.cast_zero, zero_mul, zero_mul]

private theorem coeff_p_input (r : ℝ) (n : ℕ) :
    coeff n (p r * input r) = (productCoeff n : ℝ) * r^n := by
  rw [coeff_p_mul, productCoeff, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := by
    have := mem_range.mp hj
    omega
  simp only [input, coeff_mk, term, Rat.cast_mul, Rat.cast_intCast]
  have hpow : r^n = r^j * r^(n-j) := by rw [← pow_add, Nat.add_sub_of_le h]
  conv_rhs => rw [hpow]
  ring

theorem adjusted_coeff (r : ℝ) (n : ℕ) :
    coeff n (adjusted r) = ∑ i ∈ range (n+1), (productCoeff i : ℝ) * r^i := by
  rw [adjusted, q, ← mul_assoc, coeff_geom_mul]
  exact sum_congr rfl fun i _ => coeff_p_input r i

private theorem between_mul_endpoints {a x lo hi : ℝ} (hl : lo ≤ x) (hh : x ≤ hi) :
    min (a*lo) (a*hi) ≤ a*x ∧ a*x ≤ max (a*lo) (a*hi) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hh ha).trans (le_max_right _ _)⟩
  · have ha' := le_of_not_ge ha
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh ha'),
      (mul_le_mul_of_nonpos_left hl ha').trans (le_max_left _ _)⟩

theorem adjusted_coeff_interval {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (n : ℕ) :
    |coeff n (adjusted r)| ≤ (max |lower n| |upper n| : ℚ) := by
  have h0 : (0 : ℝ) ≤ (left : ℝ) := by exact_mod_cast endpoints.1.le
  have hb (i : ℕ) := between_mul_endpoints (a := (productCoeff i : ℝ))
    (pow_le_pow_left₀ h0 hl i) (pow_le_pow_left₀ (h0.trans hl) hh i)
  have hlow : (lower n : ℝ) ≤ coeff n (adjusted r) := by
    rw [adjusted_coeff]
    simp only [lower, Rat.cast_sum, Rat.cast_min, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).1
  have hupp : coeff n (adjusted r) ≤ (upper n : ℝ) := by
    rw [adjusted_coeff]
    simp only [upper, Rat.cast_sum, Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).2
  push_cast
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (lower n : ℝ), le_max_left |(lower n : ℝ)| |(upper n : ℝ)|]
  · exact hupp.trans ((le_abs_self _).trans (le_max_right _ _))

end
end InverseThueMorse

namespace InverseThueMorse

open Finset PowerSeries

noncomputable section

theorem weighted_tail_point {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (right : ℝ))
    (hr : evaluated r = 0) (n : ℕ) (hn : 16 ≤ n) :
    |coeff n (adjusted r)| * (weight : ℝ)^n ≤
      (∑ j ∈ range 4, |(multiplier j : ℝ)|) *
        ((right : ℝ) / (1-(right : ℝ))) * ((right : ℝ)*(weight : ℝ))^n := by
  have h1 : (right : ℝ) < 1 := by exact_mod_cast endpoints.2.2.2.2
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  have hp : |coeff n (adjusted r)| ≤
      (∑ j ∈ range 4, |(multiplier j : ℝ)|) * (r^(n+1)/(1-r)) := by
    rw [adjusted, coeff_p_mul, show min 3 n + 1 = 4 by omega, sum_mul]
    refine (show |∑ j ∈ range 4, (multiplier j : ℝ) * r^j * coeff (n-j) (q r)| ≤
        ∑ j ∈ range 4, |(multiplier j : ℝ)| * r^j * |coeff (n-j) (q r)| by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)] using
        (norm_sum_le (range 4) (fun j => (multiplier j : ℝ) * r^j * coeff (n-j) (q r)))).trans ?_
    apply sum_le_sum
    intro j hj
    have hjn : j ≤ n := by have := mem_range.mp hj; omega
    calc
      _ ≤ |(multiplier j : ℝ)| * r^j * (r^(n-j+1)/(1-r)) := by
        exact mul_le_mul_of_nonneg_left (q_coeff_bound hr0 (hr1.trans_lt h1) hr _) (by positivity)
      _ = _ := by
        rw [← mul_div_assoc, mul_assoc |(multiplier j : ℝ)|, ← pow_add,
          show j + (n-j+1)=n+1 by omega, mul_div_assoc]
  have hrdiv : r / (1-r) ≤ (right : ℝ) / (1-(right : ℝ)) := by
    have := hr1.trans_lt h1
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  calc
    _ ≤ (∑ j ∈ range 4, |(multiplier j : ℝ)|) * (r^(n+1)/(1-r)) * (weight : ℝ)^n :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg hw n)
    _ = (∑ j ∈ range 4, |(multiplier j : ℝ)|) * (r / (1-r)) * (r * (weight : ℝ))^n := by
      rw [pow_succ, mul_pow, mul_div_assoc]
      ring
    _ ≤ _ := by
      have hs : 0 ≤ (∑ j ∈ range 4, |(multiplier j : ℝ)|) := sum_nonneg fun _ _ => abs_nonneg _
      apply mul_le_mul (mul_le_mul_of_nonneg_left hrdiv hs)
        (pow_le_pow_left₀ (mul_nonneg hr0 hw) (mul_le_mul_of_nonneg_right hr1 hw) n)
        (pow_nonneg (mul_nonneg hr0 hw) n)
      exact mul_nonneg hs (div_nonneg (hr0.trans hr1) (sub_nonneg.mpr h1.le))

def adjustedWeight (r : ℝ) (n : ℕ) : ℝ :=
  |coeff n (adjusted r)| * (weight : ℝ)^n

theorem adjusted_summable_bound {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ))
    (hr : evaluated r = 0) :
    Summable (fun i => adjustedWeight r (i+1)) ∧
      (∑' i, adjustedWeight r (i+1)) < 1/2 := by
  have h0 : (0 : ℝ) ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  let R := (right : ℝ)*(weight : ℝ)
  have hR0 : 0 ≤ R := by norm_num [R, right, weight]
  have hR1 : R < 1 := by norm_num [R, right, weight]
  let M := (∑ j ∈ range 4, |(multiplier j : ℝ)|) * ((right : ℝ) / (1-(right : ℝ)))
  have hgeom : Summable (fun i : ℕ => (M * R^16) * R^i) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left _
  have ht (i : ℕ) : adjustedWeight r (i+1+15) ≤ (M * R^16) * R^i := by
    have hb := weighted_tail_point h0 hh hr (i+1+15) (by omega)
    calc
      _ ≤ M * R^(i+1+15) := hb
      _ = _ := by rw [show i+1+15=16+i by omega, pow_add, ← mul_assoc]
  have htail : Summable (fun i => adjustedWeight r (i+1+15)) :=
    hgeom.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hw _)) ht
  have ha : Summable (fun i => adjustedWeight r (i+1)) := by
    apply (summable_nat_add_iff 15).mp
    exact htail
  have he : (∑' i : ℕ, adjustedWeight r (i+1+15)) < (1/9 : ℝ) := by
    apply (Summable.tsum_le_tsum ht htail hgeom).trans_lt
    rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1]
    have hcast := (Rat.cast_lt (K := ℝ)).mpr tailNorm
    push_cast at hcast
    simpa only [M, R, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hcast
  have hf : (∑ i ∈ range 15, adjustedWeight r (i+1)) < (1/3 : ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr finiteNorm
    rw [show Icc 1 15 = Ico 1 16 by decide, sum_Ico_eq_sum_range] at hc
    push_cast at hc
    apply lt_of_le_of_lt _ hc
    apply sum_le_sum
    intro i hi
    rw [Nat.add_comm 1 i]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Rat.cast_max, Rat.cast_abs] using adjusted_coeff_interval hl hh (i+1))
      (pow_nonneg hw _)
  refine ⟨ha, ?_⟩
  have hs := ha.sum_add_tsum_nat_add 15
  linarith

end
end InverseThueMorse

namespace InverseThueMorse

open Finset PowerSeries Filter
open scoped Topology

noncomputable section

/-- The unsigned series starts at the Thue–Morse bit of index one. -/
def thueSeries : ℤ⟦X⟧ := mk fun n => (digitSum (n+1) % 2 : ℕ)

def inverseThue : ℤ⟦X⟧ := thueSeries.invOfUnit 1

/-- Zero-based coefficients: `a n` is entry `n+1` of OEIS A225132. -/
def a (n : ℕ) : ℤ := coeff n inverseThue

private theorem initial_bit : digitSum 1 % 2 = 1 := by decide +kernel

theorem inverse_spec : thueSeries * inverseThue = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff, thueSeries, coeff_mk]
  rw [zero_add, initial_bit]
  rfl

def scaledInverse (r : ℝ) : ℝ⟦X⟧ :=
  rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) inverseThue)

theorem scaled_coeff (r : ℝ) (n : ℕ) :
    coeff n (scaledInverse r) = (-r)^n * (a n : ℝ) := by
  simp [scaledInverse, coeff_rescale, coeff_map, a]

theorem scaledInverse_spec (r : ℝ) : input r * scaledInverse r = 1 := by
  have hi : input r = rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) thueSeries) := by
    apply PowerSeries.ext
    intro n
    rw [input, coeff_mk, coeff_rescale, coeff_map, thueSeries, coeff_mk]
    change (signedBit n : ℝ) * r^n =
      (-r)^n * (((digitSum (n+1) % 2 : ℕ) : ℤ) : ℝ)
    rw [signedBit, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hpow : (-r)^n = (-1 : ℝ)^n * r^n := by rw [← mul_pow, neg_one_mul]
    rw [hpow]
    ring
  rw [hi, scaledInverse, ← map_mul, ← map_mul, inverse_spec, map_one, map_one]

def difference (r : ℝ) : ℝ⟦X⟧ := (1-X) * scaledInverse r

theorem adjusted_mul_difference (r : ℝ) : adjusted r * difference r = p r := by
  unfold adjusted q difference
  calc
    _ = p r * ((geom * (1-X)) * (input r * scaledInverse r)) := by ac_rfl
    _ = _ := by rw [geom, mk_one_mul_one_sub_eq_one, scaledInverse_spec, mul_one, mul_one]

private theorem adjusted_zero (r : ℝ) : coeff 0 (adjusted r) = 1 := by
  have hp : productCoeff 0 = 1 := by decide +kernel
  rw [adjusted_coeff, sum_range_one, hp, Rat.cast_one, pow_zero, mul_one]

private theorem multiplier_bound (j : ℕ) : |(multiplier j : ℝ)| ≤ 1 := by
  by_cases hi : j ≤ 3
  · interval_cases j <;> norm_num [multiplier]
  · rw [multiplier_zero (by omega), Rat.cast_zero, abs_zero]
    norm_num

theorem difference_summable {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    Summable fun n => |coeff n (difference r)| := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (1 : ℝ) < (weight : ℝ) := by norm_num [weight]
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  apply summable_of_weighted_bound hw (B := 4)
  apply convolution_bound (h := fun n => coeff n (adjusted r))
    (p := fun n => coeff n (p r)) (by norm_num) (by positivity)
  · intro n
    have he := congrArg (coeff n) (adjusted_mul_difference r)
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      adjusted_zero, one_mul, Nat.sub_zero, add_comm] at he
    exact he
  · intro n
    by_cases hn : n ≤ 3
    · simp only [p, coeff_mk, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      calc
        _ ≤ 1 * (right : ℝ)^n * (weight : ℝ)^n := by
          gcongr
          exact multiplier_bound n
        _ ≤ _ := by interval_cases n <;> norm_num [right, weight]
    · norm_num [p, multiplier_zero (show 3 < n by omega)]
  · intro n
    exact (hs.sum_le_tsum (range n) (fun _ _ => by
      apply mul_nonneg (abs_nonneg _)
      exact pow_nonneg (by positivity) _)).trans hb.le

private theorem positive_sum_of_small_tail {f g : ℕ → ℝ} (hf0 : f 0 = 1)
    (hs : Summable g) (hb : (∑' n, g n) < 1/2) (htail_le : ∀ n, |f (n+1)| ≤ g n) :
    (Summable fun n => |f n|) ∧ 0 < ∑' n, f n := by
  have ht : Summable (fun n => |f (n+1)|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) htail_le
  refine ⟨(summable_nat_add_iff 1).mp ht, ?_⟩
  have htail : Summable (fun n => f (n+1)) := by
    apply summable_norm_iff.mp
    simpa only [Real.norm_eq_abs] using ht
  rw [((summable_nat_add_iff 1).mp htail).tsum_eq_zero_add, hf0]
  have ha : |∑' i : ℕ, f (i+1)| ≤ ∑' i, |f (i+1)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun n => f (n+1)) (by simpa only [Real.norm_eq_abs] using ht)
  have hh' := Summable.tsum_le_tsum htail_le ht hs
  linarith [(abs_le.mp (ha.trans (hh'.trans hb.le))).1]

private theorem adjusted_positive_sum {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    (Summable fun n => |coeff n (adjusted r)|) ∧ 0 < ∑' n, coeff n (adjusted r) := by
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  refine positive_sum_of_small_tail (adjusted_zero r) hs hb fun n => ?_
  unfold adjustedWeight
  conv_lhs => rw [← mul_one |coeff (n+1) (adjusted r)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact one_le_pow₀ (by norm_num [weight])

private theorem p_positive_sum {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    0 < ∑' n, coeff n (p r) := by
  rw [tsum_eq_sum (s := range 4)]
  · simp only [p, coeff_mk]
    norm_num [sum_range_succ, multiplier]
    nlinarith [pow_nonneg h0 3, pow_le_one₀ h0 h1.le (n := 2)]
  · intro n hn
    simp [p, multiplier_zero (show 3 < n by have := not_lt.mp (fun h => hn (mem_range.mpr h)); omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem scaled_limit {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => coeff n (scaledInverse r)) atTop (𝓝 L) := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have h1 : r < 1 := hh.trans_lt (by exact_mod_cast endpoints.2.2.2.2)
  have hV := difference_summable hl hh hz
  obtain ⟨hH, hhpos⟩ := adjusted_positive_sum hl hh hz
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => coeff n (adjusted r)) (g := fun n => coeff n (difference r))
    (by simpa only [Real.norm_eq_abs] using hH) (by simpa only [Real.norm_eq_abs] using hV)
  have he : (∑' n, coeff n (adjusted r)) * (∑' n, coeff n (difference r)) =
      ∑' n, coeff n (p r) := by
    simp_rw [← coeff_mul, adjusted_mul_difference] at hmul
    exact hmul
  have hvs : Summable (fun n => coeff n (difference r)) :=
    summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hV)
  refine ⟨∑' n, coeff n (difference r), ?_, ?_⟩
  · exact pos_of_mul_pos_right (he ▸ p_positive_sum h0 h1) hhpos.le
  · have hp (n : ℕ) : ∑ i ∈ range (n+1), coeff i (difference r) =
        coeff n (scaledInverse r) := by
      rw [← coeff_geom_mul, difference, mul_comm (1-X), mul_assoc, mul_comm (1-X),
        geom, mk_one_mul_one_sub_eq_one, mul_one]
    simpa only [hp, Function.comp_def] using
      (hvs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
/-- Kimberling's inverse Thue–Morse ratio limit, with strict decimal bounds. -/
theorem ratio_limit :
    ∃ L : ℝ, -(1405177106053/10^12 : ℝ) < L ∧ L < -(1405177106052/10^12 : ℝ) ∧
      Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 L) := by
  obtain ⟨r, hl, hh, hz⟩ := root_exists
  have hi : (0 : ℝ) < (rootLeft : ℝ) := by exact_mod_cast endpoints.1.trans endpoints.2.1
  have hr : 0 < r := hi.trans hl
  obtain ⟨L, hL, hlim⟩ := scaled_limit
    ((show (left : ℝ) < (rootLeft : ℝ) by exact_mod_cast endpoints.2.1).trans hl).le
    (hh.trans (show (rootRight : ℝ) < (right : ℝ) by exact_mod_cast endpoints.2.2.2.1)).le hz
  refine ⟨-r⁻¹, ?_, ?_, ?_⟩
  · have hb := inv_lt_inv₀ hr hi |>.mpr hl
    norm_num [rootLeft] at hb
    linarith
  · have hb := inv_lt_inv₀ (hr.trans hh) hr |>.mpr hh
    norm_num [rootRight] at hb
    linarith
  · have hquot := (hlim.comp (tendsto_add_atTop_nat 1)).div hlim hL.ne'
    have hscaled := hquot.const_mul (-r⁻¹)
    rw [div_self hL.ne', mul_one] at hscaled
    convert hscaled using 1
    ext n
    change (a (n+1) : ℝ) / (a n : ℝ) = -r⁻¹ *
      (coeff (n+1) (scaledInverse r) / coeff n (scaledInverse r))
    rw [scaled_coeff, scaled_coeff, pow_succ]
    by_cases ha : (a n : ℝ) = 0
    · simp [ha]
    · field_simp [hr.ne', ha]


end
end InverseThueMorse

namespace OMA.S_oeis_a225132

open PowerSeries

private theorem digitSum_eq (n : ℕ) : digitSum n = InverseThueMorse.digitSum n := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  ·
    cases n with
    | zero => rw [digitSum, InverseThueMorse.digitSum]
    | succ n =>
      rw [digitSum, InverseThueMorse.digitSum, ih _ (by omega)]

private theorem a_eq (n : ℕ) : a n = InverseThueMorse.a n := by
  have he : thueSeries = InverseThueMorse.thueSeries := by
    apply PowerSeries.ext
    intro i
    simp only [thueSeries, InverseThueMorse.thueSeries, coeff_mk, digitSum_eq]
  simp [a, InverseThueMorse.a, InverseThueMorse.inverseThue, he]

end OMA.S_oeis_a225132

theorem OMA.solution : type_of% @OMA.S_oeis_a225132.main := by
  simpa only [OMA.S_oeis_a225132.a_eq] using InverseThueMorse.ratio_limit
