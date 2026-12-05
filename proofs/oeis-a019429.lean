import OMAStatements.S_oeis_a019429
import Mathlib

namespace OMA.P_oeis_a019429

open OMA.S_oeis_a019429 Finset

/-- Rising odd-factor product `∏_{j=0}^{k-1} (2 * (n + j) + 1)` in `ℝ`. -/
private noncomputable def oddProd (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((2 * (n + j) + 1 : ℕ) : ℝ)

private lemma oddProd_pos (n k : ℕ) : 0 < oddProd n k := by
  unfold oddProd
  refine Finset.prod_pos (fun j _ => by positivity)

private lemma oddProd_ge_one (n k : ℕ) : 1 ≤ oddProd n k := by
  induction k with
  | zero => simp [oddProd]
  | succ k ih =>
    unfold oddProd at *
    rw [Finset.prod_range_succ]
    have h1 : (1 : ℝ) ≤ ((2 * (n + k) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (n + k) + 1)
    nlinarith

private lemma oddProd_zero_eq (k : ℕ) :
    (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd 0 k = ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp [oddProd]
  | succ k ih =>
    have h1 : oddProd 0 (k + 1) = oddProd 0 k * ((2 * k + 1 : ℕ) : ℝ) := by
      unfold oddProd
      rw [Finset.prod_range_succ]
      simp
    rw [h1, Nat.factorial_succ, pow_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ih

private lemma oddProd_one_eq (k : ℕ) :
    (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd 1 k = ((2 * k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [oddProd]
  | succ k ih =>
    have h1 : oddProd 1 (k + 1) = oddProd 1 k * ((2 * k + 3 : ℕ) : ℝ) := by
      unfold oddProd
      rw [Finset.prod_range_succ]
      have : 2 * (1 + k) + 1 = 2 * k + 3 := by omega
      rw [this]
    rw [h1, Nat.factorial_succ, pow_succ, show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ih

/-- Unsigned `k`-th term of the Lambert/Bessel series `H n x`:
`u(n, x, k) = x^(2k) / (k! * 2^k * oddProd n k)`. -/
private noncomputable def besselTerm (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (2 * k) / ((k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k)

/-- Lambert/Bessel series `H n x = ∑' k, (-1)^k * besselTerm n x k`. -/
private noncomputable def besselH (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * besselTerm n x k

private lemma besselTerm_nonneg (n : ℕ) (x : ℝ) (k : ℕ) : 0 ≤ besselTerm n x k := by
  unfold besselTerm
  have hden : 0 < (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k :=
    mul_pos (mul_pos (by positivity) (by positivity)) (oddProd_pos n k)
  have hnum : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
  exact div_nonneg hnum (le_of_lt hden)

private lemma summable_besselTerm (n : ℕ) (x : ℝ) : Summable (besselTerm n x) := by
  have hexp : Summable (fun k : ℕ => (x ^ 2) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (x ^ 2)
  refine Summable.of_nonneg_of_le (besselTerm_nonneg n x) (fun k => ?_) hexp
  unfold besselTerm
  rw [pow_mul]
  have hden_le : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ oddProd n k := oddProd_ge_one n k
    have h3 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt h3)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

private lemma summable_signed_besselTerm (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * besselTerm n x k) := by
  refine Summable.of_norm ?_
  have hnorm : (fun k : ℕ => ‖(-1 : ℝ) ^ k * besselTerm n x k‖) = besselTerm n x := by
    ext k
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (besselTerm_nonneg n x k)]
  rw [hnorm]
  exact summable_besselTerm n x

private lemma besselH_zero (x : ℝ) : besselH 0 x = Real.cos x := by
  rw [Real.cos_eq_tsum]
  unfold besselH besselTerm
  refine tsum_congr (fun k => ?_)
  rw [oddProd_zero_eq k, mul_div_assoc]

private lemma mul_besselH_one (x : ℝ) : x * besselH 1 x = Real.sin x := by
  rw [Real.sin_eq_tsum]
  unfold besselH besselTerm
  rw [← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  rw [oddProd_one_eq k, pow_succ]
  ring

private lemma oddProd_shift (n k : ℕ) :
    oddProd n (k + 1) = ((2 * n + 1 : ℕ) : ℝ) * oddProd (n + 1) k := by
  unfold oddProd
  rw [Finset.prod_range_succ']
  simp only [Nat.add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1; omega

/-- Fundamental 3-term Lambert/Bessel recurrence:
`H n x - H (n + 1) x = - (x^2 / ((2n + 1) * (2n + 3))) * H (n + 2) x`. -/
private lemma besselH_rec (n : ℕ) (x : ℝ) :
    besselH n x - besselH (n + 1) x =
      -(x ^ 2 / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ))) * besselH (n + 2) x := by
  unfold besselH
  rw [← (summable_signed_besselTerm n x).tsum_sub (summable_signed_besselTerm (n + 1) x)]
  have hsub_summable : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * besselTerm n x k - (-1 : ℝ) ^ k * besselTerm (n + 1) x k) :=
    (summable_signed_besselTerm n x).sub (summable_signed_besselTerm (n + 1) x)
  rw [hsub_summable.tsum_eq_zero_add]
  have h0 : (-1 : ℝ) ^ 0 * besselTerm n x 0 - (-1 : ℝ) ^ 0 * besselTerm (n + 1) x 0 = 0 := by
    simp [besselTerm, oddProd]
  rw [h0, zero_add, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  unfold besselTerm
  have hp1 : oddProd n (m + 1) = ((2 * n + 1 : ℕ) : ℝ) * oddProd (n + 1) m := oddProd_shift n m
  have hp2 : oddProd (n + 1) (m + 1) = oddProd (n + 1) m * ((2 * (n + 1 + m) + 1 : ℕ) : ℝ) := by
    unfold oddProd; rw [Finset.prod_range_succ]
  have hp3 : oddProd (n + 1) (m + 1) = ((2 * n + 3 : ℕ) : ℝ) * oddProd (n + 2) m := by
    simpa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using oddProd_shift (n + 1) m
  have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * (n + 1 + m) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : oddProd (n + 1) m ≠ 0 := (oddProd_pos (n + 1) m).ne'
  have hne5 : oddProd (n + 2) m ≠ 0 := (oddProd_pos (n + 2) m).ne'
  have hne_f : (m.factorial : ℝ) ≠ 0 := by positivity
  have hne_m : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hdiff_inv : 1 / oddProd n (m + 1) - 1 / oddProd (n + 1) (m + 1) =
      (2 * ((m + 1 : ℕ) : ℝ)) /
        (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * oddProd (n + 2) m) := by
    have hrel : oddProd (n + 1) m * ((2 * (n + 1 + m) + 1 : ℕ) : ℝ) =
        ((2 * n + 3 : ℕ) : ℝ) * oddProd (n + 2) m := by rw [← hp2, hp3]
    rw [hp1, hp2]
    field_simp
    have hmul : (((2 * (n + 1 + m) + 1 : ℕ) : ℝ) - ((2 * n + 1 : ℕ) : ℝ)) =
        2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hmul, mul_assoc, ← hrel]
    ring
  have hLHS : (-1 : ℝ) ^ (m + 1) *
        (x ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * oddProd n (m + 1))) -
      (-1 : ℝ) ^ (m + 1) *
        (x ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * oddProd (n + 1) (m + 1))) =
      (-1 : ℝ) ^ (m + 1) * (x ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))) *
        (1 / oddProd n (m + 1) - 1 / oddProd (n + 1) (m + 1)) := by ring
  rw [hLHS, hdiff_inv, Nat.factorial_succ, pow_succ (2 : ℝ), pow_succ (-1 : ℝ),
    show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
  push_cast
  field_simp

/-- Bounds on `H n (1 / 6)`: `71 / 72 ≤ H n (1 / 6) ≤ 1` for every `n : ℕ`. -/
private lemma besselH_bounds (n : ℕ) :
    (71 / 72 : ℝ) ≤ besselH n (1 / 6) ∧ besselH n (1 / 6) ≤ 1 := by
  have hdec : ∀ k : ℕ, besselTerm n (1 / 6) (k + 1) ≤ besselTerm n (1 / 6) k := by
    intro k
    unfold besselTerm
    have hp : oddProd n (k + 1) = oddProd n k * ((2 * (n + k) + 1 : ℕ) : ℝ) := by
      unfold oddProd; rw [Finset.prod_range_succ]
    rw [hp, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.factorial_succ, pow_succ]
    have hnum_le : (1 / 6 : ℝ) ^ (2 * k) * (1 / 6 : ℝ) ^ 2 ≤ (1 / 6 : ℝ) ^ (2 * k) := by
      have : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ (2 * k) := by positivity
      nlinarith [show (1 / 6 : ℝ) ^ 2 ≤ 1 by norm_num]
    have hden_ge : (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k ≤
        (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * ((2 : ℝ) ^ k * 2) *
          (oddProd n k * ((2 * (n + k) + 1 : ℕ) : ℝ)) := by
      have hpos : 0 < (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k :=
        mul_pos (mul_pos (by positivity) (by positivity)) (oddProd_pos n k)
      have hfac : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * 2 * ((2 * (n + k) + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        have h2 : (1 : ℝ) ≤ ((2 * (n + k) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * (n + k) + 1)
        nlinarith
      nlinarith
    have hpos_d : 0 < (k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k :=
      mul_pos (mul_pos (by positivity) (by positivity)) (oddProd_pos n k)
    have hpos_d1 : 0 < ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2) *
        (oddProd n k * ((2 * (n + k) + 1 : ℕ) : ℝ))) :=
      mul_pos (mul_pos (by positivity) (by positivity)) (mul_pos (oddProd_pos n k) (by positivity))
    calc
      (1 / 6 : ℝ) ^ (2 * k) * (1 / 6 : ℝ) ^ 2 /
          ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2) *
            (oddProd n k * ((2 * (n + k) + 1 : ℕ) : ℝ)))
        ≤ (1 / 6 : ℝ) ^ (2 * k) /
          ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2) *
            (oddProd n k * ((2 * (n + k) + 1 : ℕ) : ℝ))) := by
            exact div_le_div_of_nonneg_right hnum_le (le_of_lt hpos_d1)
      _ ≤ (1 / 6 : ℝ) ^ (2 * k) / ((k.factorial : ℝ) * (2 : ℝ) ^ k * oddProd n k) := by
            rw [Nat.cast_mul]
            exact div_le_div_of_nonneg_left (by positivity) hpos_d hden_ge
  -- Pair consecutive terms: `H n (1/6) = ∑' j, (u (2j) - u (2j + 1))`!
  have hs := summable_signed_besselTerm n (1 / 6)
  have hpair : besselH n (1 / 6) =
      ∑' j : ℕ, (besselTerm n (1 / 6) (2 * j) - besselTerm n (1 / 6) (2 * j + 1)) := by
    unfold besselH
    have hev : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j) * besselTerm n (1 / 6) (2 * j)) :=
      hs.comp_injective (fun a b h => by omega)
    have hodd : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1) * besselTerm n (1 / 6) (2 * j + 1)) :=
      hs.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ k * besselTerm n (1 / 6) k) hev hodd,
      ← hev.tsum_add hodd]
    refine tsum_congr (fun j => ?_)
    have h1 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, h2]; ring
  have hpair_nonneg : ∀ j : ℕ, 0 ≤ besselTerm n (1 / 6) (2 * j) - besselTerm n (1 / 6) (2 * j + 1) :=
    fun j => sub_nonneg.mpr (hdec (2 * j))
  have hpair_summable : Summable (fun j : ℕ =>
      besselTerm n (1 / 6) (2 * j) - besselTerm n (1 / 6) (2 * j + 1)) := by
    have h1 : Summable (fun j : ℕ => besselTerm n (1 / 6) (2 * j)) :=
      (summable_besselTerm n (1 / 6)).comp_injective (fun a b h => by omega)
    have h2 : Summable (fun j : ℕ => besselTerm n (1 / 6) (2 * j + 1)) :=
      (summable_besselTerm n (1 / 6)).comp_injective (fun a b h => by omega)
    exact h1.sub h2
  constructor
  · rw [hpair, hpair_summable.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' j : ℕ,
        (besselTerm n (1 / 6) (2 * (j + 1)) - besselTerm n (1 / 6) (2 * (j + 1) + 1)) :=
      tsum_nonneg (fun j => hpair_nonneg (j + 1))
    have hu0 : besselTerm n (1 / 6) 0 = 1 := by simp [besselTerm, oddProd]
    have hu1 : besselTerm n (1 / 6) 1 ≤ 1 / 72 := by
      unfold besselTerm oddProd
      simp only [Finset.prod_range_one, Nat.add_zero, Nat.factorial_one, Nat.cast_one, pow_one]
      have hge : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      have hden : (2 : ℝ) ≤ 1 * 2 * ((2 * n + 1 : ℕ) : ℝ) := by linarith
      calc
        (1 / 6 : ℝ) ^ (2 * 1) / ((1 : ℝ) * 2 * ((2 * n + 1 : ℕ) : ℝ))
          ≤ (1 / 6 : ℝ) ^ (2 * 1) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 1 / 72 := by norm_num
    simp only [mul_zero, zero_add] at *
    linarith
  · -- Upper bound: `H n (1/6) = u 0 - ∑' j, (u (2j + 1) - u (2j + 2)) ≤ u 0 = 1`!
    unfold besselH
    rw [hs.tsum_eq_zero_add]
    have hu0 : (-1 : ℝ) ^ 0 * besselTerm n (1 / 6) 0 = 1 := by simp [besselTerm, oddProd]
    rw [hu0]
    have hshift : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * besselTerm n (1 / 6) (k + 1)) :=
      hs.comp_injective (fun a b h => by omega)
    have hev2 : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1) * besselTerm n (1 / 6) (2 * j + 1)) :=
      hshift.comp_injective (fun a b h => by omega)
    have hodd2 : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1 + 1) * besselTerm n (1 / 6) (2 * j + 1 + 1)) :=
      hshift.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ (k + 1) * besselTerm n (1 / 6) (k + 1)) hev2 hodd2,
      ← hev2.tsum_add hodd2]
    have hle0 : ∑' j : ℕ,
        ((-1 : ℝ) ^ (2 * j + 1) * besselTerm n (1 / 6) (2 * j + 1) +
         (-1 : ℝ) ^ (2 * j + 1 + 1) * besselTerm n (1 / 6) (2 * j + 1 + 1)) ≤ 0 := by
      have hneg : ∀ j : ℕ,
          (-1 : ℝ) ^ (2 * j + 1) * besselTerm n (1 / 6) (2 * j + 1) +
          (-1 : ℝ) ^ (2 * j + 1 + 1) * besselTerm n (1 / 6) (2 * j + 1 + 1) ≤ 0 := by
        intro j
        have h1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
        rw [h1, h2]
        have := hdec (2 * j + 1)
        linarith
      exact tsum_nonpos hneg
    linarith

/-- Lambert ratio `T n = (1/6) * H (n + 1) (1/6) / ((2n + 1) * H n (1/6))`. -/
private noncomputable def lambertT (n : ℕ) : ℝ :=
  (1 / 6 : ℝ) * besselH (n + 1) (1 / 6) / (((2 * n + 1 : ℕ) : ℝ) * besselH n (1 / 6))

private lemma lambertT_zero : lambertT 0 = Real.tan (1 / 6) := by
  unfold lambertT
  rw [Real.tan_eq_sin_div_cos, ← besselH_zero, ← mul_besselH_one]
  simp

private lemma lambertT_bounds (n : ℕ) : 0 < lambertT n ∧ lambertT n < 1 / 2 := by
  unfold lambertT
  have hb0 := besselH_bounds n
  have hb1 := besselH_bounds (n + 1)
  have hden : 0 < ((2 * n + 1 : ℕ) : ℝ) * besselH n (1 / 6) := by
    have : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    nlinarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_iff₀ hden]
  have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  nlinarith

private lemma lambertT_rec (n : ℕ) :
    (lambertT n)⁻¹ = (12 * (n : ℝ) + 6) - lambertT (n + 1) := by
  have hrec := besselH_rec n (1 / 6)
  have hH0 : besselH n (1 / 6) ≠ 0 := by linarith [(besselH_bounds n).1]
  have hH1 : besselH (n + 1) (1 / 6) ≠ 0 := by linarith [(besselH_bounds (n + 1)).1]
  have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrec' : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) *
      (besselH n (1 / 6) - besselH (n + 1) (1 / 6)) =
      -(1 / 6 : ℝ) ^ 2 * besselH (n + 2) (1 / 6) := by
    rw [hrec]; field_simp
  unfold lambertT
  rw [inv_div]
  have h2n3 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h2n3]
  field_simp
  have h2n1 : ((2 * n + 1 : ℕ) : ℝ) * 6 = 12 * (n : ℝ) + 6 := by push_cast; ring
  linear_combination 36 * hrec' + 6 * ((2 * n + 3 : ℕ) : ℝ) * besselH (n + 1) (1 / 6) * h2n1

private lemma cfRem_even_odd (n : ℕ) (hn : 1 ≤ n) :
    cfRem (Real.tan (1 / 6)) (2 * n) = (1 - lambertT n)⁻¹ ∧
    cfRem (Real.tan (1 / 6)) (2 * n + 1) = (12 * (n : ℝ) + 4) + (1 - lambertT (n + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hstep_even : cfRem (Real.tan (1 / 6)) (2 * (m + 1)) = (1 - lambertT (m + 1))⁻¹ := by
      cases m with
      | zero =>
        have hr0 : cfRem (Real.tan (1 / 6)) 0 = lambertT 0 := by simp [cfRem, lambertT_zero]
        have hf0 : ⌊cfRem (Real.tan (1 / 6)) 0⌋ = 0 := by
          rw [hr0, Int.floor_eq_iff]; have := lambertT_bounds 0; norm_num; constructor <;> linarith
        have hr1 : cfRem (Real.tan (1 / 6)) 1 = 5 + (1 - lambertT 1) := by
          change (cfRem (Real.tan (1 / 6)) 0 - (⌊cfRem (Real.tan (1 / 6)) 0⌋ : ℝ))⁻¹ = _
          rw [hf0, hr0, Int.cast_zero, sub_zero, lambertT_rec 0]
          norm_num; ring
        have hf1 : ⌊cfRem (Real.tan (1 / 6)) 1⌋ = 5 := by
          rw [hr1, Int.floor_eq_iff]; have := lambertT_bounds 1; norm_num; constructor <;> linarith
        change (cfRem (Real.tan (1 / 6)) 1 - (⌊cfRem (Real.tan (1 / 6)) 1⌋ : ℝ))⁻¹ = _
        rw [hf1, hr1]
        norm_num
      | succ m' =>
        have hprev := (ih (by omega)).2
        have hfl : ⌊cfRem (Real.tan (1 / 6)) (2 * (m' + 1) + 1)⌋ = 12 * ((m' + 1 : ℕ) : ℤ) + 4 := by
          rw [hprev, Int.floor_eq_iff]
          have hb := lambertT_bounds (m' + 2)
          push_cast
          constructor <;> linarith
        have h2eq : 2 * (m' + 1 + 1) = (2 * (m' + 1) + 1) + 1 := by omega
        rw [h2eq, cfRem, hfl, hprev]
        congr 1
        push_cast
        ring
    refine ⟨hstep_even, ?_⟩
    have hb := lambertT_bounds (m + 1)
    have hfl_even : ⌊cfRem (Real.tan (1 / 6)) (2 * (m + 1))⌋ = 1 := by
      rw [hstep_even, Int.floor_eq_iff]
      have hpos : 0 < 1 - lambertT (m + 1) := by linarith
      constructor
      · norm_num
        rw [le_inv_comm₀ zero_lt_one hpos]
        linarith
      · norm_num
        rw [inv_lt_comm₀ hpos (by norm_num)]
        linarith
    rw [cfRem, hfl_even, hstep_even]
    have hpos : 0 < 1 - lambertT (m + 1) := by linarith
    have hTpos : 0 < lambertT (m + 1) := hb.1
    have hsimp : ((1 - lambertT (m + 1))⁻¹ - (1 : ℝ))⁻¹ = (lambertT (m + 1))⁻¹ - 1 := by
      field_simp [hpos.ne', hTpos.ne']
      ring
    rw [Int.cast_one, hsimp, lambertT_rec (m + 1)]
    push_cast
    ring

lemma solve_a019429 :
    cfCoeff (Real.tan (1 / 6)) 0 = 0 ∧
    cfCoeff (Real.tan (1 / 6)) 1 = 5 ∧
    (∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n) = 1) ∧
    (∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n + 1) = 12 * (n : ℤ) + 4) ∧
    (∀ n : ℕ, 2 ≤ n →
      2 * cfCoeff (Real.tan (1 / 6)) n =
        -1 + 3 * (-1 : ℤ) ^ n - 6 * (-1 + (-1 : ℤ) ^ n) * (n : ℤ)) ∧
    (∀ n : ℕ, 6 ≤ n →
      cfCoeff (Real.tan (1 / 6)) n =
        2 * cfCoeff (Real.tan (1 / 6)) (n - 2) - cfCoeff (Real.tan (1 / 6)) (n - 4)) := by
  have hc0 : cfCoeff (Real.tan (1 / 6)) 0 = 0 := by
    unfold cfCoeff cfRem
    rw [← lambertT_zero, Int.floor_eq_iff]
    have := lambertT_bounds 0
    norm_num
    constructor <;> linarith
  have hc1 : cfCoeff (Real.tan (1 / 6)) 1 = 5 := by
    unfold cfCoeff
    have hr1 : cfRem (Real.tan (1 / 6)) 1 = 5 + (1 - lambertT 1) := by
      simp only [cfRem]
      have hf0 : ⌊Real.tan (1 / 6)⌋ = 0 := hc0
      rw [hf0, Int.cast_zero, sub_zero, ← lambertT_zero, lambertT_rec 0]
      norm_num; ring
    rw [hr1, Int.floor_eq_iff]
    have := lambertT_bounds 1
    norm_num
    constructor <;> linarith
  have hce : ∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n) = 1 := by
    intro n hn
    unfold cfCoeff
    rw [(cfRem_even_odd n hn).1, Int.floor_eq_iff]
    have hb := lambertT_bounds n
    have hpos : 0 < 1 - lambertT n := by linarith
    constructor
    · norm_num; rw [le_inv_comm₀ zero_lt_one hpos]; linarith
    · norm_num; rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  have hco : ∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n + 1) = 12 * (n : ℤ) + 4 := by
    intro n hn
    unfold cfCoeff
    rw [(cfRem_even_odd n hn).2, Int.floor_eq_iff]
    have hb := lambertT_bounds (n + 1)
    push_cast
    constructor <;> linarith
  refine ⟨hc0, hc1, hce, hco, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      rw [show k + k = 2 * k by omega, hce k hk]
      have h1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [h1]; ring
    · have hk : 1 ≤ k := by omega
      rw [hco k hk]
      have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1]; push_cast; ring
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 3 ≤ k := by omega
      rw [show k + k = 2 * k by omega,
        show 2 * k - 2 = 2 * (k - 1) by omega,
        show 2 * k - 4 = 2 * (k - 2) by omega,
        hce k (by omega), hce (k - 1) (by omega), hce (k - 2) (by omega)]
      rfl
    · have hk : 3 ≤ k := by omega
      rw [show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega,
        show 2 * k + 1 - 4 = 2 * (k - 2) + 1 by omega,
        hco k (by omega), hco (k - 1) (by omega), hco (k - 2) (by omega)]
      have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [h1, h2]
      ring

end OMA.P_oeis_a019429

theorem OMA.solution : type_of% @OMA.S_oeis_a019429.main :=
  OMA.P_oeis_a019429.solve_a019429
