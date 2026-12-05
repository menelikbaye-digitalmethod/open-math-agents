import OMAStatements.S_oeis_a231352
import Mathlib

/-!
# OEIS A231352: Bala's second expression for the generating function Sum_n x^n prod_{k<=n} (k-x)/(1-kx+x^2)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Work with a parameter r (any power series): a_n(r) = x^n prod_{k<n} (r+k)/(1-(r+k)x) and b_n(r) =
(2x)^n (r)_n / prod_{k=1..n} (1+kx), where (r)_n = r(r+1)...(r+n-1); the claim is the case r = 1-x.
Shifting r by 1 gives (1-rx) a_(n+1)(r) = rx a_n(r+1), r b_n(r+1) = (r+n) b_n(r) and (1+(n+1)x)
b_(n+1)(r) = 2rx b_n(r+1), hence for the partial sums A_n(r), B_n(r): (1-rx) A_(n+1)(r) = 1 - rx +
rx A_n(r+1) and (1-rx) B_n(r) = 1 + rx B_(n-1)(r+1) - rx b_n(r+1). So D_n(r) = 2 A_n(r) - 1 - B_n(r)
satisfies (1-rx) D_(n+1)(r) = rx D_n(r+1) plus a multiple of x^(n+2), and by induction on n, for all
r at once, x^(n+1) divides D_n(r). Since 1-rx is a unit this gives the coefficient identity for
degrees up to n; no infinite sums are needed.
-/

open OMA.S_oeis_a231352

namespace OMA.A231352Proof

open PowerSeries

noncomputable def L (a : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  X ^ n * ∏ k ∈ Finset.range n,
    ((a + (k : PowerSeries ℚ)) * (1 - (a + (k : PowerSeries ℚ)) * X)⁻¹)

noncomputable def P (a : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.range n, (a + (k : PowerSeries ℚ))

noncomputable def R (a : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  (2 * X) ^ n * P a n * ∏ k ∈ Finset.range n, (1 + ((k : PowerSeries ℚ) + 1) * X)⁻¹

noncomputable def LS (a : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (n + 1), L a k

noncomputable def RS (a : PowerSeries ℚ) (n : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (n + 1), R a k

lemma cancel_left (a : PowerSeries ℚ) : (1 - a * X) * (1 - a * X)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

lemma cancel_right (n : ℕ) :
    (1 + ((n : PowerSeries ℚ) + 1) * X) *
      (1 + ((n : PowerSeries ℚ) + 1) * X)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

lemma L_zero (a : PowerSeries ℚ) : L a 0 = 1 := by simp [L]

lemma R_zero (a : PowerSeries ℚ) : R a 0 = 1 := by simp [R, P]

lemma P_succ (a : PowerSeries ℚ) (n : ℕ) : P a (n + 1) = P a n * (a + n) := by
  simp [P, Finset.prod_range_succ]

lemma P_shift (a : PowerSeries ℚ) (n : ℕ) :
    a * P (a + 1) n = (a + n) * P a n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P_succ, P_succ, Nat.cast_add, Nat.cast_one]
    calc
      a * (P (a + 1) n * (a + 1 + n)) =
          (a * P (a + 1) n) * (a + (n + 1)) := by ring
      _ = (a + n) * P a n * (a + (n + 1)) := by rw [ih]
      _ = (a + (n + 1)) * (P a n * (a + n)) := by ring

lemma R_shift (a : PowerSeries ℚ) (n : ℕ) :
    a * R (a + 1) n = (a + n) * R a n := by
  unfold R
  calc
    _ = (2 * X) ^ n * (a * P (a + 1) n) *
        ∏ k ∈ Finset.range n, (1 + ((k : PowerSeries ℚ) + 1) * X)⁻¹ := by ring
    _ = _ := by rw [P_shift]; ring

lemma R_step (a : PowerSeries ℚ) (n : ℕ) :
    (1 + ((n : PowerSeries ℚ) + 1) * X) * R a (n + 1) =
      2 * X * (a + (n : PowerSeries ℚ)) * R a n := by
  unfold R
  rw [P_succ, pow_succ, Finset.prod_range_succ]
  calc
    _ = ((1 + ((n : PowerSeries ℚ) + 1) * X) *
        (1 + ((n : PowerSeries ℚ) + 1) * X)⁻¹) *
        (2 * X * (a + (n : PowerSeries ℚ)) * ((2 * X) ^ n * P a n *
        ∏ k ∈ Finset.range n, (1 + ((k : PowerSeries ℚ) + 1) * X)⁻¹)) := by ring
    _ = _ := by rw [cancel_right, one_mul]

lemma L_step (a : PowerSeries ℚ) (n : ℕ) :
    (1 - a * X) * L a (n + 1) = a * X * L (a + 1) n := by
  unfold L
  rw [Finset.prod_range_succ', pow_succ]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  have hp : (∏ k ∈ Finset.range n,
      ((a + ((k : PowerSeries ℚ) + 1)) *
        (1 - (a + ((k : PowerSeries ℚ) + 1)) * X)⁻¹)) =
      ∏ k ∈ Finset.range n,
      ((a + 1 + (k : PowerSeries ℚ)) *
        (1 - (a + 1 + (k : PowerSeries ℚ)) * X)⁻¹) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [show a + ((k : PowerSeries ℚ) + 1) = a + 1 + k by ring]
  rw [hp]
  calc
    _ = ((1 - a * X) * (1 - a * X)⁻¹) *
        (a * X * (X ^ n * ∏ k ∈ Finset.range n,
        ((a + 1 + (k : PowerSeries ℚ)) *
          (1 - (a + 1 + (k : PowerSeries ℚ)) * X)⁻¹))) := by ring
    _ = _ := by rw [cancel_left, one_mul]

lemma LS_step (a : PowerSeries ℚ) (n : ℕ) :
    (1 - a * X) * LS a (n + 1) = 1 - a * X + a * X * LS (a + 1) n := by
  unfold LS
  rw [Finset.sum_range_succ']
  simp only [L_zero, mul_add, mul_one, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact L_step a k

lemma RS_telescope (a : PowerSeries ℚ) (n : ℕ) :
    (1 - a * X) * RS a n =
      1 + a * X * RS (a + 1) n - 2 * X * (a + (n : PowerSeries ℚ)) * R a n := by
  induction n with
  | zero => simp [RS, R_zero]; ring
  | succ n ih =>
    have hs : ∀ b, RS b (n + 1) = RS b n + R b (n + 1) := by
      intro b
      exact Finset.sum_range_succ _ _
    rw [hs, hs, mul_add, ih]
    have ht := R_step a n
    have hu := R_shift a (n + 1)
    simp only [Nat.cast_add, Nat.cast_one] at hu ⊢
    linear_combination ht - X * hu

lemma RS_step (a : PowerSeries ℚ) (n : ℕ) :
    (1 - a * X) * RS a (n + 1) =
      1 + a * X * RS (a + 1) n -
        X * (a + ((n : PowerSeries ℚ) + 1)) * R a (n + 1) := by
  rw [RS_telescope]
  have hs : RS (a + 1) (n + 1) = RS (a + 1) n + R (a + 1) (n + 1) :=
    Finset.sum_range_succ _ _
  rw [hs]
  have hu := R_shift a (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at hu ⊢
  linear_combination X * hu

lemma R_dvd (a : PowerSeries ℚ) (n : ℕ) : (X : PowerSeries ℚ) ^ n ∣ R a n := by
  refine ⟨2 ^ n * P a n *
    ∏ k ∈ Finset.range n, (1 + ((k : PowerSeries ℚ) + 1) * X)⁻¹, ?_⟩
  unfold R
  rw [mul_pow]
  ring

lemma error_dvd (n : ℕ) (a : PowerSeries ℚ) :
    (X : PowerSeries ℚ) ^ (n + 1) ∣ 2 * LS a n - 1 - RS a n := by
  induction n generalizing a with
  | zero => norm_num [LS, RS, L_zero, R_zero]
  | succ n ih =>
    have he : (1 - a * X) * (2 * LS a (n + 1) - 1 - RS a (n + 1)) =
        a * X * (2 * LS (a + 1) n - 1 - RS (a + 1) n) +
          X * (a + ((n : PowerSeries ℚ) + 1)) * R a (n + 1) := by
      linear_combination 2 * LS_step a n - RS_step a n
    obtain ⟨u, hu⟩ := ih (a + 1)
    obtain ⟨v, hv⟩ := R_dvd a (n + 1)
    refine ⟨(1 - a * X)⁻¹ * (a * u + (a + ((n : PowerSeries ℚ) + 1)) * v), ?_⟩
    have hc : (1 - a * X)⁻¹ * (1 - a * X) = 1 :=
      PowerSeries.inv_mul_cancel _ (by simp)
    calc
      _ = (1 - a * X)⁻¹ * ((1 - a * X) *
          (2 * LS a (n + 1) - 1 - RS a (n + 1))) := by rw [← mul_assoc, hc, one_mul]
      _ = _ := by rw [he, hu, hv, pow_succ]; ring

lemma prod_Icc_range (f : ℕ → PowerSeries ℚ) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, f k) = ∏ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

lemma title_eq (n : ℕ) : titleTerm n = L (1 - X) n := by
  unfold titleTerm L
  rw [prod_Icc_range]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Nat.cast_add, Nat.cast_one]
  have hnum : (k : PowerSeries ℚ) + 1 - X = 1 - X + (k : PowerSeries ℚ) := by ring
  have hden : 1 - ((k : PowerSeries ℚ) + 1) * X + X ^ 2 =
      1 - (1 - X + (k : PowerSeries ℚ)) * X := by ring
  rw [hnum, hden]

lemma conj_eq (n : ℕ) : conjTerm n = R (1 - X) n := by
  unfold conjTerm R P
  rw [prod_Icc_range, Finset.prod_mul_distrib]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  ring

end OMA.A231352Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a231352.main := by
  intro m N hm
  have hd := OMA.A231352Proof.error_dvd N (1 - PowerSeries.X)
  have hz := PowerSeries.X_pow_dvd_iff.mp hd m (by omega)
  simp only [OMA.A231352Proof.LS, OMA.A231352Proof.RS,
    ← OMA.A231352Proof.title_eq, ← OMA.A231352Proof.conj_eq, map_sub] at hz
  rw [map_add]
  exact sub_eq_zero.mp (by linear_combination hz)
