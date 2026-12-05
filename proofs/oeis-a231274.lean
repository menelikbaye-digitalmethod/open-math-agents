import OMAStatements.S_oeis_a231274
import Mathlib

open Finset

/-!
# OEIS A231274: Bala's second expression for the generating function Sum_n x^n prod_{k<=n} (k+x)/(1-kx-x^2)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Work with a parameter r (any power series): a_n(r) = x^n prod_{k<n} (r+k)/(1-(r+k)x) and b_n(r) =
(2x)^n (r)_n / prod_{k=1..n} (1+kx), where (r)_n = r(r+1)...(r+n-1); the claim is the case r = 1+x.
Shifting r by 1 gives (1-rx) a_(n+1)(r) = rx a_n(r+1), r b_n(r+1) = (r+n) b_n(r) and (1+(n+1)x)
b_(n+1)(r) = 2rx b_n(r+1), hence for the partial sums A_n(r), B_n(r): (1-rx) A_(n+1)(r) = 1 - rx +
rx A_n(r+1) and (1-rx) B_n(r) = 1 + rx B_(n-1)(r+1) - rx b_n(r+1). So D_n(r) = 2 A_n(r) - 1 - B_n(r)
satisfies (1-rx) D_(n+1)(r) = rx D_n(r+1) plus a multiple of x^(n+2), and by induction on n, for all
r at once, x^(n+1) divides D_n(r). Since 1-rx is a unit this gives the coefficient identity for
degrees up to n; no infinite sums are needed.
-/

open OMA.S_oeis_a231274

namespace OMA.A231274Proof

open PowerSeries

/- Work directly over power series, with an arbitrary series r as parameter.
The two term families satisfy shift identities in r.  The bTerm identity
telescopes in finite sums; together the identities imply that the difference
of the partial sums through n is divisible by X^(n+1).  Finally set r = 1 + X.
No infinite sums or exponential generating functions are needed. -/

abbrev PS := PowerSeries ℚ

noncomputable def rising (r : PS) (n : ℕ) : PS :=
  ∏ k ∈ range n, (r + (k : PS))

noncomputable def aTerm (r : PS) (n : ℕ) : PS :=
  X ^ n * ∏ k ∈ range n, ((r + (k : PS)) * (1 - (r + (k : PS)) * X)⁻¹)

noncomputable def bTerm (r : PS) (n : ℕ) : PS :=
  (2 * X) ^ n * rising r n *
    ∏ k ∈ range n, (1 + ((k : PS) + 1) * X)⁻¹

lemma rising_succ (r : PS) (n : ℕ) :
    rising r (n + 1) = rising r n * (r + (n : PS)) := by
  simp only [rising, prod_range_succ]

lemma rising_shift (r : PS) (n : ℕ) :
    rising r (n + 1) = r * rising (r + 1) n := by
  unfold rising
  rw [prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  have h : (∏ k ∈ range n, (r + ((k : PS) + 1))) =
      ∏ k ∈ range n, (r + 1 + (k : PS)) := by
    apply prod_congr rfl
    intro k hk
    ring
  rw [h, mul_comm]

lemma rising_balance (r : PS) (n : ℕ) :
    r * rising (r + 1) n = (r + (n : PS)) * rising r n := by
  rw [← rising_shift, rising_succ, mul_comm]

lemma aTerm_zero (r : PS) : aTerm r 0 = 1 := by
  simp [aTerm]

lemma bTerm_zero (r : PS) : bTerm r 0 = 1 := by
  simp [bTerm, rising]

lemma aTerm_shift (r : PS) (n : ℕ) :
    (1 - r * X) * aTerm r (n + 1) = r * X * aTerm (r + 1) n := by
  unfold aTerm
  rw [prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  have h : (∏ k ∈ range n,
      (r + ((k : PS) + 1)) * (1 - (r + ((k : PS) + 1)) * X)⁻¹) =
      ∏ k ∈ range n,
        (r + 1 + (k : PS)) * (1 - (r + 1 + (k : PS)) * X)⁻¹ := by
    apply prod_congr rfl
    intro k hk
    have he : r + ((k : PS) + 1) = r + 1 + (k : PS) := by ring
    rw [he]
  rw [h, pow_succ]
  have hu : (1 - r * X) * (1 - r * X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc
    _ = ((1 - r * X) * (1 - r * X)⁻¹) *
        (r * X * (X ^ n * ∏ k ∈ range n,
          (r + 1 + (k : PS)) * (1 - (r + 1 + (k : PS)) * X)⁻¹)) := by ring
    _ = _ := by rw [hu, one_mul]

lemma bTerm_shift (r : PS) (n : ℕ) :
    r * bTerm (r + 1) n = (r + (n : PS)) * bTerm r n := by
  unfold bTerm
  have h := rising_balance r n
  calc
    _ = (2 * X) ^ n * (r * rising (r + 1) n) *
        ∏ k ∈ range n, (1 + ((k : PS) + 1) * X)⁻¹ := by ring
    _ = _ := by rw [h]; ring

lemma bTerm_succ (r : PS) (n : ℕ) :
    (1 + ((n : PS) + 1) * X) * bTerm r (n + 1) =
      2 * r * X * bTerm (r + 1) n := by
  unfold bTerm
  rw [rising_shift, prod_range_succ, pow_succ]
  have hu : (1 + ((n : PS) + 1) * X) * (1 + ((n : PS) + 1) * X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc
    _ = ((1 + ((n : PS) + 1) * X) * (1 + ((n : PS) + 1) * X)⁻¹) *
        (2 * r * X * ((2 * X) ^ n * rising (r + 1) n *
          ∏ k ∈ range n, (1 + ((k : PS) + 1) * X)⁻¹)) := by ring
    _ = _ := by rw [hu, one_mul]

lemma bTerm_balance (r : PS) (n : ℕ) :
    (1 - r * X) * bTerm r (n + 1) =
      2 * r * X * bTerm (r + 1) n - r * X * bTerm (r + 1) (n + 1) := by
  have hs := bTerm_succ r n
  have ht := bTerm_shift r (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at ht
  calc
    _ = (1 + ((n : PS) + 1) * X) * bTerm r (n + 1) -
        X * ((r + ((n : PS) + 1)) * bTerm r (n + 1)) := by ring
    _ = _ := by rw [hs, ← ht]; ring

lemma aSum_shift (r : PS) (n : ℕ) :
    (1 - r * X) * (∑ k ∈ range (n + 2), aTerm r k) =
      1 - r * X + r * X * ∑ k ∈ range (n + 1), aTerm (r + 1) k := by
  rw [sum_range_succ']
  rw [mul_add, aTerm_zero, mul_one, mul_sum]
  simp_rw [aTerm_shift]
  rw [← mul_sum]
  ring

lemma bSum_shift (r : PS) (n : ℕ) :
    (1 - r * X) * (∑ k ∈ range (n + 1), bTerm r k) =
      1 + r * X * (∑ k ∈ range n, bTerm (r + 1) k) -
        r * X * bTerm (r + 1) n := by
  induction n with
  | zero => simp [bTerm_zero]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, bTerm_balance]
    rw [sum_range_succ]
    ring

lemma bTerm_dvd (r : PS) (n : ℕ) : (X : PS) ^ n ∣ bTerm r n := by
  refine ⟨2 ^ n * rising r n *
    ∏ k ∈ range n, (1 + ((k : PS) + 1) * X)⁻¹, ?_⟩
  simp only [bTerm, mul_pow]
  ring

/- Multiplying the difference at n+1 by the unit 1-r*X gives r*X times
the difference at n with parameter r+1, plus r*X*bTerm (r+1) (n+1).
Both terms therefore acquire the required extra factor of X. -/
lemma difference_dvd (r : PS) (n : ℕ) :
    (X : PS) ^ (n + 1) ∣
      2 * (∑ k ∈ range (n + 1), aTerm r k) - 1 -
        ∑ k ∈ range (n + 1), bTerm r k := by
  induction n generalizing r with
  | zero => norm_num [aTerm_zero, bTerm_zero]
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (r + 1)
    obtain ⟨v, hv⟩ := bTerm_dvd (r + 1) (n + 1)
    have he : (1 - r * X) *
        (2 * (∑ k ∈ range (n + 2), aTerm r k) - 1 -
          ∑ k ∈ range (n + 2), bTerm r k) =
        r * X *
          ((2 * (∑ k ∈ range (n + 1), aTerm (r + 1) k) - 1 -
            ∑ k ∈ range (n + 1), bTerm (r + 1) k) +
            bTerm (r + 1) (n + 1)) := by
      calc
        _ = 2 * ((1 - r * X) * ∑ k ∈ range (n + 2), aTerm r k) -
            (1 - r * X) -
            (1 - r * X) * (∑ k ∈ range (n + 2), bTerm r k) := by ring
        _ = _ := by rw [aSum_shift, bSum_shift]; ring
    refine ⟨(1 - r * X)⁻¹ * r * (u + v), ?_⟩
    change 2 * (∑ k ∈ range (n + 2), aTerm r k) - 1 -
        (∑ k ∈ range (n + 2), bTerm r k) = _
    calc
      _ = (1 - r * X)⁻¹ * ((1 - r * X) *
          (2 * (∑ k ∈ range (n + 2), aTerm r k) - 1 -
            ∑ k ∈ range (n + 2), bTerm r k)) := by
        rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]
      _ = _ := by rw [he, hu, hv, pow_succ]; ring

lemma prod_Icc_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ k ∈ Icc 1 n, f k) = ∏ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), prod_range_succ, ih]

lemma aTerm_specialize (n : ℕ) : aTerm (1 + X) n = titleTerm n := by
  unfold aTerm titleTerm
  rw [prod_Icc_range]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp only [Nat.cast_add, Nat.cast_one]
  have h₁ : (1 + X : PS) + (k : PS) = (k : PS) + 1 + X := by ring
  have h₂ : (1 - ((1 + X : PS) + (k : PS)) * X) =
      1 - ((k : PS) + 1) * X - X ^ 2 := by ring
  rw [h₂, h₁]

lemma bTerm_specialize (n : ℕ) : bTerm (1 + X) n = conjTerm n := by
  unfold bTerm rising conjTerm
  rw [prod_Icc_range, prod_mul_distrib, mul_assoc]
  congr 1
  congr 1
  · apply prod_congr rfl
    intro k hk
    push_cast
    ring
  · apply prod_congr rfl
    intro k hk
    simp only [Nat.cast_add, Nat.cast_one]

end OMA.A231274Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a231274.main := by
  intro m N hm
  have hd := OMA.A231274Proof.difference_dvd (1 + PowerSeries.X) N
  simp_rw [OMA.A231274Proof.aTerm_specialize, OMA.A231274Proof.bTerm_specialize] at hd
  have hz := PowerSeries.X_pow_dvd_iff.mp hd m (by omega)
  simp only [map_sub] at hz
  rw [map_add]
  linarith
