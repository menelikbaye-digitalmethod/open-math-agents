import OMAStatements.S_oeis_a193655

open PowerSeries

-- Problem: A193655: Q-residue of the triangle p(n,k)=floor(1/2+(n+1)/(n+k+2)/2), 0<=k<=n, where Q is the triangular array (t(i,j)) given by t(i,j)=1.  (See Comments.)
-- Upstream: formal-conjectures statements/oeis-a193655.lean:0 (declaration OMA.S_oeis_a193655.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: 2 p(n,k) = (n+1)(n+k+2) + e(n,k) with e(n,k) = (n+1)(n+k+2) mod 2. The sums
-- Sum_k r(n-k) = 2^n, Sum_k k r(n-k) = 2^n - 1 and Sum_k (k mod 2) r(n-k) = (2^n - (-1)^n)/3 follow
-- by induction (peel off k = 0), and e(n,k) = k mod 2 for even n, 0 for odd n. This gives
-- a(n) = (n+1)((n+3)2^n - 1)/2 + (1 + (-1)^n)(2^n - 1)/12, hence the recurrence of order 7 with
-- characteristic polynomial (1+x)(2x+1)(x-1)^2(2x-1)^3; the g.f. follows by comparing coefficients.

open OMA.S_oeis_a193655 in
theorem OMA.solution : type_of% @OMA.S_oeis_a193655.main := by
  have hrs : ∀ m : ℕ, ((r (m + 1) : ℕ) : ℚ) = 2 ^ m := by
    intro m
    simp [r]
  have Ta : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((r (n - k) : ℕ) : ℚ) = 2 ^ n := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have e : ∀ k ∈ Finset.range (n + 1),
          ((r (n + 1 - (k + 1)) : ℕ) : ℚ) = ((r (n - k) : ℕ) : ℚ) := by
        intro k _
        rw [Nat.add_sub_add_right]
      rw [Finset.sum_congr rfl e, ih, Nat.sub_zero, hrs n]
      ring
  have Tb : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℚ) * ((r (n - k) : ℕ) : ℚ) =
      2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have e : ∀ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * ((r (n + 1 - (k + 1)) : ℕ) : ℚ) =
            (k : ℚ) * ((r (n - k) : ℕ) : ℚ) + ((r (n - k) : ℕ) : ℚ) := by
        intro k _
        rw [Nat.add_sub_add_right]
        push_cast
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih, Ta n, Nat.cast_zero, zero_mul]
      ring
  have mod1 : ∀ k : ℕ, (((k + 1) % 2 : ℕ) : ℚ) = 1 - ((k % 2 : ℕ) : ℚ) := by
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h, show (k + 1) % 2 = 1 by omega]
      norm_num
    · rw [h, show (k + 1) % 2 = 0 by omega]
      norm_num
  have Tc : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ((k % 2 : ℕ) : ℚ) * ((r (n - k) : ℕ) : ℚ) =
      (2 ^ n - (-1) ^ n) / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have e : ∀ k ∈ Finset.range (n + 1),
          (((k + 1) % 2 : ℕ) : ℚ) * ((r (n + 1 - (k + 1)) : ℕ) : ℚ) =
            ((r (n - k) : ℕ) : ℚ) - ((k % 2 : ℕ) : ℚ) * ((r (n - k) : ℕ) : ℚ) := by
        intro k _
        rw [Nat.add_sub_add_right, mod1 k]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ih, Ta n, Nat.zero_mod, Nat.cast_zero,
        zero_mul]
      ring
  have E : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      ((((n + 1) * (n + k + 2)) % 2 : ℕ) : ℚ) * ((r (n - k) : ℕ) : ℚ) =
        (1 + (-1) ^ n) * (2 ^ n - 1) / 6 := by
    intro n
    obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t ∨ n = 2 * t + 1 := ⟨n / 2, by omega⟩
    · have e : ∀ k ∈ Finset.range (2 * t + 1),
          ((((2 * t + 1) * (2 * t + k + 2)) % 2 : ℕ) : ℚ) * ((r (2 * t - k) : ℕ) : ℚ) =
            ((k % 2 : ℕ) : ℚ) * ((r (2 * t - k) : ℕ) : ℚ) := by
        intro k _
        rw [Nat.mul_mod, show (2 * t + 1) % 2 = 1 by omega,
          show (2 * t + k + 2) % 2 = k % 2 by omega, one_mul, Nat.mod_mod]
      rw [Finset.sum_congr rfl e, Tc (2 * t)]
      have h1 : ((-1 : ℚ)) ^ (2 * t) = 1 := by
        rw [pow_mul]
        norm_num
      rw [h1]
      ring
    · have e : ∀ k ∈ Finset.range (2 * t + 1 + 1),
          ((((2 * t + 1 + 1) * (2 * t + 1 + k + 2)) % 2 : ℕ) : ℚ) *
            ((r (2 * t + 1 - k) : ℕ) : ℚ) = 0 := by
        intro k _
        rw [Nat.mul_mod, show (2 * t + 1 + 1) % 2 = 0 by omega, zero_mul, Nat.zero_mod,
          Nat.cast_zero, zero_mul]
      rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
      have h1 : ((-1 : ℚ)) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [h1]
      ring
  have pt : ∀ n k : ℕ, 2 * ((p n k : ℕ) : ℚ) =
      ((n : ℚ) + 1) * ((n : ℚ) + k + 2) + ((((n + 1) * (n + k + 2)) % 2 : ℕ) : ℚ) := by
    intro n k
    have hx : ∀ x : ℕ, 2 * ((x + 1) / 2) = x + x % 2 := by
      intro x
      omega
    have h : 2 * p n k = (n + 1) * (n + k + 2) + ((n + 1) * (n + k + 2)) % 2 :=
      hx ((n + 1) * (n + k + 2))
    exact_mod_cast h
  have vq : ∀ n : ℕ, (a n : ℚ) = ((n : ℚ) + 1) * (((n : ℚ) + 3) * 2 ^ n - 1) / 2 +
      (1 + (-1) ^ n) * (2 ^ n - 1) / 12 := by
    intro n
    have h2 : 2 * (a n : ℚ) = ∑ k ∈ Finset.range (n + 1),
        (((n : ℚ) + 1) * ((n : ℚ) + 2) * ((r (n - k) : ℕ) : ℚ) +
          ((n : ℚ) + 1) * ((k : ℚ) * ((r (n - k) : ℕ) : ℚ)) +
          ((((n + 1) * (n + k + 2)) % 2 : ℕ) : ℚ) * ((r (n - k) : ℕ) : ℚ)) := by
      simp only [a, Nat.cast_sum, Nat.cast_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination ((r (n - k) : ℕ) : ℚ) * pt n k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Ta n, Tb n, E n] at h2
    linear_combination h2 / 2
  have hrec : ∀ k : ℕ, -(a (k + 7) : ℚ) + 5 * (a (k + 6) : ℚ) - 3 * (a (k + 5) : ℚ) -
      21 * (a (k + 4) : ℚ) + 36 * (a (k + 3) : ℚ) - 32 * (a (k + 1) : ℚ) + 16 * (a k : ℚ) = 0 := by
    intro k
    rw [vq (k + 7), vq (k + 6), vq (k + 5), vq (k + 4), vq (k + 3), vq (k + 1), vq k]
    push_cast
    ring
  have e1 : mk (fun n => (a n : ℚ)) *
      ((1 + X) * (2 * X + 1) * (X - 1) ^ 2 *
        (2 * X - 1) ^ 3) =
      (C : ℚ →+* PowerSeries ℚ) 5 *
          (mk (fun n => (a n : ℚ)) * X ^ 1)
        + (C : ℚ →+* PowerSeries ℚ) 36 *
          (mk (fun n => (a n : ℚ)) * X ^ 4)
        + (C : ℚ →+* PowerSeries ℚ) 16 *
          (mk (fun n => (a n : ℚ)) * X ^ 7)
        - mk (fun n => (a n : ℚ))
        - (C : ℚ →+* PowerSeries ℚ) 3 *
          (mk (fun n => (a n : ℚ)) * X ^ 2)
        - (C : ℚ →+* PowerSeries ℚ) 21 *
          (mk (fun n => (a n : ℚ)) * X ^ 3)
        - (C : ℚ →+* PowerSeries ℚ) 32 *
          (mk (fun n => (a n : ℚ)) * X ^ 6) := by
    simp only [map_ofNat]
    ring
  have e2 : (-1 - 2 * X + 3 * X ^ 2 + 9 * X ^ 3 -
      8 * X ^ 4 - 4 * X ^ 5 : PowerSeries ℚ) =
      X ^ 2 * (C : ℚ →+* PowerSeries ℚ) 3
        + X ^ 3 * (C : ℚ →+* PowerSeries ℚ) 9
        - 1
        - X ^ 1 * (C : ℚ →+* PowerSeries ℚ) 2
        - X ^ 4 * (C : ℚ →+* PowerSeries ℚ) 8
        - X ^ 5 * (C : ℚ →+* PowerSeries ℚ) 4 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext m
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
    coeff_mk, coeff_mul_C, coeff_X_pow,
    coeff_one]
  rcases Nat.lt_or_ge m 7 with hm | hm
  · interval_cases m <;> norm_num [vq]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 7 ≤ m)
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero]
    linear_combination hrec k
