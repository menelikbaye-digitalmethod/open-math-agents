import OMAStatements.S_oeis_a277411
import Mathlib

/-!
OEIS A277411. Here `base m` is `0` for `m = 0` and `1` otherwise, so `productTerm r i` is
`C(r, i)` for `2 ≤ i < r` and `0` otherwise. Hence the inner sum for `linear (k + 2)` is
`2 ^ (k + 2) - (k + 4)`, which gives `a n = linear (n + 1) = 4 * 2 ^ n - 4 - n (n + 7) / 2` for all
`n`. The recurrence and the generating function follow from this closed form by comparing
coefficients.
-/

namespace OMA.A277411

open OMA.S_oeis_a277411 PowerSeries

lemma base_succ (m : ℕ) : base (m + 1) = 1 := by
  induction m with
  | zero => simp [base]
  | succ m ih => rw [base, ih]; simp

lemma productTerm_zero (r : ℕ) : productTerm r 0 = 0 := by simp [productTerm, base]

lemma productTerm_one (r : ℕ) : productTerm r 1 = 0 := by
  unfold productTerm
  rw [show base 1 = 1 from base_succ 0]
  simp

lemma productTerm_self (r : ℕ) : productTerm r r = 0 := by simp [productTerm, base]

lemma productTerm_mid (r j : ℕ) (h : j + 1 + 1 < r) :
    productTerm r (j + 1 + 1) = r.choose (j + 1 + 1) := by
  obtain ⟨e, he⟩ : ∃ e, r - (j + 1 + 1) = e + 1 := ⟨r - (j + 1 + 1) - 1, by omega⟩
  have h1 : base (j + 1 + 1) = 1 := base_succ (j + 1)
  have h2 : base (r - (j + 1 + 1)) = 1 := by rw [he]; exact base_succ e
  unfold productTerm
  rw [h1, h2]
  simp

lemma sum_productTerm (k : ℕ) :
    ∑ i ∈ Finset.range (k + 2 + 1), productTerm (k + 2) i + k + 4 = 2 ^ (k + 2) := by
  have hg : ∑ i ∈ Finset.range (k + 2 + 1), productTerm (k + 2) i =
      ∑ j ∈ Finset.range k, (k + 2).choose (j + 1 + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ', productTerm_self,
      productTerm_zero, show productTerm (k + 2) (0 + 1) = 0 from productTerm_one (k + 2)]
    simp only [add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    exact productTerm_mid (k + 2) j (by omega)
  have hc : ∑ i ∈ Finset.range (k + 2 + 1), (k + 2).choose i =
      ∑ j ∈ Finset.range k, (k + 2).choose (j + 1 + 1) + (k + 2) + 1 + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, zero_add, Nat.choose_one_right]
  have h2 := Nat.sum_range_choose (k + 2)
  omega

lemma linear_one : linear 1 = 0 := by
  simp [linear, Finset.sum_range_succ, productTerm_zero, productTerm_one]

lemma linear_succ_succ (k : ℕ) : linear (k + 2) + k + 4 = linear (k + 1) + 2 ^ (k + 2) := by
  have h := sum_productTerm k
  have e : linear (k + 2) =
      linear (k + 1) + ∑ i ∈ Finset.range (k + 2 + 1), productTerm (k + 2) i := rfl
  omega

lemma a_closed (n : ℕ) : (a n : ℚ) = 4 * 2 ^ n - 4 - n * (n + 7) / 2 := by
  unfold a
  induction n with
  | zero => rw [linear_one]; norm_num
  | succ k ih =>
    have h := linear_succ_succ k
    have hq : (linear (k + 2) : ℚ) + k + 4 = linear (k + 1) + 2 ^ (k + 2) := by exact_mod_cast h
    have e0 : (linear (k + 1 + 1) : ℚ) = linear (k + 2) := rfl
    have e1 : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : (2 : ℚ) ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e0]
    push_cast
    rw [e1]
    rw [e2] at hq
    linarith

lemma coeff_mk_mul_C_mul_X_pow (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

lemma coeff_C_mul_X_pow' (c : ℚ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℚ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

end OMA.A277411

open OMA.S_oeis_a277411 OMA.A277411 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a277411.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hP : ((1 - X) ^ 3 * (1 - 2 * X) : PowerSeries ℚ) =
        C 1 * X ^ 0 + C (-5) * X ^ 1 + C 9 * X ^ 2 + C (-7) * X ^ 3 + C 2 * X ^ 4 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hQ : (X ^ 2 * (3 - 2 * X) : PowerSeries ℚ) = C 3 * X ^ 2 + C (-2) * X ^ 3 := by
      simp only [map_neg, map_ofNat]
      ring
    rw [hP, hQ]
    ext n
    simp only [gf, mul_add, map_add, coeff_mk_mul_C_mul_X_pow, coeff_C_mul_X_pow']
    rcases n with _ | _ | _ | _ | m
    · simp [a_closed]
    · simp [a_closed] <;> norm_num
    · simp [a_closed] <;> norm_num
    · simp [a_closed] <;> norm_num
    · simp [a_closed] <;> ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    rw [e1, e2, e3, e4, a_closed, a_closed, a_closed, a_closed, a_closed]
    push_cast
    ring
  · intro n _
    rw [a_closed]
    ring
