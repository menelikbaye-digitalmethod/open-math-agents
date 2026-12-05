import OMAStatements.S_oeis_a054030
import Mathlib

-- Reduction oeis-a054030.R2 of A054030: each abundancy k != 2 has finitely many k-perfect numbers.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A054030 by the parity of `n`

For `n > 0`, `sigma 1 n >= n`, and `sigma 1 n >= n + 1` once `n >= 2`, so the cases `k = 0`
(empty set) and `k = 1` (only `n = 1`) are finite; they are proved here.

For `k >= 3` we prove in this file the classical squarefree obstruction: a `k`-perfect number
with `k >= 3` is not squarefree (its largest prime factor must be `3`, so it divides `6`, but then
`sigma 1 n <= 2 * n`). The target therefore splits into two disjoint open finiteness problems:
even `k`-perfect numbers (`H1`) and odd `k`-perfect numbers (`H2`), both with `k >= 3` and a
repeated prime factor.
-/

namespace OMA.R_oeis_a054030_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Even `k`-perfect numbers for `k >= 3` (known to be non-squarefree). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    {n : ℕ | 0 < n ∧ sigma 1 n = k * n ∧ Even n ∧ ¬ Squarefree n}.Finite

/-- Odd `k`-perfect numbers for `k >= 3` (known to be non-squarefree). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    {n : ℕ | 0 < n ∧ sigma 1 n = k * n ∧ Odd n ∧ ¬ Squarefree n}.Finite

lemma sigma_ge {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ sigma 1 n := by
  have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hn
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
  omega

/-- A squarefree `k`-perfect number divides `6`: its largest prime factor is `3`. -/
lemma squarefree_perfect_divides_six {n k : ℕ} (hn : 0 < n) (hsig : sigma 1 n = k * n)
    (hs : Squarefree n) : n ∣ 6 := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hSigma : sigma 1 n = ∏ p ∈ n.primeFactors, (p+1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
    apply Finset.prod_congr rfl
    intro p hp
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hDvd := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hs hPrime hDvd]
    simp [Finset.sum_range_succ, add_comm]
  suffices hSubset : n.primeFactors ⊆ (6:ℕ).primeFactors by
    have hh := (Nat.prod_primeFactors_dvd_iff (by decide : (6:ℕ) ≠ 0)).mpr hSubset
    rwa [Nat.prod_primeFactors_of_squarefree hs] at hh
  by_cases hEmpty : n.primeFactors = ∅
  · intro r hr
    rw [hEmpty] at hr
    exact (Finset.notMem_empty r hr).elim
  have hS : n.primeFactors.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let p := n.primeFactors.max' hS
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hpS : p ∣ sigma 1 n := by
    rw [hsig]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  rw [hSigma] at hpS
  obtain ⟨q, hq, hD⟩ := (hpP.prime.dvd_finsetProd_iff (fun q => q+1)).mp hpS
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqp : q ≤ p := Finset.le_max' _ _ hq
  obtain ⟨j, hj⟩ := hD
  have hjPos : 0 < j := by
    by_contra! hn'
    simp [show j = 0 by omega] at hj
  have hStep : j = 1 := by
    by_contra hne
    have hTwo : 2*p ≤ p*j := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left p (show 2 ≤ j by omega)
    have := hpP.two_le
    omega
  have heq : q+1 = p := by simpa [hStep] using hj
  have hq2 : q = 2 := by
    apply hqP.even_iff.mp
    have hqle := hqP.two_le
    have hp2 : p ≠ 2 := by omega
    simpa [show p-1=q by omega] using hpP.even_sub_one hp2
  have hp3 : p = 3 := by omega
  intro r hr
  have hrp : r ≤ p := Finset.le_max' _ _ hr
  have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
  have hr' : r = 2 ∨ r = 3 := by omega
  rcases hr' with rfl | rfl
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩

/-- For `k >= 3`, a `k`-perfect number is not squarefree. -/
lemma not_squarefree_of_three {n k : ℕ} (hn : 0 < n) (hsig : sigma 1 n = k * n)
    (hk : 3 ≤ k) : ¬ Squarefree n := by
  intro hs
  have hn6 : n ≤ 6 := Nat.le_of_dvd (by decide) (squarefree_perfect_divides_six hn hsig hs)
  have hFinite : ∀ t : Fin 7, sigma 1 t.val ≤ 2 * t.val := by decide +kernel
  have hLow := hFinite ⟨n, by omega⟩
  rw [hsig] at hLow
  have hTwo : 2*n < k*n := Nat.mul_lt_mul_of_pos_right (by omega) hn
  exact (not_lt_of_ge hLow) hTwo

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054030.main := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · -- k = 0 or k = 1: both sets are contained in `{1}`.
    apply (Set.finite_singleton 1).subset
    rintro n ⟨hn, hs⟩
    rw [Set.mem_singleton_iff]
    by_contra hn1
    have h2n : 2 ≤ n := by omega
    have hge := sigma_ge h2n
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp at hs
      omega
    · simp at hs
      omega
  · -- k >= 3: split by the parity of n; the squarefree solutions do not exist.
    have hEven : {n : ℕ | 0 < n ∧ sigma 1 n = k * n ∧ Even n}.Finite :=
      (h1 k hk3).subset (by
        rintro n ⟨hn, hs, he⟩
        exact ⟨hn, hs, he, not_squarefree_of_three hn hs hk3⟩)
    have hOdd : {n : ℕ | 0 < n ∧ sigma 1 n = k * n ∧ Odd n}.Finite :=
      (h2 k hk3).subset (by
        rintro n ⟨hn, hs, ho⟩
        exact ⟨hn, hs, ho, not_squarefree_of_three hn hs hk3⟩)
    exact (hEven.union hOdd).subset (by
      rintro n ⟨hn, hs⟩
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inl ⟨hn, hs, he⟩
      · exact Or.inr ⟨hn, hs, ho⟩)

end OMA.R_oeis_a054030_R2
