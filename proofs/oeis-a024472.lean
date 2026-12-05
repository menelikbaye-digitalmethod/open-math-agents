import OMAStatements.S_oeis_a024472
/-! Clears the denominator: coefficientwise, via a parity-split closed form for a(n+2)-a(n+1)-a(n) and its order-6 recurrence. -/
open Finset PowerSeries OMA.S_oeis_a024472

theorem r (n m) (h : m ≤ n + 1) :
    weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m :=
  (sum_congr rfl fun k hk => by grind [shiftedFibonacci.eq_3 (n-k)]).trans sum_add_distrib

def d n := a (n + 2) - a (n + 1) - a n

theorem e (n) : d (2*n) = lucas (n + 1) * shiftedFibonacci n ∧ d (2*n+1) = lucas (n + 2) * shiftedFibonacci (n + 2) := by
  have := r (2*n) n
  have := r (2*n+1) (n+1)
  simp only [d, a, weightedSum, show (2*n+1+2+1)/2 = n+1+1 ∧ (2*n+2+1)/2 = n+1 ∧ (2*n+1+1)/2 = n+1 ∧ (2*n+1)/2 = n by lia, sum_range_succ] at *
  grind [shiftedFibonacci.eq_3 n]

theorem OMA.solution : type_of% @OMA.S_oeis_a024472.main := by
  trans (1-X^2-X^2-X^4-X^4+X^6) * ((1-X^1-X^2) * mk a)
  · ring
  ext n
  simp only [sub_mul, add_mul, one_mul, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X, coeff_X_pow]
  rcases n with _|_|_|_|_|_|_|_|m
  iterate 8 simp [a, weightedSum, lucas, shiftedFibonacci, sum_range_succ]
  rcases m.even_or_odd' with ⟨k, rfl | rfl⟩ <;> grind [e (k+3), e (k+2), e (k+1), e k, d, lucas, shiftedFibonacci]
