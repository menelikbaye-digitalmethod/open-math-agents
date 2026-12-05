import Mathlib

/-!
# Are most prime numbers symmetric?

Source: https://mathoverflow.net/questions/484349
Credit: @petepp2

Define polynomials by `f₂(x) = x`, `fₚ(x) = 1 + ∏_{q ∣ p-1} f_q(x)^{v_q(p-1)}` for odd primes `p`
(so `fₚ = 1 + f_{p-1}` with `fₙ = ∏_{p ∣ n} fₚ^{vₚ(n)}`). Then `fₚ` is irreducible, and a prime `p`
is called symmetric if the Galois group of `fₚ` over `ℚ` is the full symmetric group. From
computations the poser expects that most primes are symmetric.

We state this: the proportion of primes `p ≤ N` whose `fₚ` has Galois group of order
`(deg fₚ)!` (i.e. the full symmetric group on its roots) tends to `1`. The polynomial is defined
for every `n ≥ 3` by `fₙ = 1 + ∏_{q ∣ n-1} f_q^{v_q(n-1)}`; only prime `n` are used.
-/

namespace OMA.S_mo_484349

/-- `f₂ = X` and `fₙ = 1 + ∏_{q ∣ n-1 prime} f_q^{v_q(n-1)}` for `n ≥ 3` (and `1` for `n < 2`). -/
noncomputable def fpoly (n : ℕ) : Polynomial ℤ :=
  if h : n ≤ 2 then (if n = 2 then Polynomial.X else 1)
  else 1 + ∏ q ∈ (n - 1).primeFactors.attach, fpoly q.1 ^ ((n - 1).factorization q.1)
termination_by n
decreasing_by exact lt_of_le_of_lt (Nat.le_of_mem_primeFactors q.2) (by omega)

/-- The prime `p` is symmetric: the Galois group of `fₚ` over `ℚ` has order `(deg fₚ)!`. -/
def Symmetric (p : ℕ) : Prop :=
  Nat.card ((fpoly p).map (Int.castRingHom ℚ)).Gal = ((fpoly p).natDegree).factorial

/-- MathOverflow 484349: almost all primes are symmetric. -/
theorem main : Filter.Tendsto
    (fun N : ℕ => ({p : ℕ | p ≤ N ∧ p.Prime ∧ Symmetric p}.ncard : ℝ) / Nat.primeCounting N)
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_484349
